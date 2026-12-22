"""Build monologvault.org from the files in source/.

    python source/build.py                 build the site
    python source/build.py --serve         build, serve on http://localhost:8000, rebuild on every save
    python source/build.py --serve 8080    same, on another port
    python source/build.py --sync PATH     first refresh the security and benchmark tables from a
                                           MonoLog_Vault checkout at PATH, then build

What goes where (see HOW-TO-UPDATE.md for the full guide):
    source/pages/**      one file per page; the path is the page's address
    source/news/*.html   one file per news item; newest first on the home and news pages
    source/releases.json app versions and their download files; drives every download table
    source/versions/<version>/notes.html     that version's release notes      } every release in
    source/versions/<version>/security.html  that version's security limitations } releases.json needs both
    source/versions/<version>/security-issues.html  its known-issues tables (written by --sync)
                         -> one page per version at /releases/<version>/, plus /releases/
    source/partials/     tables generated from the source repo by --sync
    assets/style.css     the look of every page

Only the Python standard library is used.
"""

import csv
import hashlib
import html
import http.server
import json
import os
import re
import socketserver
import sys
import threading
import time
from datetime import date, datetime

SOURCE = os.path.dirname(os.path.abspath(__file__))
SITE = os.path.dirname(SOURCE)
VERSIONS = os.path.join(SOURCE, "versions")
GH = "https://github.com/Monologvault/monolog"
# GoatCounter site code: "monolog" for https://monolog.goatcounter.com. Empty = no counter.
# The privacy wording follows it, so the site never claims more or less than it does.
GOATCOUNTER = "monologvault"
PRIVACY = {   # {{site_privacy}} (footer), {{site_privacy_about}}, {{site_privacy_signing}}
    True: ("This site counts page visits with <a href=\"/about/#privacy\">GoatCounter</a>, which sets no cookies.",
           "<b>This website counts page visits</b> with <a href=\"https://www.goatcounter.com/\">GoatCounter</a>.\n"
           "          It sets no cookies and does not store your IP address. For each visit it records the page, the\n"
           "          site you came from, your browser and operating system, your screen size and your country. The\n"
           "          app itself is not affected: it sends nothing to this website.",
           "This website counts page\n        visits with GoatCounter, without cookies (<a href=\"/about/#privacy\">details</a>)."),
    False: ("This site uses no cookies, analytics or trackers.",
            "This website uses no cookies, analytics or trackers.",
            "This website uses no cookies,\n        analytics or trackers."),
}
BLOB = GH + "/blob/main/"
GITHUB_FILE_LIMIT = 100 * 1024 * 1024      # GitHub rejects any single file above this

NAV = [
    ("home", "/", "Home"),
    ("about", "/about/", "About"),
    ("downloads", "/downloads/", "Downloads"),
    ("docs", "/docs/", "Docs"),
    ("security", "/security/", "Security"),
    ("license", "/license/", "License"),
    ("news", "/news/", "News"),
    ("contact", "/contact/", "Contact"),
]

DEFAULT_DESCRIPTION = ("MonoLog Vault is an encrypted file vault that syncs directly between your own "
                       "devices over the local network, using post-quantum cryptography.")


class BuildError(Exception):
    pass


# ---------------------------------------------------------------------------
# small helpers
def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def write_if_changed(path, text):
    if os.path.exists(path) and read(path) == text:
        return False
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    return True


def split_meta(text, where):
    """Split '<!-- key: value ... -->' off the top of a source file."""
    m = re.match(r"\s*<!--(.*?)-->\n?", text, re.S)
    if not m:
        raise BuildError(f"{where}: must start with a <!-- ... --> block (title:, date: and so on)")
    meta = {}
    for line in m.group(1).strip().splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            meta[k.strip().lower()] = v.strip()
    return meta, text[m.end():]


def long_date(iso):
    d = date.fromisoformat(iso)
    return f"{d.day} {d:%B %Y}"


def short_date(iso):
    d = date.fromisoformat(iso)
    return f"{d.day} {d:%b %Y}"


def human(n):
    for unit in ("bytes", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f} {unit}" if unit == "bytes" else f"{n:.1f} {unit}"
        n /= 1024


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# releases
def load_releases():
    path = os.path.join(SOURCE, "releases.json")
    try:
        data = json.loads(read(path))
    except json.JSONDecodeError as e:
        raise BuildError(f"releases.json line {e.lineno}: {e.msg} (a missing or extra comma is the usual cause)")
    platforms = data["platforms"]
    releases = data["releases"]
    if not releases:
        raise BuildError("releases.json has no releases")
    _hash_cache = {}
    for rel in releases:
        for key in ("version", "label", "date"):
            if not rel.get(key):
                raise BuildError(f"releases.json: a release is missing \"{key}\"")
        date.fromisoformat(rel["date"])
        vdir = os.path.join(VERSIONS, rel["version"])
        for need in ("notes.html", "security.html"):
            if not os.path.isfile(os.path.join(vdir, need)):
                raise BuildError(f"release {rel['version']}: write source/versions/{rel['version']}/{need} "
                                 "(every release has its own notes and security limitations)")
        rel["page"] = f"/releases/{rel['version']}/"
        rel["notes"] = rel["page"]
        rel["counts"] = issue_counts(rel["version"])
        rel.setdefault("files", [])
        rel.setdefault("unavailable", {})
        rel["folder"] = f"downloads/{rel['version']}"
        for f in rel["files"]:
            where = f"releases.json {rel['version']} / {f.get('file')}"
            if f.get("platform") not in platforms:
                raise BuildError(f"{where}: platform must be one of {', '.join(platforms)}")
            arches = [a for a, _ in platforms[f["platform"]]["arches"]]
            if f.get("arch") not in arches:
                raise BuildError(f"{where}: arch must be one of {', '.join(arches)}")
            disk = os.path.join(SITE, rel["folder"], f["file"])
            if not os.path.isfile(disk):
                raise BuildError(f"{where}: file not found at {rel['folder']}/{f['file']}. Copy it there first.")
            size = os.path.getsize(disk)
            if size > GITHUB_FILE_LIMIT:
                raise BuildError(f"{where}: {human(size)} is over GitHub's 100 MB per-file limit")
            key = (disk, size, os.path.getmtime(disk))
            if key not in _hash_cache:
                _hash_cache[key] = sha256(disk)
            f.update(href=f"/{rel['folder']}/{f['file']}", size=human(size), sha=_hash_cache[key])
        if rel["files"]:
            sums = rel.get("checksums", "SHA256SUMS.txt")
            sums_path = os.path.join(SITE, rel["folder"], sums)
            lines = [f"{f['sha']}  {f['file']}" for f in rel["files"]]
            old = read(sums_path).splitlines() if os.path.exists(sums_path) else []
            if sorted(l for l in old if l.strip()) != sorted(lines):
                write_if_changed(sums_path, "\n".join(lines) + "\n")
                print(f"  updated {rel['folder']}/{sums}")
            rel["sums"] = {"file": sums, "href": f"/{rel['folder']}/{sums}",
                           "size": human(os.path.getsize(sums_path))}
    releases.sort(key=lambda r: (r["date"], [int(x) if x.isdigit() else x for x in re.split(r"[.-]", r["version"])]),
                  reverse=True)
    return platforms, releases


def issue_counts(version):
    """[(label, css class, count)] from source/versions/<version>/security-issues.html."""
    path = os.path.join(VERSIONS, version, "security-issues.html")
    if not os.path.isfile(path):
        return []
    return [(name.strip(), cls, int(n)) for cls, name, n in
            re.findall(r'<span class="tag (\w+)">[^<]*</span> ([^(<]+) \((\d+)\)', read(path))]


def release_files(rel, platform):
    return [f for f in rel["files"] if f["platform"] == platform]


def arch_label(platforms, platform, arch):
    return dict(platforms[platform]["arches"])[arch]


def downloads_block(platforms, releases, platform):
    """The release table, checksums and older releases for one platform page."""
    latest = releases[0]
    files = release_files(latest, platform)
    out = [f'      <h2 id="latest">{latest["label"]} &mdash; {long_date(latest["date"])}</h2>',
           '      <table class="data downloads">',
           '        <tr><th>Download</th><th>Architecture</th><th class="num">Size</th><th>Description</th></tr>']
    for arch, label in platforms[platform]["arches"]:
        mine = [f for f in files if f["arch"] == arch]
        for f in mine:
            first = f.get("kind") == "installer"
            name = f"<b>{f['name']}</b>" if first else f["name"]
            out.append(f'        <tr><td><a href="{f["href"]}">{name}</a></td><td>{label}</td>'
                       f'<td class="num">{f["size"]}</td><td>{f.get("description", "")}</td></tr>')
        if not mine:
            note = latest["unavailable"].get(f"{platform}/{arch}", "")
            text = "Not available yet." + (f" {note}" if note else (" Run from source." if not files else ""))
            out.append(f'        <tr class="na"><td>{platforms[platform]["name"]} {label.split(" (")[0]}</td><td>{label}</td>'
                       f'<td class="num">&ndash;</td><td>{text}</td></tr>')
    if files:
        s = latest["sums"]
        out.append(f'        <tr><td><a href="{s["href"]}">{s["file"]}</a></td><td>&ndash;</td>'
                   f'<td class="num">{s["size"]}</td><td>Checksums of the files above.</td></tr>')
    out.append("      </table>")
    if latest.get("note"):
        out.append(f'      <p class="small">{latest["note"]}</p>')
    if latest.get("notes"):
        out.append(f'      <p class="small"><a href="{latest["page"]}">Release notes and security limitations '
                   f'of {latest["label"]}</a></p>')
    if files:
        out.append('      <h3 id="checksums">Checksums (SHA-256)</h3>')
        out.append('      <table class="data">\n        <tr><th>File</th><th>SHA-256</th></tr>')
        for f in files:
            out.append(f'        <tr><td>{f["file"]}</td><td class="hash">{f["sha"]}</td></tr>')
        out.append("      </table>")
    older = [r for r in releases[1:] if release_files(r, platform)]
    if older:
        out.append('      <h3 id="older">Older releases</h3>')
        out.append('      <table class="data">\n        <tr><th>Version</th><th>Released</th><th>Files</th></tr>')
        for r in older:
            links = " &middot; ".join(f'<a href="{f["href"]}">{f["name"]}</a> ({f["size"]})'
                                      for f in release_files(r, platform))
            out.append(f'        <tr><td><a href="{r["page"]}">{r["label"]}</a></td><td>{long_date(r["date"])}</td><td>{links}</td></tr>')
        out.append("      </table>")
    return "\n".join(out)


def os_choice(platforms, releases):
    latest = releases[0]
    cards = []
    for key, p in platforms.items():
        files = release_files(latest, key)
        have = [a for a, _ in p["arches"] if any(f["arch"] == a for f in files)]
        if files:
            order = ["installer", "portable", "package"]
            kinds = sorted({f.get("kind", "package") for f in files},
                           key=lambda k: order.index(k) if k in order else len(order))
            words = {"installer": "installer", "portable": "portable zip", "package": "package"}
            what = " and ".join(words.get(k, k) for k in kinds).capitalize()
            missing = [arch_label(platforms, key, a).split(" (")[0] for a, _ in p["arches"] if a not in have]
            text = (f"{what} for {', '.join(arch_label(platforms, key, a) for a in have)}, "
                    f"{p['requirement']}." + (f"<br>Not yet: {', '.join(missing)}." if missing else ""))
        else:
            text = "No packaged build yet.<br>Run from source."
        cards.append(f'        <a href="/downloads/{key}/" data-os="{key}"><b>{p["name"]}</b><span>{text}</span></a>')
    return '      <div class="os-choice">\n' + "\n".join(cards) + "\n      </div>"


def releases_table(platforms, releases):
    head = "".join(f"<th>{p['name']}</th>" for p in platforms.values())
    rows = []
    for r in releases:
        cells = []
        for key, p in platforms.items():
            arches = sorted({f["arch"] for f in release_files(r, key)},
                            key=[a for a, _ in p["arches"]].index)
            cells.append(f'<td><a href="/downloads/{key}/">{", ".join(arches)}</a></td>' if arches
                         else '<td class="na">source only</td>')
        notes = f'<a href="{r["page"]}">Notes</a> &middot; <a href="{r["page"]}#security">Security</a>'
        rows.append(f'        <tr><td><b><a href="{r["page"]}">{r["label"]}</a></b></td><td>{long_date(r["date"])}</td>'
                    f'{"".join(cells)}<td>{notes}</td></tr>')
    return ('      <table class="data">\n'
            f'        <tr><th>Version</th><th>Released</th>{head}<th>Notes and security limitations</th></tr>\n'
            + "\n".join(rows) + "\n      </table>")


def packaged_for(platforms, rel):
    parts = []
    for key, p in platforms.items():
        arches = [a for a, _ in p["arches"] if any(f["arch"] == a for f in release_files(rel, key))]
        if arches:
            parts.append(f"{p['name']} ({', '.join(arches)})")
    return ", ".join(parts) or "source only"


# ---------------------------------------------------------------------------
# news
def load_news():
    items = []
    folder = os.path.join(SOURCE, "news")
    for name in sorted(os.listdir(folder)):
        if not name.endswith(".html"):
            continue
        meta, body = split_meta(read(os.path.join(folder, name)), f"news/{name}")
        for key in ("title", "date"):
            if not meta.get(key):
                raise BuildError(f"news/{name}: missing \"{key}:\" line")
        try:
            date.fromisoformat(meta["date"])
        except ValueError:
            raise BuildError(f"news/{name}: date must look like 2026-12-31")
        nid = meta.get("id") or re.sub(r"^\d{4}-\d{2}-\d{2}-", "", name[:-5])
        items.append({"title": meta["title"], "date": meta["date"], "time": meta.get("time", "00:00"),
                      "id": nid, "body": body.strip()})
    items.sort(key=lambda n: (n["date"], n["time"]), reverse=True)
    ids = [n["id"] for n in items]
    dup = {i for i in ids if ids.count(i) > 1}
    if dup:
        raise BuildError(f"news: two items use the id {', '.join(sorted(dup))}")
    return items


def news_latest(items, count=3):
    li = "\n".join(f'        <li><time datetime="{n["date"]}">{short_date(n["date"])}</time>'
                   f'<a href="/news/#{n["id"]}">{n["title"]}</a></li>' for n in items[:count])
    return f'      <ol class="ledger">\n{li}\n      </ol>'


def news_all(items):
    out = []
    for n in items:
        body = "\n".join("        " + l if l.strip() else "" for l in n["body"].splitlines())
        out.append(f'      <article class="post" id="{n["id"]}">\n'
                   f'        <header><time datetime="{n["date"]}">{long_date(n["date"])}</time>'
                   f'<h2><a href="#{n["id"]}">{n["title"]}</a></h2></header>\n{body}\n      </article>')
    return "\n".join(out)


# ---------------------------------------------------------------------------
# page template
SIDEBARS = {
    "docs": f"""      <h4>Documentation</h4>
      <ul>
        <li><a href="/docs/">Contents</a></li>
        <li><a href="/docs/guide.html">User guide</a></li>
        <li><a href="/docs/sync.html">Syncing devices</a></li>
        <li><a href="/docs/architecture.html">Architecture</a></li>
        <li><a href="/docs/source.html">Running from source</a></li>
        <li><a href="/docs/benchmarks.html">Benchmarks</a></li>
        <li><a href="/docs/faq.html">FAQ</a></li>
      </ul>
      <h4>Papers &amp; specifications</h4>
      <ul>
        <li><a href="{BLOB}docs/guidebooks/MonoLog_Guidebook_v7.0.pdf">MonoLog Guidebook v7.0 (PDF)</a></li>
        <li><a href="{BLOB}docs/guidebooks/Network-Specification-v4.0.txt">Network Specification v4.0</a></li>
        <li><a href="{BLOB}docs/guidebooks/A%20Decentralized%20File%20Synchronization%20Architecture%20with%20Post-Quantum%20Cryptography%20and%20Append-Only%20Storage.md">Architecture paper</a></li>
        <li><a href="{BLOB}docs/SECURITY_REVIEW.md">Security review</a></li>
      </ul>""",
    "downloads": """      <h4>Downloads</h4>
      <ul>
        <li><a href="/downloads/">All downloads</a></li>
        <li><a href="/downloads/windows/">Windows</a></li>
        <li><a href="/downloads/linux/">Linux</a></li>
        <li><a href="/downloads/macos/">macOS</a></li>
        <li><a href="/downloads/#verify">Verifying a download</a></li>
        <li><a href="/releases/">All releases</a></li>
        <li><a href="{{gh}}">Source code</a></li>
      </ul>
      <div class="box"><span class="box-k">Latest release</span><b>{{latest_label}}</b><br>{{latest_date}}<br>
        <a href="{{latest_notes}}">Release notes</a> &middot; <a href="{{latest_notes}}#security">Security</a></div>""",
}

FOOTER = f"""<footer class="site-foot">
  <div class="wrap foot-grid">
    <div class="foot-brand">
      <a class="brand" href="/"><img src="/assets/logo-64.png" width="36" height="36" alt=""><span>MonoLog Vault</span></a>
      <p>Your files, on your devices, encrypted. No server. No account.</p>
      <p class="foot-release">Latest: <a href="/downloads/">{{{{latest_label}}}}</a> &middot; {{{{latest_date}}}}</p>
    </div>
    <div><h4>About</h4><ul>
      <li><a href="/about/">What it is</a></li>
      <li><a href="/about/#features">Features</a></li>
      <li><a href="/about/#status">Project status</a></li>
      <li><a href="/contact/">Contact</a></li>
      <li><a href="/contact/#report">Report a problem</a></li></ul></div>
    <div><h4>Downloads</h4><ul>
      <li><a href="/downloads/">All downloads</a></li>
      <li><a href="/downloads/windows/">Windows</a></li>
      <li><a href="/downloads/linux/">Linux</a></li>
      <li><a href="/downloads/macos/">macOS</a></li>
      <li><a href="/releases/">All releases</a></li></ul></div>
    <div><h4>Documentation</h4><ul>
      <li><a href="/docs/guide.html">User guide</a></li>
      <li><a href="/docs/sync.html">Syncing devices</a></li>
      <li><a href="/docs/architecture.html">Architecture</a></li>
      <li><a href="/docs/source.html">Running from source</a></li>
      <li><a href="/docs/faq.html">FAQ</a></li></ul></div>
    <div><h4>Security &amp; legal</h4><ul>
      <li><a href="/security/">Security policy</a></li>
      <li><a href="/security/#known-issues">Known issues by version</a></li>
      <li><a href="/security/#reporting">Report a vulnerability</a></li>
      <li><a href="/license/">License</a></li>
      <li><a href="/license/#release-terms">Release terms</a></li>
      <li><a href="/code-signing/">Code signing policy</a></li></ul></div>
    <div><h4>Elsewhere</h4><ul>
      <li><a href="{GH}">Source code on GitHub</a></li>
      <li><a href="{GH}/issues">Bug reports</a></li>
      <li><a href="/news/">News</a></li></ul></div>
  </div>
  <div class="wrap legal">Copyright &copy; 2026 Varun Panicker. MonoLog Vault is free software under the
    <a href="/license/">GNU AGPL-3.0-or-later</a>.
    {{{{site_privacy}}}}</div>
</footer>"""


def render_page(rel, meta, body, ctx):
    key = meta.get("nav", "")
    title = meta.get("title", "MonoLog Vault")
    url = "/" + (rel[:-len("index.html")] if rel.endswith("index.html") else rel)
    full_title = "MonoLog Vault" if key == "home" else f"{title} | MonoLog Vault"
    desc = html.escape(meta.get("description") or DEFAULT_DESCRIPTION, quote=True)
    on = ' class="on" aria-current="page"'
    nav = "\n".join(f'      <a href="{href}"{on if k == key else ""}>{label}</a>' for k, href, label in NAV)

    if meta.get("layout") == "home":
        main = body
    else:
        crumbs = ""
        if meta.get("crumbs"):
            parts = ['<a href="/">Home</a>']
            for c in meta["crumbs"].split(">"):
                c = c.strip()
                if "=" in c:
                    t, h = c.split("=", 1)
                    parts.append(f'<a href="{h.strip()}">{t.strip()}</a>')
                elif c:
                    parts.append(f"<span>{c}</span>")
            crumbs = f'      <nav class="crumbs" aria-label="Breadcrumb">{" <i>/</i> ".join(parts)}</nav>\n'
        h1 = title
        m = re.search(r"\s*<h1>(.*?)</h1>\n?", body, re.S)
        if m:
            h1, body = m.group(1), body[:m.start()] + "\n" + body[m.end():]
        sidebar = SIDEBARS.get(meta.get("sidebar", "none"))
        if sidebar:
            sidebar = sidebar.replace(f'<a href="{url}">', f'<a href="{url}" class="on">', 1)
        side = f'    <aside class="side">\n{sidebar}\n    </aside>\n' if sidebar else ""
        main = (f'<section class="band">\n  <div class="wrap">\n{crumbs}      <h1>{h1}</h1>\n  </div>\n</section>\n'
                f'<div class="wrap body{" has-side" if sidebar else ""}">\n{side}'
                f'    <article class="content">\n{body.strip(chr(10))}\n    </article>\n</div>')

    counter = (f'\n  <script data-goatcounter="https://{GOATCOUNTER}.goatcounter.com/count" '
               f'async src="https://gc.zgo.at/count.js"></script>' if GOATCOUNTER else "")
    page = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{full_title}</title>
  <meta name="description" content="{desc}">
  <meta name="theme-color" content="#dff3ea">
  <meta property="og:title" content="{full_title}">
  <meta property="og:description" content="{desc}">
  <meta property="og:type" content="website">
  <meta property="og:url" content="https://monologvault.org{url}">
  <meta property="og:image" content="https://monologvault.org/assets/logo.png">
  <meta property="og:image:width" content="512">
  <meta property="og:image:height" content="512">
  <link rel="icon" type="image/png" sizes="32x32" href="/assets/favicon-32.png">
  <link rel="apple-touch-icon" href="/assets/apple-touch-icon.png">
  <link rel="stylesheet" href="/assets/style.css">{counter}
</head>
<body class="page-{key or 'other'}">
<a class="skip" href="#content">Skip to content</a>
<header class="site-head">
  <div class="wrap head-row">
    <a class="brand" href="/"><img src="/assets/logo-64.png" width="36" height="36" alt="MonoLog Vault logo"><span>MonoLog Vault</span></a>
    <nav class="mainnav" aria-label="Main">
{nav}
    </nav>
    <a class="release-chip" href="/downloads/" title="Latest release">
      <span class="dot"></span>{{{{latest_label}}}} <span class="sep">&middot;</span> {{{{latest_short_date}}}}</a>
  </div>
</header>
<main id="content">
{main}
</main>
{FOOTER}
</body>
</html>
"""
    return fill(page, ctx, rel)


def fill(text, ctx, where):
    def sub(m):
        name = m.group(1).strip()
        if name not in ctx:
            raise BuildError(f"{where}: unknown placeholder {{{{{name}}}}}")
        return ctx[name]
    for _ in range(3):           # placeholders may contain placeholders (sidebar, partials)
        text = re.sub(r"\{\{\s*([a-z_:]+)\s*\}\}", sub, text)
    return text


# ---------------------------------------------------------------------------
# --sync: refresh partials from the MonoLog_Vault source repo
def sync_partials(repo):
    def load(name):
        with open(os.path.join(repo, "benchmarks", "results", name), newline="") as f:
            return {r["filesize"]: r for r in csv.DictReader(f)}
    app, raw = load("monolog_sync_latency_per_file.csv"), load("raw_tcp_latency_per_file.csv")
    rows = []
    for size, a in app.items():
        r = raw.get(size)
        a_ms = float(a["mean_ms"])
        mib = int(a["size_bytes"]) / 1048576
        row = (f'        <tr><td>{size}</td><td class="num">{a["files"]}</td>'
               f'<td class="num">{a_ms:,.1f}</td><td class="num">{float(a["median_ms"]):,.1f}</td>'
               f'<td class="num">{float(a["p95_ms"]):,.1f}</td><td class="num">{mib / (a_ms / 1000):,.1f}</td>')
        if r:
            r_ms = float(r["mean_ms"])
            row += (f'<td class="num">{r_ms:,.1f}</td><td class="num">{mib / (r_ms / 1000):,.1f}</td>'
                    f'<td class="num">{a_ms / r_ms:,.2f}&times;</td></tr>')
        else:
            row += "<td></td><td></td><td></td></tr>"
        rows.append(row)
    write_if_changed(os.path.join(SOURCE, "partials", "benchmark-rows.html"), "\n".join(rows) + "\n")

    m = re.search(r'^__version__\s*=\s*"([^"]+)"', read(os.path.join(repo, "src", "monolog", "__init__.py")), re.M)
    if not m:
        raise BuildError(f"--sync: no __version__ in {repo}/src/monolog/__init__.py")
    write_security_issues(read(os.path.join(repo, "SECURITY.md")), m.group(1))
    print(f"  refreshed partials and the {m.group(1)} known issues from {repo}")


def write_security_issues(text, version):
    """SECURITY.md's known-issues tables -> source/versions/<version>/security-issues.html.
    Each release keeps its own copy: --sync only ever rewrites the version the repo is at."""

    def md(s):
        s = s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
        s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
        s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
        def anchor(m):
            frag = m.group(2)
            href = "#memory" if "memory" in frag else f"/security/#{frag}"   # erasing-files etc. are general
            return f'<a href="{href}">{m.group(1)}</a>'
        s = re.sub(r"\[([^\]]+)\]\(#([^)]+)\)", anchor, s)
        s = re.sub(r"\[([^\]]+)\]\(([^)#][^)]*)\)", lambda m: f'<a href="{BLOB}{m.group(2)}">{m.group(1)}</a>', s)
        return s
    sections = [("Critical", "crit"), ("High", "high"), ("Medium", "med"), ("Low", "low"),
                ("Distribution and supply chain", "low")]
    out = []
    for title, cls in sections:
        if f"### {title}" not in text:
            continue
        block = text.split(f"### {title}", 1)[1].split("\n### ", 1)[0].split("\n## ", 1)[0]
        lines = [l for l in block.splitlines() if re.match(r"\| [CHMLD]\d+ \|", l)]
        has_seen = any(l.count("|") >= 4 for l in lines)   # "| M1 | issue | Observed |" has 4
        out.append(f'      <h3 id="sev-{cls}-{len(out)}"><span class="tag {cls}">{title.upper()}</span> {title} ({len(lines)})</h3>')
        out.append('      <table class="data">')
        out.append('        <tr><th style="width:42px">ID</th><th>Issue</th>'
                   + ('<th style="width:130px">Seen</th>' if has_seen else "") + "</tr>")
        for l in lines:
            cells = [c.strip() for c in l.strip().strip("|").split("|")]
            out.append(f"        <tr><td><b>{cells[0]}</b></td><td>{md(cells[1])}</td>"
                       + (f"<td>{md(cells[2])}</td>" if has_seen and len(cells) > 2 else "") + "</tr>")
        out.append("      </table>")
    write_if_changed(os.path.join(VERSIONS, version, "security-issues.html"), "\n".join(out) + "\n")


# ---------------------------------------------------------------------------
# one page per release: /releases/<version>/ (notes + its own security limitations), and /releases/
def counts_text(rel):
    return ", ".join(f"{n} {label.split(' ')[0].lower()}" for label, _cls, n in rel["counts"]) or "not listed"


def version_page(rel, platforms, releases, ctx):
    latest = releases[0]
    vdir = os.path.join(VERSIONS, rel["version"])
    issues = os.path.join(vdir, "security-issues.html")
    local = dict(ctx, version=rel["version"], label=rel["label"],
                 issues=read(issues).rstrip("\n") if os.path.isfile(issues)
                 else '      <p><i>No known-issues list was published for this version.</i></p>')
    _m, notes = split_meta(read(os.path.join(vdir, "notes.html")), f"versions/{rel['version']}/notes.html")
    _m, security = split_meta(read(os.path.join(vdir, "security.html")), f"versions/{rel['version']}/security.html")
    is_latest = rel is latest
    status = ('<b>Supported.</b> This is the latest release.' if is_latest else
              f'<b>Not supported.</b> Please update to <a href="{latest["page"]}">{latest["label"]}</a>.')
    files = rel["files"]
    rows = "\n".join(f'        <tr><td><a href="{f["href"]}">{f["name"]}</a></td>'
                     f'<td>{arch_label(platforms, f["platform"], f["arch"])}</td><td class="num">{f["size"]}</td>'
                     f'<td class="hash">{f["sha"]}</td></tr>' for f in files)
    downloads = (('      <table class="data">\n        <tr><th>File</th><th>Architecture</th><th class="num">Size</th>'
                  f'<th>SHA-256</th></tr>\n{rows}\n      </table>\n'
                  f'      <p class="small"><a href="{rel["sums"]["href"]}">{rel["sums"]["file"]}</a> lists the checksums. '
                  '<a href="/downloads/#verify">How to check a download</a>.</p>') if files
                 else "      <p>No packaged build. Run it from source.</p>")
    old = "" if is_latest else (
        f'      <div class="notice red"><b>This is an older release and no longer receives fixes.</b> '
        f'The latest is <a href="{latest["page"]}">{latest["label"]}</a>.</div>\n')
    body = f"""      <h1>MonoLog Vault {rel["label"]}</h1>
{old}      <div class="toc"><b>Contents</b><ol>
        <li><a href="#notes">Release notes</a></li>
        <li><a href="#downloads">Downloads</a></li>
        <li><a href="#security">Security limitations of {rel["label"]}</a></li></ol></div>
      <table class="data summary">
        <tr><th>Version</th><td><b>{rel["label"]}</b></td></tr>
        <tr><th>Released</th><td>{long_date(rel["date"])}</td></tr>
        <tr><th>Status</th><td>{status}</td></tr>
        <tr><th>Known issues</th><td><a href="#known-issues">{counts_text(rel)}</a></td></tr>
        <tr><th>Source code</th><td><a href="{GH}/tree/v{rel["version"]}">v{rel["version"]} on GitHub</a></td></tr>
      </table>

      <h2 id="notes">Release notes</h2>
{notes.strip(chr(10))}

      <h2 id="downloads">Downloads</h2>
{downloads}

      <h2 id="security">Security limitations of {rel["label"]}</h2>
{security.strip(chr(10))}
"""
    meta = {"title": f"MonoLog Vault {rel['label']}", "nav": "downloads",
            "crumbs": f"Releases=/releases/ > {rel['label']}",
            "description": f"Release notes and security limitations of MonoLog Vault {rel['label']}."}
    return f"releases/{rel['version']}/index.html", meta, fill(body, local, f"versions/{rel['version']}")


def releases_index(releases):
    rows = "\n".join(
        f'        <tr><td><b><a href="{r["page"]}">{r["label"]}</a></b></td><td>{long_date(r["date"])}</td>'
        f'<td>{"Supported" if i == 0 else "Not supported"}</td>'
        f'<td><a href="{r["page"]}#notes">Notes</a> &middot; <a href="{r["page"]}#security">Security limitations</a>'
        f' ({counts_text(r)})</td></tr>' for i, r in enumerate(releases))
    body = f"""      <h1>Releases</h1>
      <p>Every release has its own page with its release notes, its downloads and <b>the security limitations
        that apply to that version</b>. Only the latest release receives fixes.</p>
      <table class="data">
        <tr><th>Version</th><th>Released</th><th>Status</th><th>Notes and security limitations</th></tr>
{rows}
      </table>
      <p class="small">Versions are written with their stage: <b>0.1.1 (Alpha)</b> is an alpha release.
        A version written without "(Alpha)" will be a stable release.</p>
"""
    return "releases/index.html", {"title": "Releases", "nav": "downloads", "crumbs": "Releases",
                                   "description": "Every MonoLog Vault release, with its notes and security limitations."}, body


def security_versions(releases):
    """The picker on /security/: which version's limitations do you want to see?"""
    rows = []
    for i, r in enumerate(releases):
        tags = " ".join(f'<span class="tag {cls}">{n} {label.split(" ")[0].upper()}</span>'
                        for label, cls, n in r["counts"]) or "not listed"
        rows.append(f'        <tr><td><b><a href="{r["page"]}#security">{r["label"]}</a></b></td>'
                    f'<td>{long_date(r["date"])}</td><td>{"Yes (latest)" if i == 0 else "No"}</td><td>{tags}</td>'
                    f'<td><a href="{r["page"]}#security">See its limitations</a></td></tr>')
    return ('      <table class="data">\n        <tr><th>Version</th><th>Released</th><th>Supported</th>'
            '<th>Known issues</th><th></th></tr>\n' + "\n".join(rows) + "\n      </table>")


# ---------------------------------------------------------------------------
# build + link check
def build():
    started = time.time()
    platforms, releases = load_releases()
    news = load_news()
    latest = releases[0]
    ctx = {
        "gh": GH,
        "latest_version": latest["version"],
        "latest_label": latest["label"],
        "latest_date": long_date(latest["date"]),
        "latest_short_date": short_date(latest["date"]),
        "latest_notes": latest.get("notes") or "/downloads/",
        "latest_summary": (
            '      <table class="data summary">\n'
            f'        <tr><th>Latest version</th><td><b>{latest["label"]}</b></td></tr>\n'
            f'        <tr><th>Released</th><td>{long_date(latest["date"])}</td></tr>\n'
            f'        <tr><th>Packaged for</th><td>{packaged_for(platforms, latest)}</td></tr>\n'
            + (f'        <tr><th>Release notes</th><td><a href="{latest["notes"]}">{latest["label"]}</a></td></tr>\n'
               if latest.get("notes") else "")
            + f'        <tr><th>Source code</th><td><a href="{GH}">github.com/Monologvault/monolog</a></td></tr>\n'
            '      </table>'),
        "packaged_for": packaged_for(platforms, latest),
        "os_choice": os_choice(platforms, releases),
        "releases_table": releases_table(platforms, releases),
        "news_latest": news_latest(news),
        "security_versions": security_versions(releases),
        "news_all": news_all(news),
        "site_privacy": PRIVACY[bool(GOATCOUNTER)][0],
        "site_privacy_about": PRIVACY[bool(GOATCOUNTER)][1],
        "site_privacy_signing": PRIVACY[bool(GOATCOUNTER)][2],
    }
    for key in platforms:
        ctx[f"downloads:{key}"] = downloads_block(platforms, releases, key)
        inst = next((f for r in releases for f in release_files(r, key) if f.get("kind") == "installer"), None)
        ctx[f"latest_installer:{key}"] = inst["file"] if inst else "MonoLog-installer"
    for name in os.listdir(os.path.join(SOURCE, "partials")):
        if name.endswith(".html"):
            ctx[name[:-5].replace("-", "_")] = read(os.path.join(SOURCE, "partials", name)).rstrip("\n")

    pages_dir = os.path.join(SOURCE, "pages")
    written = changed = 0
    for root, _, names in os.walk(pages_dir):
        for name in sorted(names):
            if not name.endswith(".html"):
                continue
            src = os.path.join(root, name)
            rel = os.path.relpath(src, pages_dir).replace(os.sep, "/")
            meta, body = split_meta(read(src), f"pages/{rel}")
            out = render_page(rel, meta, body, ctx)
            changed += write_if_changed(os.path.join(SITE, *rel.split("/")), out)
            written += 1
    GENERATED.clear()
    for rel, meta, body in [version_page(r, platforms, releases, ctx) for r in releases] + [releases_index(releases)]:
        if os.path.exists(os.path.join(pages_dir, *rel.split("/"))):
            raise BuildError(f"pages/{rel} clashes with a generated release page; remove it")
        GENERATED.append(rel)
        changed += write_if_changed(os.path.join(SITE, *rel.split("/")), render_page(rel, meta, body, ctx))
        written += 1
    problems = check_links()
    print(f"built {written} pages ({changed} changed) in {time.time() - started:.1f}s; "
          f"{len(news)} news items; latest release {latest['label']}")
    if problems:
        print(f"{len(problems)} broken link(s):")
        for p in problems:
            print("  " + p)
    return not problems


def check_links():
    """Every internal link and #anchor in the built pages must resolve."""
    pages, anchors = {}, {}
    for rel in pages_in_site():
        text = read(os.path.join(SITE, *rel.split("/")))
        pages[rel] = text
        anchors[rel] = set(re.findall(r'\sid="([^"]+)"', text))
    problems = []
    for rel, text in pages.items():
        for href in re.findall(r'(?:href|src)="([^"]+)"', text):
            if href.startswith(("http:", "https:", "mailto:")):
                continue
            path, _, frag = href.partition("#")
            if not path:
                target = rel
            else:
                target = path.lstrip("/") if path.startswith("/") else os.path.normpath(
                    os.path.join(os.path.dirname(rel), path)).replace(os.sep, "/")
                if target == "" or target.endswith("/"):
                    target += "index.html"
                if not os.path.exists(os.path.join(SITE, *target.split("/"))):
                    problems.append(f"{rel}: {href} (no such file)")
                    continue
            if frag and target in anchors and frag not in anchors[target]:
                problems.append(f"{rel}: {href} (no id=\"{frag}\" on that page)")
    return problems


GENERATED = []      # pages build() makes from releases.json (release pages and /releases/)


def pages_in_site():
    yield from GENERATED
    pages_dir = os.path.join(SOURCE, "pages")
    for root, _, names in os.walk(pages_dir):
        for name in names:
            if name.endswith(".html"):
                yield os.path.relpath(os.path.join(root, name), pages_dir).replace(os.sep, "/")


# ---------------------------------------------------------------------------
# --serve: local preview that rebuilds when a source file changes
def source_stamp():
    stamp = 0
    for base in (SOURCE, os.path.join(SITE, "assets")):
        for root, _, names in os.walk(base):
            for n in names:
                stamp = max(stamp, os.path.getmtime(os.path.join(root, n)))
    return stamp


def serve(port):
    def watch():
        last = source_stamp()
        while True:
            time.sleep(1)
            now = source_stamp()
            if now != last:
                last = now
                print(f"\n[{datetime.now():%H:%M:%S}] change detected, rebuilding")
                try:
                    build()
                except BuildError as e:
                    print(f"BUILD ERROR: {e}")
                except Exception as e:      # keep the preview alive on a typo
                    print(f"BUILD ERROR: {type(e).__name__}: {e}")
    threading.Thread(target=watch, daemon=True).start()

    class Handler(http.server.SimpleHTTPRequestHandler):
        def __init__(self, *a, **kw):
            super().__init__(*a, directory=SITE, **kw)

        def end_headers(self):
            self.send_header("Cache-Control", "no-store")
            super().end_headers()

        def log_message(self, fmt, *args):
            if args and str(args[1]).startswith(("4", "5")):
                super().log_message(fmt, *args)

    socketserver.ThreadingTCPServer.allow_reuse_address = True
    with socketserver.ThreadingTCPServer(("127.0.0.1", port), Handler) as httpd:
        print(f"\nPreview: http://localhost:{port}/   (edits rebuild automatically; Ctrl+C to stop)")
        httpd.serve_forever()


def main(argv):
    args = list(argv)
    if "--sync" in args:
        i = args.index("--sync")
        if i + 1 >= len(args):
            raise SystemExit("--sync needs the path of a MonoLog_Vault checkout")
        sync_partials(args[i + 1])
        del args[i:i + 2]
    try:
        ok = build()
    except BuildError as e:
        raise SystemExit(f"BUILD ERROR: {e}")
    if "--serve" in args:
        i = args.index("--serve")
        port = int(args[i + 1]) if i + 1 < len(args) and args[i + 1].isdigit() else 8000
        serve(port)
    elif not ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
