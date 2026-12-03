#!/usr/bin/env python3
"""Generate the wiki pages from wiki/pages/*.md, the Lean source and registry/.

Usage (from the repository root, after `lake build`):
    python3 wiki/build.py OUTDIR

A box in a page source reads
    ::: Kind | key | Title | Decl1 Decl2 ...
    text in Markdown with $TeX$
    :::
Each Decl is a declaration of namespace AbelianPetri. The script stops if one is not in the source.
Under the box it writes the status (named statement, proved, or proved from the statements the
declaration takes as hypotheses), the CA statement id from registry/ and the Lean text.
"""
import json, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO = "https://github.com/marcellop71/AbelianPetri"
NS = "AbelianPetri."
OUT = pathlib.Path(sys.argv[1])
COMMIT = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True,
                        text=True, check=True).stdout.strip()

# ---------- the Lean source
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*"
                  r"(theorem|lemma|def|abbrev)\s+([^\s(:\[{]+)")
SOURCE = {}
SRC = ROOT / "AbelianPetri"
for f in sorted(SRC.glob("*.lean")) + sorted(SRC.glob("*/*.lean")):
    lines = f.read_text().splitlines()
    for i, l in enumerate(lines):
        m = DECL.match(l)
        if not m:
            continue
        kind, name = m.groups()
        # the declaration text: for a theorem up to `:=`, for a definition up to its end
        out = []
        for l2 in lines[i:]:
            if out and (l2.strip() == "" or DECL.match(l2) or l2.startswith("/--")
                        or l2.startswith("end ") or l2.startswith("omit ")):
                break
            if kind in ("theorem", "lemma") and ":=" in l2:
                out.append(l2[: l2.index(":=")].rstrip())
                break
            out.append(l2)
        SOURCE.setdefault(name, (f.relative_to(SRC).as_posix(), i + 1, kind, "\n".join(out)))

# ---------- the registry
REG = {d["name"]: d for d in json.loads((ROOT / "registry" / "declarations.json").read_text())}

# ---------- the boxes of every page, first pass: where each declaration is stated
BOX = re.compile(r"^::: *([^|\n]+?) *\| *([\w-]+) *\| *([^|\n]+?) *\| *([^\n]+)\n(.*?)^:::\s*$",
                 re.M | re.S)
PAGES = {p.stem: p.read_text() for p in sorted((ROOT / "wiki" / "pages").glob("*.md"))}
WHERE = {}   # declaration -> (page, key, title, kind)
for page, txt in PAGES.items():
    for m in BOX.finditer(txt):
        kind, key, title, decls, _ = m.groups()
        for d in decls.split():
            if d not in SOURCE:
                sys.exit(f"{page}: box '{key}': no declaration {d} in AbelianPetri/*.lean")
            WHERE.setdefault(d, (page, key, title, kind))

def link(d):
    page, key, title, _ = WHERE[d]
    return f"[{title}]({page}#{key})"

def uses(d):
    """The declarations stated on these pages that `d` mentions, in order of first mention."""
    text = SOURCE[d][3]
    seen = []
    for tok in re.findall(r"[A-Za-z_][\w']*", text):
        if tok.startswith("Open") and tok[4:] in WHERE:   # a named statement, closed off
            tok = tok[4:]
        if tok in WHERE and tok != d and tok not in seen and WHERE[tok] != WHERE.get(d):
            seen.append(tok)
    return seen

def status(decls, kind):
    if kind == "Named statement":
        return "**Named statement**, not yet proved."
    proofs = [d for d in decls if SOURCE[d][2] in ("theorem", "lemma")]
    if not proofs:
        return "**Definition.**"
    hyps = []
    for d in proofs:
        for u in uses(d):
            if u not in hyps:
                hyps.append(u)
    if not hyps:
        return "**Proved.**"
    named = [u for u in hyps if WHERE[u][3] == "Named statement"]
    other = [u for u in hyps if u not in named]
    parts = []
    if named:
        parts.append("the named statements " + ", ".join(link(u) for u in named))
    if other:
        parts.append(", ".join(link(u) for u in other))
    return "**Proved from** " + "; ".join(parts) + "."

def ca_line(decls):
    out = []
    for d in decls:
        r = REG.get(NS + d)
        if r:
            out.append(f"`{d}`: `{r['stmt']}` ({r['status']})")
        o = REG.get(NS + "Open" + d)
        if o:
            out.append(f"`Open{d}`: `{o['stmt']}` ({o['status']})")
    return "CA: " + "; ".join(out) if out else ""

def lean_block(d):
    f, line, _, text = SOURCE[d]
    url = f"{REPO}/blob/{COMMIT}/AbelianPetri/{f}#L{line}"
    return (f"<details><summary>Lean: <code>{NS}{d}</code> (<a href=\"{url}\">{f}:{line}</a>)"
            f"</summary>\n\n```lean\n{text}\n```\n\n</details>")

def render_box(m):
    kind, key, title, decls, body = m.groups()
    decls = decls.split()
    head = f"### {kind} ({title})"
    lines = [f'<a id="{key}"></a>', "", head, "", body.strip(), "",
             "> " + status(decls, kind)]
    ca = ca_line(decls)
    if ca:
        lines += [">", "> " + ca]
    lines += ["", *[lean_block(d) for d in decls], ""]
    return "\n".join(lines)

def status_table():
    rows = ["| kind | statements |", "|---|---|"]
    named = [d for d, w in WHERE.items() if w[3] == "Named statement"]
    rows.append(f"| named statements | {len(named)}: " + ", ".join(link(d) for d in named) + " |")
    m = REG.get(NS + "mainTheorem")
    if m:
        deps = m.get("status_deps") or []
        rows.append(f"| CA status of the theorem | {m['status']}"
                    + (f", on {len(deps)} open points |" if deps else ", no open point |"))
    return "\n".join(rows)

def ca_table():
    order = {"conditional": 0, "open": 1, "proved": 2, "definition": 3, "axiom": 4}
    rows = ["| declaration | status | statement id |", "|---|---|---|"]
    for d in sorted(REG.values(), key=lambda d: (order.get(d["status"], 9), d["name"])):
        name = d["name"][len(NS):] if d["name"].startswith(NS) else d["name"]
        shown = link(name) if name in WHERE else f"`{name}`"
        deps = d.get("status_deps") or []
        st = f"conditional on {len(deps)} open points" if deps else d["status"]
        rows.append(f"| {shown} | {st} | `{d['stmt']}` |")
    return "\n".join(rows)

def gh_math(text):
    """GitHub's most robust math syntax: $`...`$ inline and ```math blocks for display, so that
    Markdown never reads `_`, `*` or `\\` inside a formula. Code spans and code blocks are left
    alone."""
    out = []
    for i, part in enumerate(re.split(r"(```.*?```|<details>.*?</details>|`[^`\n]*`)", text,
                                      flags=re.S)):
        if i % 2:
            out.append(part)
            continue
        part = re.sub(r"\$\$(.+?)\$\$",
                      lambda m: "```math\n" + " ".join(m.group(1).split()) + "\n```",
                      part, flags=re.S)
        part = re.sub(r"(?<![\\$`])\$([^$]+?)\$(?!`)",
                      lambda m: "$`" + " ".join(m.group(1).split()) + "`$", part)
        out.append(part)
    return "".join(out)

FOOT = (f"\n\n---\n*Generated from [{REPO.split('/')[-1]}@{COMMIT[:8]}]({REPO}/tree/{COMMIT}) "
        f"by `wiki/build.py`. Do not edit here: edit `wiki/pages/` in the repository.*\n")

OUT.mkdir(parents=True, exist_ok=True)
for page, txt in PAGES.items():
    txt = BOX.sub(render_box, txt)
    txt = txt.replace("{STATUS}", status_table()).replace("{CATABLE}", ca_table())
    (OUT / f"{page}.md").write_text(gh_math(txt).rstrip() + FOOT)
(OUT / "_Sidebar.md").write_text(
    "**[Home](Home)**\n\n"
    "- [The argument](The-argument)\n- [The linear system and the infinitesimal criterion](Named-statements)\n"
    "- [Results](Results)\n- [Catalogue of classical results](Catalogue)\n"
    "- [Notes on the thesis](Notes-on-the-thesis)\n"
    "- [Content addresses](Content-addresses)\n")
print(f"{len(PAGES)} pages, {len(WHERE)} declarations, commit {COMMIT[:8]}")
