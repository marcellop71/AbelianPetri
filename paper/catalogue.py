#!/usr/bin/env python3
"""Generate paper/catalogue.tex from the wiki Catalogue pages and the Lean sources.

    python3 paper/catalogue.py            # writes paper/catalogue.tex
    python3 paper/catalogue.py --pdf      # and runs lualatex twice

The prose comes from wiki/pages/Catalogue*.md. Under every entry the Lean text of the
declarations it names is copied from AbelianPetri/, with a link to the source line at the
commit the document was generated from. Nothing here is written by hand: edit the wiki pages
or the Lean files and regenerate.
"""
import glob, os, re, subprocess, sys, datetime

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REPO = "https://github.com/marcellop71/AbelianPetri"
PAGES = [("Catalogue-Surfaces", "Surfaces"),
         ("Catalogue-Abelian-varieties", "Abelian varieties"),
         ("Catalogue-Curves", "Curves"),
         ("Catalogue-Families", "Families, base change and Picard")]
MAXLINES = 42

def git(*a):
    return subprocess.run(["git", "-C", ROOT, *a], capture_output=True, text=True).stdout.strip()

COMMIT = git("rev-parse", "HEAD")
SHORT = COMMIT[:7]

# ---------------------------------------------------------------- Lean index
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|unsafe|public|meta)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+([^\s:({\[]+)")

def index_lean():
    idx = {}
    files = sorted(glob.glob(ROOT + "/AbelianPetri/*.lean") + glob.glob(ROOT + "/AbelianPetri/*/*.lean"))
    for f in files:
        rel = os.path.relpath(f, ROOT)
        lines = open(f, encoding="utf-8").read().split("\n")
        stack = []                       # (kind, name)
        depth = 0                        # inside a (doc) comment
        for i, l in enumerate(lines):
            was = depth
            depth = max(0, depth + l.count("/-") - l.count("-/"))
            if was:
                continue
            m = re.match(r"^(namespace|section)\s*([\w.'«»]*)", l)
            if m and (m.group(1) == "namespace" or l.strip() == "section" or m.group(2)):
                stack.append((m.group(1), m.group(2)))
                continue
            m = re.match(r"^end\s*([\w.'«»]*)\s*$", l)
            if m and stack:
                stack.pop()
                continue
            m = DECL.match(l)
            if not m:
                continue
            kind, name = m.groups()
            ns = [n for k, n in stack if k == "namespace" for n in [n]]
            full = name[7:] if name.startswith("_root_.") else ".".join(ns + [name])
            idx.setdefault(full, (rel, i, kind, lines))
    return idx

def lean_text(entry):
    rel, i, kind, lines = entry
    out = []
    j = i
    if lines[j].startswith("@[") and not DECL.match(re.sub(r"^@\[[^\]]*\]\s*", "", lines[j])):
        j += 1
    while j < len(lines) and len(out) < MAXLINES:
        l = lines[j]
        if kind in ("theorem", "lemma", "instance"):
            k = l.find(":=")
            if k >= 0:
                if l[:k].rstrip():
                    out.append(l[:k].rstrip())
                break
            if l.rstrip().endswith(" where") or l.strip() == "where":
                out.append(l); break
            if not l.strip():
                break
            out.append(l)
        else:
            if not l.strip() or (out and (l.startswith("/--") or l.startswith("@[") or DECL.match(l))):
                break
            out.append(l)
        j += 1
    else:
        if j < len(lines) and lines[j].strip():
            out.append("  …")
    return "\n".join(out)

LEAN = index_lean()

# ---------------------------------------------------------------- markdown → LaTeX
TOK = re.compile(r"(\$\$.*?\$\$|`[^`]*`|\$[^$]*\$)", re.S)
SPECIAL = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "#": r"\#", "_": r"\_",
           "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\^{}"}

def esc(t):
    return "".join(SPECIAL.get(c, c) for c in t)

def esc_code(t):
    t = esc(t)
    t = re.sub(r"(\.|/|\\_)(?=\w)", r"\1\\allowbreak{}", t)
    t = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", r"\\allowbreak{}", t)
    return t

LABELS = {"Catalogue": "sec:conventions"}
for p, _ in PAGES:
    LABELS[p] = "sec:" + p

def link(m):
    text, url = m.group(1), m.group(2)
    if url.startswith("http"):
        return "\x00href{" + url + "}{" + text + "\x00}"
    page = url.split("#")[0]
    if page in LABELS:
        return "\x00hyperref[" + LABELS[page] + "]{" + text + "\x00}"
    return text

def inline(text):
    """Convert a run of markdown inline text. Bold and italic may span math and code."""
    text = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", link, text)
    parts = TOK.split(text)
    out = []
    bold = ital = quote = False
    for k, p in enumerate(parts):
        if k % 2:
            if p.startswith("$$"):
                out.append("\\[" + p[2:-2].strip() + "\\]")
            elif p.startswith("`"):
                out.append("\\code{" + esc_code(p[1:-1]) + "}")
            else:
                out.append(p)
            continue
        i = 0; buf = ""
        while i < len(p):
            if p.startswith("**", i):
                buf += "}" if bold else "\\textbf{"; bold = not bold; i += 2
            elif p[i] == "*" and (ital or (i + 1 < len(p) and not p[i + 1].isspace())):
                buf += "}" if ital else "\\emph{"; ital = not ital; i += 1
            elif p[i] == "\x00":
                j = i + 1
                if p.startswith("\x00}", i):
                    buf += "}"; i += 2
                else:
                    k2 = p.index("]{", i) if p.startswith("\x00hyperref", i) else p.index("}{", i)
                    buf += "\\" + p[j:k2 + 2]; i = k2 + 2
            elif p[i] == '"':
                buf += "''" if quote else "``"; quote = not quote; i += 1
            else:
                buf += SPECIAL.get(p[i], p[i]); i += 1
        out.append(buf)
    s = "".join(out)
    if bold or ital:
        s += "}" * (int(bold) + int(ital))
    return s

def split_row(row):
    cells, cur, mode = [], "", None
    for ch in row.strip().strip("|") + "|":
        if mode is None and ch == "|":
            cells.append(cur.strip()); cur = ""; continue
        if ch in "$`":
            mode = None if mode == ch else (ch if mode is None else mode)
        cur += ch
    return cells

def table(rows):
    head = split_row(rows[0]); body = [split_row(r) for r in rows[2:]]
    n = len(head)
    # column widths from the content: proportional to the square root of the longest cell
    longest = [max([len(r[k]) if k < len(r) else 0 for r in body + [head]] + [6]) for k in range(n)]
    w = [min(x, 400) ** 0.5 for x in longest]
    widths = [(0.97 - 0.03 * n) * x / sum(w) for x in w]
    spec = "".join(">{\\raggedright\\arraybackslash}p{%.2f\\linewidth}" % w for w in widths)
    o = ["{\\small\\begin{longtable}{" + spec + "}", "\\toprule",
         " & ".join("\\textbf{" + inline(c) + "}" for c in head) + " \\\\", "\\midrule", "\\endhead"]
    for r in body:
        r = (r + [""] * n)[:n]
        o.append(" & ".join(inline(c) for c in r) + " \\\\[0.4ex]")
    o += ["\\bottomrule", "\\end{longtable}}"]
    return "\n".join(o)

ITEM = re.compile(r"^(\s*)(-|\d+\.)\s+(.*)$")

def listing(lines):
    """Nested bullet / numbered lists by indentation."""
    out, stack = [], []          # stack of (indent, env)
    cur = None
    def flush():
        nonlocal cur
        if cur is not None:
            out.append("\\item " + inline("\n".join(cur))); cur = None
    for l in lines:
        m = ITEM.match(l)
        if m:
            flush()
            ind = len(m.group(1)); env = "itemize" if m.group(2) == "-" else "enumerate"
            while stack and stack[-1][0] > ind:
                out.append("\\end{" + stack.pop()[1] + "}")
            if not stack or stack[-1][0] < ind:
                stack.append((ind, env)); out.append("\\begin{" + env + "}")
            cur = [m.group(3)]
        elif cur is not None:
            cur.append(l.strip())
    flush()
    while stack:
        out.append("\\end{" + stack.pop()[1] + "}")
    return "\n".join(out)

SEEN = {}
MISSING = []

def lean_blocks(text):
    names = []
    for m in re.finditer(r"`(AbelianPetri(?:\.[\w']+)+)[ `]", text):
        if m.group(1) not in names:
            names.append(m.group(1))
    # a statement in setting form: show the statement it closes over as well
    for n in list(names):
        e = LEAN.get(n)
        if e and e[2] == "def":
            m = re.search(r"OnEverySetting fun [^=]*=>\s*([\w.']+)", lean_text(e))
            if m:
                for cand in ("AbelianPetri." + m.group(1), n.rsplit(".", 1)[0] + "." + m.group(1)):
                    if cand in LEAN and cand not in names:
                        names.insert(names.index(n) + 1, cand); break
    out = []
    for n in names:
        if n in SEEN:
            continue
        e = LEAN.get(n)
        if e is None:
            MISSING.append(n); continue
        rel, i = e[0], e[1]
        SEEN[n] = (rel, i + 1)
        url = "%s/blob/%s/%s#L%d" % (REPO, COMMIT, rel, i + 1)
        out.append("\\leansrc{%s}{%s}{%s}\\label{lean:%s}" % (
            url.replace("#", "\\#").replace("%", "\\%"), esc_code("%s:%d" % (rel, i + 1)), esc_code(n), n))
        out.append("\\begin{leancode}\n" + lean_text(e) + "\n\\end{leancode}")
    return "\n".join(out)

def convert(md, entries=True, level="subsection"):
    """Blocks of one page. With `entries`, statements are set off and Lean text is added."""
    lines = md.split("\n")
    out = []; i = 0
    first_list_seen = True
    while i < len(lines):
        l = lines[i]
        if not l.strip() or l.strip() == "---":
            i += 1; continue
        if l.startswith("## "):
            out.append("\\%s{%s}" % (level, inline(l[3:].strip()))); first_list_seen = False
            i += 1; continue
        if l.startswith("# "):
            i += 1; continue
        if l.startswith("|"):
            j = i
            while j < len(lines) and lines[j].startswith("|"):
                j += 1
            out.append(table(lines[i:j]))
            if entries:
                out.append(lean_blocks("\n".join(lines[i:j])))
            i = j; continue
        if ITEM.match(l):
            j = i
            while j < len(lines) and (ITEM.match(lines[j]) or (lines[j].startswith(" ") and lines[j].strip())
                                      or (not lines[j].strip() and j + 1 < len(lines)
                                          and (lines[j + 1].startswith("  ") and lines[j + 1].strip()))):
                j += 1
            block = [x for x in lines[i:j] if x.strip()]
            out.append("{\\small\n" + listing(block) + "\n}")
            if entries:
                out.append(lean_blocks("\n".join(block)))
            first_list_seen = True
            i = j; continue
        # paragraph (may contain display math)
        j = i; indisp = False; par = []
        while j < len(lines):
            x = lines[j]
            if x.strip() == "$$":
                indisp = not indisp; par.append(x); j += 1; continue
            if not indisp and (not x.strip() or x.startswith("## ") or x.startswith("|") or ITEM.match(x)
                               or x.strip() == "---"):
                # a display block may follow a blank line and still belong to the statement
                k = j
                while k < len(lines) and not lines[k].strip():
                    k += 1
                if (k < len(lines) and lines[k].strip() == "$$" and not x.strip()) or \
                   (par and par[-1].strip() == "$$" and k < len(lines) and not x.strip()
                    and not (lines[k].startswith("## ") or lines[k].startswith("|") or ITEM.match(lines[k])
                             or lines[k].strip() == "---" or lines[k].startswith("**"))):
                    par.append(""); j = k; continue
                break
            par.append(x); j += 1
        text = inline("\n".join(par))
        if entries and (not first_list_seen or par[0].startswith("**")):
            out.append("\\begin{statement}\n" + text + "\n\\end{statement}")
            if par[0].startswith("**"):
                first_list_seen = True
        else:
            out.append(text)
        i = j
    return "\n\n".join(x for x in out if x)

def page(name):
    return open(os.path.join(ROOT, "wiki", "pages", name + ".md"), encoding="utf-8").read()

def intro_of(md):
    body = md.split("\n", 1)[1]
    return body.split("\n## ", 1)[0].replace("\n---\n", "\n")

def main():
    idx = page("Catalogue")
    conv = "## How the objects are encoded" + idx.split("## How the objects are encoded", 1)[1]
    conv = conv.replace("The pages refer to these conventions. Read them once.",
                        "The entries refer to these conventions.")
    conv = conv.replace("## How the objects are encoded\n", "")
    n_entries = sum(page(p).count("\n## ") for p, _ in PAGES)
    body = []
    for p, title in PAGES:
        md = page(p)
        body.append("\\section{%s}\\label{sec:%s}" % (title, p))
        body.append(convert(intro_of(md), entries=False))
        body.append(convert("## " + md.split("\n## ", 1)[1]))
    conventions = convert(conv, entries=False)
    index = ["\\section*{Index of Lean declarations}\\addcontentsline{toc}{section}{Index of Lean declarations}\\markboth{Index of Lean declarations}{}",
             "Each name links to its source line; the number is the page where its Lean text is shown.\n",
             "{\\footnotesize\\begin{longtable}{@{}>{\\raggedright\\arraybackslash}p{0.60\\linewidth}"
             ">{\\raggedright\\arraybackslash}p{0.30\\linewidth}r@{}}"]
    for n in sorted(SEEN, key=lambda s: s.split(".")[-1].lower()):
        rel, ln = SEEN[n]
        url = "%s/blob/%s/%s\\#L%d" % (REPO, COMMIT, rel, ln)
        index.append("\\href{%s}{\\code{%s}} & \\code{%s} & \\pageref{lean:%s} \\\\" % (
            url, esc_code(n[len("AbelianPetri."):]), esc_code(rel[len("AbelianPetri/"):] + ":%d" % ln), n))
    index.append("\\end{longtable}}")
    date = datetime.date.today().strftime("%B %Y")
    tex = TEMPLATE % dict(date=date, short=SHORT, commit=COMMIT, repo=REPO, n=n_entries, m=len(SEEN),
                          conventions=conventions, body="\n\n".join(body), index="\n".join(index))
    open(os.path.join(HERE, "catalogue.tex"), "w", encoding="utf-8").write(tex)
    print("catalogue.tex: %d entries, %d Lean declarations, commit %s" % (n_entries, len(SEEN), SHORT))
    if MISSING:
        print("NOT FOUND in the sources:", ", ".join(sorted(set(MISSING))))
    if "--pdf" in sys.argv:
        for _ in range(3):
            r = subprocess.run(["lualatex", "-interaction=nonstopmode", "-halt-on-error", "catalogue.tex"],
                               cwd=HERE, capture_output=True, text=True)
            if r.returncode:
                print(r.stdout[-3000:]); sys.exit(1)
        print("catalogue.pdf written")

TEMPLATE = r"""%% GENERATED by paper/catalogue.py from wiki/pages/Catalogue*.md and AbelianPetri/*.lean.
%% Do not edit: change the sources and regenerate.
\documentclass[10pt,a4paper]{article}
\input{preamble.tex}
\title{Classical algebraic geometry in Lean:\\ a reader's guide to the AbelianPetri library}
\author{Marcello Paris}
\date{%(date)s \\[0.6ex] {\normalsize\sffamily generated from \href{%(repo)s/tree/%(commit)s}{AbelianPetri@%(short)s}}}

\begin{document}
\maketitle

\begin{notice}
\textbf{This document is a reading aid, generated from the code.} It makes the Lean statements of
the \href{%(repo)s}{AbelianPetri} library easier to read; it does not replace them and adds no
mathematics of its own. The authority is the Lean source: each entry reproduces the Lean text of
the declarations it describes, with a link to the line it is copied from, at the commit named
above. Where the prose and the Lean text differ, the Lean text is what has been proved.
\end{notice}

\section*{What this is}

The algebraic geometry of a first graduate course is still thinly represented in proof
assistants. Schemes, sheaves of modules and many properties of morphisms are in Mathlib; the
classical theory built on them, of curves, surfaces and abelian varieties, mostly is not. This
guide lists what one library adds: %(n)d classical results, naming %(m)d Lean declarations, on
surfaces, abelian varieties, curves and families, each in ordinary notation next to its Lean
text. It is written for algebraic geometers who want to know what is available in Lean today,
and in what form.

\paragraph{The occasion.} The results were proved on the way to a theorem on the Petri property
for curves on abelian surfaces (M.~Paris, PhD thesis, Roma, 2000;
\href{%(repo)s/blob/%(commit)s/AbelianPetri/Statement.lean}{\code{AbelianPetri.MainTheorem}},
proved as \href{%(repo)s/blob/%(commit)s/AbelianPetri/Petri/MainProof.lean}{\code{mainTheorem}}).
That theorem is of specialised interest and is not the subject here. It was a good excuse: its
proof passes through the Lazarsfeld--Mukai bundle and Bogomolov's inequality, the group $K(L)$
and Mumford's vanishing, Bertini's theorem, first-order deformations, and the Brill--Noether
strata of a linear system; and since the formal proof assumes none of the results it cites, each
of these had to be proved. The steps that only serve that proof are not listed.

\paragraph{Other formalizations.} This library stands on others, and is one of several recent
efforts. The list is a snapshot of December 2026 and surely incomplete.
\begin{itemize}
\item \href{https://github.com/leanprover-community/mathlib4}{Mathlib}: schemes and their
  morphisms, sheaves of modules, and the group law on Weierstrass elliptic curves
  (\href{https://arxiv.org/abs/2302.10640}{Angdinata--Xu}).
\item \href{https://github.com/AxiomMath/Stacks}{Axiom's formalization of the Stacks Project}
  (November 2026), on which this library is built: it supplies, among much else, cohomology of
  sheaves, Serre duality, Riemann--Roch for curves, ample sheaves, the Picard group and abelian
  varieties. On top of it Axiom formalized
  \href{https://github.com/AxiomMath/MMP}{the minimal model program in dimension at most four}
  and \href{https://github.com/AxiomMath/Mordell}{Faltings' theorem}; this library uses both,
  for the Hodge decomposition in degree one and for $\mathrm{Pic}^0$ of an abelian variety.
\item Fermat's Last Theorem: the
  \href{https://imperialcollegelondon.github.io/FLT}{Imperial College project} led by K.~Buzzard,
  and \href{https://www.anthropic.com/research/formalizing-fermats-last-theorem}{a complete proof
  produced by Anthropic's Claude}.
\item Smaller projects on single topics, for instance
  \href{https://cguth7.github.io/projects/roch-riemann/}{Riemann's inequality for curves through
  function fields} and
  \href{https://github.com/AxelDlv00/LeanAlgebraicGeometry}{the Jacobian of a curve}.
\end{itemize}
A search at the time of writing found no other formalization of Bogomolov's inequality, of the
vanishing theorems and the group $K(L)$ on an abelian variety, or of statements of
Brill--Noether--Petri type; corrections are welcome.

\paragraph{How to read an entry.} Each entry has a title and

\begin{itemize}
\item the statement in classical notation, set off by a blue rule;
\item \textbf{Lean}: the declarations that state and prove it. A result is often stated as a
  named proposition (a \code{def} of type \code{Prop}) and proved by a theorem of that type; both
  are named;
\item \textbf{Hypotheses in Lean}: what the Lean statement assumes, which is sometimes more than
  the classical statement needs;
\item \textbf{Gap}: where the Lean statement is narrower than the classical one, or uses a
  stand-in for a classical object;
\item \textbf{Rests on}: the results of the libraries it depends on (Mathlib, Stacks, MMP,
  Mordell), or of the literature as the docstrings cite it;
\item the Lean text of each declaration, copied from the source. The line above it is a link:
  the qualified name on the left, file and line on the right. A theorem is shown up to its
  \code{:=}; the proof is in the source.
\end{itemize}

\paragraph{What ``proved'' means.} Every declaration listed has status \emph{proved} in the
registry of the repository: its proof is checked by the Lean kernel and depends on no axiom
beyond \code{propext}, \code{Classical.choice} and \code{Quot.sound}, with no \code{sorry}.

\tableofcontents

\newpage
\section{How the objects are encoded}\label{sec:conventions}

%(conventions)s

%(body)s

\newpage
%(index)s

\end{document}
"""

if __name__ == "__main__":
    main()
