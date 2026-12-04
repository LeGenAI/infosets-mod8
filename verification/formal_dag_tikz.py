#!/usr/bin/env python3
"""Draw the dependency DAG of the formal proofs (TikZ): verification/formal_dag.tex, compiled to formal_dag.pdf.

Results proved together are drawn as one box. The arrows are the transitive reduction of the uses read off the Lean
proof terms (formal_dag_edges.txt, written by formal_dag.lean), merged per box; the script stops if the drawn arrows
differ from them, or if a statement of the challenge is in no box. An asterisk marks a box one of whose statements
uses a cited theorem (a named axiom of Cited.lean), computed per statement; since run 20261205-greene there are
no named axioms, so no dashed box and no asterisk is drawn.
Usage: python3 formal_dag_tikz.py RUN-TAG  (then: pdflatex formal_dag.tex)
       python3 formal_dag_tikz.py --paper     (writes the figure into ../paper.tex between the markers
                                               "% BEGIN formal DAG" and "% END formal DAG", titles by \\ref)
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CHALLENGE = ROOT / "ComparatorChallenges/InfoSetsMod8Challenge.lean"
PAPER = "--paper" in sys.argv[1:]
RUN = next((a for a in sys.argv[1:] if a != "--paper"), "(not yet run)")
DX, DY = 4.0, 2.5
HW = 1.49  # half width of a box


def px(c):
    return c * DX


def py(r):
    return -r * DY


# box: (column, row, colour key, title, description, Lean statements); colour key "c" = cited result (dashed)
BOXES = {
    "A": (0, 0, "S2", r"Lemma 2.1", r"puncturing and\\shortening",
          "lem_2_1_i lem_2_1_ii lem_2_1_iii"),
    "B": (1, 0, "S2", r"Lemma 2.2", r"characteristic\\vectors $R(\cC)$", "lem_2_2_a lem_2_2_b lem_2_2_c lem_2_2_d"),
    "C": (2, 0, "S2", r"Lemmas 2.3, 2.4", r"$W_\cC(1,\mathrm{i})$ and the\\Brown invariant $\beta$",
          "lem_2_3_a lem_2_3_b lem_2_3_c lem_2_4 lem_2_4_beta"),
    "G": (3, 0, "S4", r"Lemma 4.1", r"one step for a\\nonzero hull",
          "lem_4_1_pre lem_4_1_count lem_4_1_a lem_4_1_b lem_4_1_c"),
    "H": (3, 1, "S4", r"Lemmas 4.2, 4.3", r"one step for\\an LCD code", "lem_4_2 lem_4_3"),
    "D": (0, 1, "S2", r"Remark 2.5", r"principal\\tripartition", "rem_2_5_0 rem_2_5_1 rem_2_5_2 rem_2_5_3"),
    "S": (1, 1, "S7", r"Remark 7.3", r"duality $\cC\mapsto\cC^\perp$", "rem_7_3"),
    "T": (2, 1, "M", r"Theorem 1.1\\Equation (2)", r"$N(\cC)$ modulo $8$", "thm_1_1 thm_1_1_sum thm_1_1_welldef"),
    "Q": (0, 2, "S7", r"Remark 7.4", r"M\"obius formula;\\modulo $8$ and $16$", "rem_7_4"),
    "L": (1, 2, "S1", r"Section 2.4\\Corollary 1.5", r"the Tutte value\\$T_M(\mathrm{i},-\mathrm{i})$",
          "tutte_one_one cor_1_5_i cor_1_5_ii cor_1_5_b0 cor_1_5_b1"),
    "K": (2, 2, "S1", r"Corollaries 1.2,~1.4", r"small hulls;\\$N(\cC)$ modulo $4$",
          "cor_1_2_a cor_1_2_b cor_1_2_c cor_1_2_d cor_1_2_e cor_1_4_i cor_1_4_ii cor_1_4_iii"),
    "R": (3, 2, "S7", r"Remark 7.1", r"divisibility\\by $2$, $4$, $8$", "rem_7_1"),
    "M": (2, 3, "S6", r"Corollaries 6.1,~6.2", r"self-orthogonal and\\self-dual codes",
          "cor_6_1 cor_6_1_selfdual cor_6_2 cor_6_2_particular"),
    "F": (0, 3, "S3", r"Lemma 3.1\\Remark 3.2(1)", r"$\det(GG^\top)$\\modulo $8$", "lem_3_1 rem_3_2_1"),
    "N": (1, 3, "S6", r"Corollaries 6.3,~6.4", r"Arf invariant;\\orthonormal $0/1$\\matrices", "cor_6_3 cor_6_4"),
    "O": (3, 3, "S6", r"Section 6.4\\Corollary 6.5", r"spanning trees\\$\tau(\Gamma)$ modulo $8$",
          "cutSpace_dim cor_6_5_a cor_6_5_b cor_6_5_c"),
}
ROUTES = [  # (used, user, path)
    ("A", "D", "(A) -- (D)"), ("A", "T", "(A.south east) -- ([xshift=-9mm]T.north)"),
    ("B", "T", "(B.south east) -- ([xshift=-4mm]T.north)"), ("C", "T", "(C) -- (T)"),
    ("G", "T", "(G.south west) -- ([xshift=6mm]T.north)"), ("H", "T", "(H) -- (T)"),
    ("D", "S", "(D) -- (S)"), ("T", "S", "(T) -- (S)"), ("D", "L", "(D.south east) -- ([xshift=-6mm]L.north)"),
    ("T", "K", "(T) -- (K)"), ("K", "L", "(K) -- (L)"), ("K", "R", "(K) -- (R)"),
    ("K", "M", "(K) -- (M)"), ("K", "N", "(K.south west) -- ([xshift=6mm]N.north)"),
    ("K", "O", "(K.south east) -- ([xshift=-6mm]O.north)"), ("F", "N", "(F) -- (N)"),
]
# titles and cited-box texts used in the paper (cross-references instead of numbers)
PAPER_TITLES = {
    "A": r"Lemma~\ref{lem:dc}", "B": r"Lemma~\ref{lem:char}", "C": r"Lemmas~\ref{lem:lcd},~\ref{lem:W}",
    "G": r"Lemma~\ref{lem:hull}", "H": r"Lemmas~\ref{lem:odd},~\ref{lem:even}",
    "D": r"Remark~\ref{rem:tripartition}", "S": r"Remark~\ref{rem:duality}",
    "T": r"Theorem~\ref{thm:main}\\Equation~(\ref{eq:mainR})", "Q": r"Remark~\ref{rem:mobius}",
    "L": r"Section~\ref{sec:matroids}\\Corollary~\ref{cor:tutte}",
    "K": r"Corollaries~\ref{cor:explicit},~\ref{cor:mod4}", "R": r"Remark~\ref{rem:berman}",
    "M": r"Corollaries~\ref{cor:selforth},~\ref{cor:selfdual16}",
    "F": r"Lemma~\ref{lem:leibniz}\\Remark~\ref{rem:det}(1)",
    "N": r"Corollaries~\ref{cor:arf},~\ref{cor:orthonormal}",
    "O": r"Section~\ref{sec:trees}\\Corollary~\ref{cor:trees}",
}
GROUP = {s: g for g, v in BOXES.items() for s in v[5].split()}
COLOURS = {"S1": "4A6FA5", "S2": "5C6F8A", "S3": "8A5C7A", "S4": "B5651D", "M": "2E7D5B", "S6": "6A4C93",
           "S7": "7A7A3A"}


def reach_all(succ):
    R = {}
    for n in succ:
        seen, todo = set(), list(succ[n])
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo.extend(succ.get(m, ()))
        R[n] = seen
    return R


def computed():
    names = re.findall(r"^theorem (\S+)", CHALLENGE.read_text(), re.M)
    missing = [n for n in names if n not in GROUP]
    assert not missing, f"statements in no box: {missing}"
    stmt_edges, edges = set(), set()
    for line in (HERE / "formal_dag_edges.txt").read_text().splitlines():
        p = line.split()
        if p and p[0] in ("EDGE", "CITED"):
            used = p[2].replace("InfoSetsMod8.", "").replace("Formal.", "")
            stmt_edges.add((used, p[1]))
            if GROUP[used] != GROUP[p[1]]:
                edges.add((GROUP[used], GROUP[p[1]]))
    R = reach_all({n: {b for a, b in edges if a == n} for n in BOXES})
    red = {(a, b) for a, b in edges if not any(c != b and b in R[c] for c in R[a])}
    RS = reach_all({s: {b for a, b in stmt_edges if a == s} for s in GROUP})
    axioms = [s for s in GROUP if s.startswith("Cited.")]
    cited_stmts = {s for a in axioms for s in RS[a]}
    cited = {GROUP[s] for s in cited_stmts}
    return red, cited, len(cited_stmts), len(names), len(stmt_edges)


def tikz(cited_users, paper=False):
    L = ["".join(rf"\definecolor{{dag{k}}}{{HTML}}{{{v}}}" for k, v in COLOURS.items()) + "%",
         r"""\begin{tikzpicture}[x=1cm,y=1cm,font=\fontsize{8}{9.4}\selectfont,
  box/.style={rectangle,rounded corners=2pt,align=flush center,text width=2.95cm,minimum height=1.25cm,inner sep=2.5pt,
    line width=.6pt},
  arr/.style={-{Stealth[length=1.8mm,width=1.3mm]},line width=.6pt,draw=black!60,rounded corners=2pt},
  astmark/.style={anchor=south west,inner sep=0.6pt,font=\fontsize{9}{9}\selectfont}]"""]
    for g, (c, r, col, title, desc, _) in BOXES.items():
        x, y = px(c), py(r)
        if paper:
            if col == "c":
                desc = PAPER_TITLES[g]
            else:
                title = PAPER_TITLES[g]
        if col == "c":
            L.append(rf"\node[box,draw=black!45,dashed,fill=black!3,text=black!75] ({g}) at ({x:.2f},{y:.2f}) "
                     rf"{{\itshape {desc}}};")
            continue
        head = r"\textbf{" + title.replace(r"\\", r"}\\\textbf{") + "}"
        lw = "line width=1.2pt" if col == "M" else "line width=.6pt"
        L.append(rf"\node[box,draw=dag{col},{lw},fill=dag{col}!8] ({g}) at ({x:.2f},{y:.2f}) {{{head}\\{desc}}};")
        if g in cited_users:
            L.append(rf"\node[astmark] at ([xshift=-0.4pt,yshift=-1.6pt]{g}.north east) {{$\ast$}};")
    for a, b, path in ROUTES:
        L.append(rf"\draw[arr] {path};")
    L.append(r"\end{tikzpicture}")
    return "\n".join(L)


def main():
    red, cited_users, ncited, nstat, nedges = computed()
    drawn = {(a, b) for a, b, _ in ROUTES}
    assert drawn == red, f"drawn arrows differ from the proof terms: missing {red - drawn}, extra {drawn - red}"
    if ncited:
        axioms_sentence = (r"""Dashed boxes are cited theorems, taken as named axioms; an asterisk marks a box with a
statement whose proof uses one (""" + str(ncited) + r""" statements). All """ + str(nstat) + r""" statements are certified by the
Lean Comparator, run """ + RUN + ".")
    else:
        axioms_sentence = (r"""All """ + str(nstat) + r""" statements are proved from the standard axioms of Lean
(\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}) only and certified by the Lean Comparator, run
""" + RUN + ".")
    doc = (r"""\documentclass[border=6pt]{standalone}
\usepackage{amsmath,amssymb}
\usepackage{tikz}
\usetikzlibrary{arrows.meta}
\newcommand{\cC}{\mathcal C}
\begin{document}
\begin{minipage}{15.6cm}
\centering
""" + tikz(cited_users) + r"""

\medskip
\raggedright
{\fontsize{8}{9.6}\selectfont \textbf{Dependencies among the formal proofs} of \emph{The number of information sets of a
binary code modulo $8$}. Each box holds the Lean statements of the results named in it (""" + str(nstat) + r""" statements in
all); an arrow means that a proof uses a statement of the box it starts from (the transitive reduction of the uses read
off the Lean proof terms). """ + axioms_sentence + r"""\par}
\end{minipage}
\end{document}
""")
    if PAPER:
        tex = HERE.parent / "paper.tex"
        text = tex.read_text()
        a, b = "% BEGIN formal DAG\n", "% END formal DAG\n"
        assert text.count(a) == 1 and text.count(b) == 1, "markers missing in paper.tex"
        i, j = text.index(a) + len(a), text.index(b)
        tex.write_text(text[:i] + tikz(cited_users, paper=True) + "\n" + text[j:])
        print(f"paper.tex: figure written ({len(BOXES)} boxes, {len(ROUTES)} arrows); asterisks on "
              f"{sorted(cited_users)}")
        return
    (HERE / "formal_dag.tex").write_text(doc)
    print(f"formal_dag.tex: {len(BOXES)} boxes, {len(ROUTES)} arrows = transitive reduction of {nedges} statement "
          f"uses; asterisks on {sorted(cited_users)}")


if __name__ == "__main__":
    main()
