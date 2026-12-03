# The Petri property for curves on abelian surfaces

A readable version of the Lean formalization of M. Paris, *La proprietà di Petri per curve su
superfici abeliane*, PhD thesis, Sapienza Università di Roma, 2000 (advisor G. Pareschi), in
mathematical notation.

::: Theorem | main | the Petri property | MainTheorem mainTheorem
Let $X$ be a complex abelian surface with $\mathrm{NS}(X) = \mathbb{Z}\,c_1(H)$, of type $(1,n)$
with $n \ge 2$, so that every smooth $C \in |H|$ has genus $g = n+1$. Then

1. on every smooth $C \in |H|$ there is no $g^r_d$ with $\rho(g,r,d) < -r(r+2)$ (Cor. 2.2);
2. on the generic $C \in |H|$, for $d \ne g-1$, the Petri map $\mu_0$ is injective for every
   $A$ with $h^0(A) = r+1$ and $\deg A = d$ (Prop. 3.2):

$$\mu_0 \colon H^0(C, A) \otimes H^0(C, K_C \otimes A^\vee) \longrightarrow H^0(C, K_C).$$

In Lean the polarization is an ample $L$ with $h^0(L) = n$ and $\mathrm{Pic}\,X = \mathbb{Z}[L] + \mathrm{Pic}^0 X$; the curves of $|L|$ are the zero schemes $C_t$ of the sections $t \ne 0$; *generic* means off the zero set of a nonzero polynomial in the coordinates of a basis of $H^0(X, L)$.
:::

## Where the proof stands

The theorem is **proved**: `mainTheorem : MainTheorem`, with no hypothesis left. `#print axioms`
shows only `propext`, `Classical.choice` and `Quot.sound`, and there is no `sorry`. The results the
thesis cites (Pareschi's Proposition 1.8, Lazarsfeld–Mukai bundles, Bogomolov's inequality,
Bertini, the Brill–Noether strata in the relative Picard scheme) are proved as well. The table
lists the statements the proof went through.

{STATUS}

## How to read these pages

Every box states a declaration of the Lean source in ordinary notation. Under the box:

- its **status**, read from the Lean source: *proved*; *proved from* the named statements and
  intermediate statements it takes as hypotheses (each linked); or *named statement*, not yet
  proved;
- its **content address** ([CA](https://github.com/proofinity-it/CA)): an id computed from the
  elaborated statement, independent of names and files (see [Content addresses](Content-addresses));
- the **Lean text** of the declaration, copied from the source at the commit named at the bottom
  of the page, with a link to the line.

The typeset statement is our reading of that Lean text; the Lean text is what is checked.

## Pages

- [The argument, from the theorem down](The-argument)
- [The linear system and the infinitesimal criterion](Named-statements)
- [Results, by part of the thesis](Results)
- [Catalogue: classical algebraic geometry proved along the way](Catalogue): surfaces, abelian
  varieties, curves, families, each result with its Lean name, hypotheses and gaps
- [Notes on the thesis](Notes-on-the-thesis)
- [Content addresses](Content-addresses)
