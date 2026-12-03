# Notes on the thesis

## Degrees above g − 1

Prop. 3.15 and Cor. 3.16 assume $\chi(E) = (g-1) - d > 0$, so only $d < g-1$ is covered. The case
$d > g-1$ follows by the symmetry $A \mapsto K_C \otimes A^\vee$ ([reduction to the base
case](Results#r-basecase)), which the thesis does not state. The base-point reduction (Avvertenza,
p. 8) could land in degree $g-1$; passing to $K - A$ first avoids it.

## Stable extensions

Prop. 3.15 cites the stability induction of Prop. 2.3 for extensions by $V \otimes \mathcal{O}_X$.
That induction uses distinct $\alpha_i \in \mathrm{Pic}^0 X$; with all $\alpha_i = \mathcal{O}_X$
the stability needs its own argument. A direct sketch, in the docstring of `ExtensionStable`, uses
the stability of $E$, $\mathrm{NS}(X) = \mathbb{Z}H$, $c_1(E) = c_1(H)$ and
$\mathrm{Ext}^1(\mathcal{O}_Z, \mathcal{O}_X) = 0$ for zero-dimensional $Z$.

## The zero section

The curves of $|L|$ are the $C_t$ with $t \ne 0$. The zero section cuts out all of $X$, smooth
but of dimension two; without $t \ne 0$ part 1 and the adjunction statement are false on every
abelian surface. Until commit `c31cadf` the formalization omitted it.

::: Theorem | zero | The zero section is not a curve | not_isSmoothCurveOfGenus_zero
For $t = 0$, $C_t = X$ is smooth but not a curve of any genus.
:::

## Slips

The proof of 3.11 cites "3.11"; Cor. 2.2 lacks a minus sign; in 3.11 "se si avesse
$c_1(\ker\psi)$" is missing "$= 0$".
