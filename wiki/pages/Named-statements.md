# The named statements

These three propositions are what the theorem still rests on. Twelve more are now proved or no
longer needed, among them [Bogomolov's inequality](Results#bog), [divisible degrees](Results#div), [flat subsheaves](Results#flat),
[Prop. 2.1](Results#lmstab), [stable extensions](Results#ext) and
[Prop. 3.15](Results#p315), whose new proof makes Mukai's theorem and Prop. 3.14 unnecessary.
Each is stated in Lean for given $(X, L, n)$; closed over the setting of the theorem it is a
single proposition, published as a CA open point (`OpenPoints.lean`).

## A construction

::: Named statement | cs | The canonical sequence | CokernelOnCurve
For $K$ canonical, the map $\iota \colon H^0(A)^\vee \otimes \mathcal{O}_X \to E_{C,A}$ dual to
$E^\vee \subset H^0(A) \otimes \mathcal{O}_X$, which is injective ([proved](Results#cs)), has cokernel
$i_*N$ for a line bundle $N$ on $C$ with $N \otimes A \cong L|_C$; classically
$\mathcal{E}xt^1(i_*A, \mathcal{O}_X) \cong i_*(A^\vee \otimes K_C)$ (p. 8, §3). Then
$0 \to \mathcal{O}_X^h \to E_{C,A} \to i_*(A^\vee \otimes K_C) \to 0$ is exact.
:::

## A standard result missing from the libraries

::: Named statement | chiend | Riemann–Roch for $\mathrm{End}\,F$ | ChiEndFormula
For a $\mu_H$-stable vector bundle $F$ of rank $r$:
$\chi(F^\vee \otimes F) = 2r\chi(F) - (c_1(F) \cdot H)^2 / H^2$. On the abelian surface
$\chi = \mathrm{ch}_2$ and $c_1(F)$ is numerically a multiple of $H$; the libraries have no
$\mathrm{ch}_2$ of vector bundles yet.
:::

## The thesis's own argument

::: Named statement | inf | The infinitesimal criterion | InfinitesimalCriterion
If $\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1$ on every smooth $C \in |L|$, the Petri map is
injective on the generic one (Prop. 1.8 [Pareschi], Cor. 1.9, Lemma 1.10).
:::
