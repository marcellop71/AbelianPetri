# The named statements

These six propositions are what the theorem still rests on. Eight more are now proved, among them
[divisible degrees](Results#div), [flat subsheaves](Results#flat),
[Prop. 2.1](Results#lmstab) and [stable extensions](Results#ext). Each is stated in Lean for given
$(X, L, n)$; closed over the setting of the theorem it is a single proposition, published as a CA
open point (`OpenPoints.lean`).

## Constructions

::: Named statement | can | The canonical map, on the curve | CanonicalQuotientOnCurve
The restriction $E_{C,A}|_C$ has a nonzero map to a line bundle $N$ on $C$ with
$N \otimes A \cong L|_C$. This gives the canonical map $E_{C,A} \to i_*(A^\vee \otimes K_C)$
([below](Results#can)).
:::

## Big theorems

::: Named statement | bog | Bogomolov's inequality | BogomolovSemistable
$\lambda(F) \ge 0$ for every $\mu_H$-semistable $F$ (p. 14).
:::

::: Named statement | mukai | Mukai, homogeneous kernels | MukaiKernelHomogeneous
The kernel of a surjection $E \to i_*(A^\vee \otimes K_C)$ that is $\mu_H$-semistable, with
$c_1 \cdot H = 0$ and $\chi = 0$, is homogeneous (Mukai 4.6, 4.14).
:::

## The thesis's own arguments

::: Named statement | p314 | Prop. 3.14 | Prop314
For $K$ canonical: when $\chi(E) \ne 0$ and the kernels are homogeneous, the kernel of every
nonzero $\varphi$ is unipotent.
:::

::: Named statement | p315 | Prop. 3.15 | Prop315
For $K$ canonical, given the stable extensions, every nonzero $\varphi$ with homogeneous unipotent kernel is
$e \circ \mathrm{can}$ for a nonzero endomorphism $e$ of $E$.
:::

::: Named statement | inf | The infinitesimal criterion | InfinitesimalCriterion
If $\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1$ on every smooth $C \in |L|$, the Petri map is
injective on the generic one (Prop. 1.8 [Pareschi], Cor. 1.9, Lemma 1.10).
:::
