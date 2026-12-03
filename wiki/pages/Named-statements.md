# The named statements

These eleven propositions are what the theorem still rests on (three more are now proved:
[global generation by a basis](Results#gen), [$\chi(\mathcal{O}_X) = 0$](Results#chi) and
[the image on the curve](Results#image); the invariants in Prop. 2.1 are [proved](Results#lminv)). Each is stated in Lean for given
$(X, L, n)$; closed over the setting of the theorem it is a single proposition, published as a CA
open point (`OpenPoints.lean`).

## Standard results missing from the libraries

::: Named statement | degdiv | Degrees are divisible | DegreeDivisible
For every coherent $F$: $c_1(F) \cdot H \in 2\chi(H)\,\mathbb{Z}$. This is
$\mathrm{NS}(X) = \mathbb{Z}H$, a hypothesis of the thesis; it needs determinants of coherent
sheaves.
:::

::: Named statement | flat | Flat subsheaves of trivial sheaves | FlatInTrivial
A subsheaf $G \subseteq \mathcal{O}_X^m$ with $c_1(G) \cdot H = 0$ lies in a trivial subsheaf
$\mathcal{O}_X^k \subseteq \mathcal{O}_X^m$ with $k = \operatorname{rk} G$.
:::

::: Named statement | count | Counting homomorphisms | HomCount
If every nonzero $\varphi : E \to i_*(A^\vee \otimes K_C)$ factors through the canonical map and
every nonzero endomorphism of $E$ is invertible, then $\hom(E, i_*(A^\vee \otimes K_C)) = 1$ (§3).
:::

## Constructions

::: Named statement | can | The canonical map | CanonicalMap
There is a nonzero surjection $E_{C,A} \to i_*(A^\vee \otimes K_C)$ (§3).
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

::: Named statement | lmstable | Prop. 2.1: stability of $E$ | LMStability
$E_{C,A}$ is $\mu_H$-stable (Prop. 2.1). Its invariants, $c_1 \cdot H = 2\chi(L)$, rank $h^0(A)$ and
$\chi = n - \deg A$, are [proved](Results#lminv).
:::

::: Named statement | p314 | Prop. 3.14 | Prop314
When $\chi(E) \ne 0$ and the kernels are homogeneous, the kernel of every nonzero $\varphi$ is
unipotent.
:::

::: Named statement | ext | Prop. 3.15, stable extensions | ExtensionStable
A non-split extension of $E$ by $\mathcal{O}_X^m$ splits off a trivial summand of smaller rank and
a $\mu_H$-stable part. See [Notes](Notes-on-the-thesis#stable-extensions).
:::

::: Named statement | p315 | Prop. 3.15 | Prop315
Given the stable extensions, every nonzero $\varphi$ with homogeneous unipotent kernel is
$e \circ \mathrm{can}$ for a nonzero endomorphism $e$ of $E$.
:::

::: Named statement | inf | The infinitesimal criterion | InfinitesimalCriterion
If $\hom(E_{C,A}, i_*(A^\vee \otimes K_C)) = 1$ on every smooth $C \in |L|$, the Petri map is
injective on the generic one (Prop. 1.8 [Pareschi], Cor. 1.9, Lemma 1.10).
:::
