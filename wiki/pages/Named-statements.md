# The named statements

These thirteen propositions are what the theorem still rests on (a fourteenth, global
generation by a basis, is now [proved](Results#gen)). Each is stated in Lean for given
$(X, L, n)$; closed over the setting of the theorem it is a single proposition, published as a CA
open point (`OpenPoints.lean`).

## Standard results missing from the libraries

::: Named statement | chi | The irregularity is two | H1StructureTwo
$h^1(\mathcal{O}_X) \ge 2$.

This replaces $\chi(\mathcal{O}_X) = 0$, to which it is [proved equivalent](Results#r-chi). It is
the half of Hodge symmetry in degree one, $h^1(\mathcal{O}_X) \ge h^0(\Omega^1_X)$, that the
libraries do not have: $b_1 = 4$, or the vanishing of the cohomology of nontrivial
$P \in \mathrm{Pic}^0 X$, or $\chi([m]^*F) = m^4 \chi(F)$ would give it.
:::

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

::: Named statement | image | The image on the curve | ImageOnCurve
For a nonzero $\varphi : E \to i_*(A^\vee \otimes K_C)$ there are an effective $P$ and a surjection
$E \to i_*(A^\vee \otimes K_C(-P))$, and $\varphi$ is surjective when $\deg P = 0$ (Prop. 3.1).
As stated, the surjection is not tied to $\varphi$.
:::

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

::: Named statement | lmstable | Prop. 2.1 for $E$ | LMStableE
$E_{C,A}$ is $\mu_H$-stable, with $c_1 \cdot H = 2\chi(L)$, rank $h^0(A)$ and
$\chi = n - \deg A$ (Prop. 2.1).

Proved toward it: $E_{C,A}$ is a [vector bundle](Results#r-bundle), and
$\chi(F^\vee) = \chi(F)$ for vector bundles on $X$.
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
