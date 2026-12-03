# Catalogue: classical algebraic geometry proved in this repository

These pages list the classical results the formalization proves along the way. They are written
for algebraic geometers who want to know what is available in Lean today, and in what form.

Every entry has **status proved** in the registry
(`registry/declarations.json`). That status means no open point is reached from the statement's
hypotheses, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.
Results proved *from* a named statement that is still open are not listed. Pure plumbing is
left out as well.

## Pages

- [Surfaces](Catalogue-Surfaces): sheaves on a proper surface, Hodge symmetry in degree one,
  Bertini in characteristic $0$, intersection numbers.
- [Abelian varieties](Catalogue-Abelian-varieties): the abelian surface. This covers
  $\chi(\mathcal O_X) = 0$, Kodaira vanishing in the form $\chi(L) = h^0(L)$, Serre duality
  for vector bundles, the theorem of the square, the seesaw, $K(L)$ finite with $T_0K(L) = 0$, line bundles on $X[\varepsilon]$,
  Künneth for $\chi$, Riemann–Roch for $\operatorname{End} F$, Bogomolov, and the curves of
  $|L|$.
- [Curves](Catalogue-Curves): smooth projective curves over $\mathbb C$, including the
  canonical divisor, $L(D)$ finite-dimensional, Riemann's inequality, base points, generation
  of a base-point-free line bundle, and Petri $\Rightarrow \rho \ge 0$.
- [Families](Catalogue-Families): families, base change and Picard. This covers $H^0$ of a
  proper flat family as the kernel of a matrix, Grauert to first order over a reduced base,
  generic smoothness, base-point freeness open in families, the smooth locus and relative
  Picard atlas of a linear system, first-order deformations, and Leray.

## How the objects are encoded

The pages refer to these conventions. Read them once.

| Classical | Lean |
|---|---|
| a scheme over $\mathbb C$ | `X : Over (Spec (.of ℂ))`; the scheme is `X.left`, the structure map `X.hom` |
| an abelian surface | `X` with `[GrpObj X] [IsAbelianVariety ℂ X]` and `topologicalKrullDim X.left = 2` (the dimension is a separate hypothesis) |
| a line bundle | `L : X.left.Modules` with `[Stacks.Ample.IsInvertibleModule X.left L]` |
| $L$ ample | `Scheme.Modules.IsAmple X.left L` |
| $h^i(X, F)$ | `hi X F i = finrank ℂ (cohomologyOverField ℂ X.hom F i)` (sheaf cohomology as a $\mathbb C$-vector space) |
| $\chi(F)$ | `chi X F = ∑ᶠ i, (-1)^i hi X F i` (finite sum) |
| $\operatorname{rk} F$ | `rk X F`: the dimension of the stalk at the generic point (Stacks 0HAF) |
| $c_1(F)\cdot H$ | `degH X L F := χ(F ⊗ L) − χ(F) − rk F · χ(L)`. This is **a definition**, read off Riemann–Roch on an abelian surface. On a general surface it equals $c_1(F)\cdot H - \operatorname{rk}(F)\,\chi(\mathcal O_X)$, so it is $c_1(F)\cdot H$ exactly when $\operatorname{rk} F = 0$ or $\chi(\mathcal O_X)=0$ |
| $\mu_H$-(semi)stable | `IsMuStable X L F` / `IsMuSemistable X L F`: coherent, torsion free, positive rank, slope inequality for every proper subsheaf of smaller positive rank |
| Mukai's $\lambda(F) = \tfrac12 c_1(F)^2 - \operatorname{rk}(F)\chi(F)$ | `lam X L F := (c₁·H)²/(4χ(L)) − rk F · χ(F)`. This equals Mukai's $\lambda$ only when $\mathrm{NS}(X) = \mathbb Z\,c_1(H)$ |
| a curve $C_t \in \lvert L\rvert$ | the zero scheme `Z(t)` of a section `t : Γ(L, ⊤)`, with `curveOf X L t : Z(t) ⟶ Spec ℂ` |
| a smooth projective curve | `f : C ⟶ Spec ℂ` with `[IsProper f] [Smooth f] [IsCurve ℂ f] [IsLocallyNoetherian C]` |
| a divisor on a curve, $L(D)$, $h^0(D)$ | `D : ClosedPoint C →₀ ℤ`; `rrSpace f D ⊆ ℂ(C)`; `h0 f D = dim L(D)` |
| *generic* member of $|L|$ | `Generically X L n P`: for some basis $b$ of $H^0(L)$ and a nonzero polynomial $Q$, $P(\sum c_i b_i)$ holds whenever $Q(c)\neq 0$ |
| first-order objects | `DualNumber ℂ` is $\mathbb C[\varepsilon]$; `X[ε] = X ×_ℂ Spec ℂ[ε]` |

**The setting.** Several results are stated in setting form, as `OnEverySetting P` (file
`AbelianPetri/OpenPoints.lean`). This means $P(X, L, n)$ holds for every complex abelian
surface $X$ and every ample $L$ with $h^0(L) = n \ge 2$ and
$\operatorname{Pic} X = \mathbb Z[L] + \operatorname{Pic}^0 X$, that is, with
$\mathrm{NS}(X) = \mathbb Z\,c_1(L)$ in the form the proofs use. These are the hypotheses of the
thesis. For a result that holds without the Néron–Severi hypothesis, the entry says so and names
the general statement when one is published.

**Named statements.** Many results are stated as a `Prop`, such as `MonoEndIsIso X`, and then
proved by a theorem. Each entry gives both names: the `Prop` and the theorem that proves it.

**Finite dimensions.** $h^i$ is `Module.finrank`, which Lean sets to $0$ on an
infinite-dimensional space. Statements about $h^i$ and $\chi$ carry their classical meaning
when the cohomology is finite, as it is for coherent sheaves on proper schemes, which is where
they are used.

**Not catalogued.** Some classical facts are proved inside the repository's files but have no
registry entry, so they have no status to check and are not listed. Examples:
- Kodaira vanishing $H^i(X, L) = 0$, $i>0$, on the abelian surface
  (`finrank_cohomology_eq_zero_of_pos`, `Kodaira.lean`);
- Riemann–Roch with Serre duality on a curve (`h0_sub_h0_canonical`, `CanonicalExists.lean`);
- base-point freeness $\Leftrightarrow$ every point is in a non-vanishing locus
  (`isBasePointFree_iff_nonvanishing`, `BPFOpen.lean`).

The projection formula and flat base change come from the Stacks and Mathlib libraries the
repository depends on; they are not results of this repository.

**References.** Stacks tags, Mumford's *Abelian Varieties*, Hartshorne and EGA are cited only
when the Lean docstrings cite them.
