# AbelianPetri

A Lean formalization of M. Paris, *La proprietà di Petri per curve su superfici
abeliane*, PhD thesis, Sapienza Università di Roma, 2000 (advisor G. Pareschi).

**Theorem.** Let X be a complex abelian surface with NS(X) = ℤ·c₁(H), of type
(1, n) with n ≥ 2, so every smooth C ∈ |H| has genus g = n + 1. Then
1. on every smooth C ∈ |H| there is no g^r_d with ρ(g, r, d) < −r(r + 2)
   (Cor. 2.2);
2. on the generic C ∈ |H|, for d ≠ g − 1, the Petri map
   H⁰(A) ⊗ H⁰(K_C ⊗ A^∨) → H⁰(K_C) is injective for every A with
   h⁰(A) = r + 1 and deg A = d (Prop. 3.2).

## Status

`AbelianPetri.MainTheorem : Prop` (`Statement.lean`) states the theorem.
`AbelianPetri.mainTheorem_of_38` proves it from 14 named statements about the
surface, collected in `SurfaceBackground38`. A named statement is a `Prop` with a
thesis reference. It enters as a hypothesis, not an axiom, so the hypothesis list
is exactly what the theorem still rests on. `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`.

The named statements:

| statement | content | thesis | kind |
|---|---|---|---|
| `ChiStructureZero` | χ(𝒪_X) = 0 | | standard; open in the libraries: MMP gives h¹(𝒪) ≤ h⁰(Ω¹) = 2 and h²(𝒪) = 1 by duality, so χ(𝒪) = 2 − h¹(𝒪) ≥ 0; equality needs h¹(𝒪) = 2 (b₁ = 4, or H^i(P) = 0 for nontrivial P ∈ Pic⁰, or χ([m]^*F) = m⁴χ(F)) |
| `DegreeDivisible` | c₁(F)·H ∈ 2χ(H)ℤ, i.e. NS(X) = ℤH | hypothesis | standard |
| `FlatInTrivial` | a subsheaf of 𝒪^m with c₁·H = 0 lies in some 𝒪^k, k = its rank | | standard |
| `LMGeneration` | a base-point-free A on C: h⁰(A) > 0, a basis of H⁰ makes 𝒪_X^h → i_*A onto, iso on H⁰ | Costruzione p. 8 | standard |
| `ImageOnCurve` | the image of φ : E → i_*(A^∨ ⊗ K_C) | Prop 3.1 | construction |
| `CanonicalMap` | the canonical map E → i_*(A^∨ ⊗ K_C) | §3 | construction |
| `HomCount` | hom(E, i_*(A^∨ ⊗ K_C)) = dim End(E) = 1 | §3 | standard |
| `BogomolovSemistable` | λ ≥ 0 for μ_H-semistable sheaves | p. 14 | big theorem |
| `MukaiKernelHomogeneous` | ker φ is homogeneous | Mukai 4.6, 4.14 | big theorem |
| `LMStableE` | Prop 2.1 for E = (E^∨)^∨ | Prop 2.1 | **thesis** |
| `Prop314` | ker φ is unipotent | Prop 3.14 | **thesis** |
| `ExtensionStable` | non-split extensions of E by 𝒪_X are stable | Prop 3.15 | **thesis**, see below |
| `Prop315` | the rest of 3.15, given `ExtensionStable` | Prop 3.15 | **thesis** |
| `InfinitesimalCriterion` | hom = 1 on every curve ⇒ Petri on the generic one | Prop 1.8 [Pareschi], Cor 1.9, Lemma 1.10 | **thesis** (1.8 cited) |


**Correction (2026-12-03).** Until commit `c31cadf`, part 1 of `MainTheorem` and
`Adjunction` quantified over every section `t` with `C_t` smooth, including `t = 0`,
whose zero scheme is all of X: smooth, but of dimension 2, not a curve. Both were
therefore false on every abelian surface, and every `mainTheorem_of_*` before the
fix rested on an unsatisfiable hypothesis. The thesis means `C ∈ |L|`, i.e.
`t ≠ 0`; the statements now say so and `ZeroSection.lean` proves the failure of
the old form. The other named statements were checked for degenerate cases of
the same kind (zero sections, empty or zero sheaves, `h⁰ = 1`, `m = 0`); none
was found.
## Files

Definitions and statement:

- `Numerics.lean`: the arithmetic of chapters 1 and 2. Remark 1.5, the
  numerical parts of Cor 2.2, Prop 2.3, Cor 2.4 and Prop 2.6, the symmetry
  A ↦ K_C ⊗ A^∨.
- `Statement.lean`: `MainTheorem`. Curves are `f : C ⟶ Spec Ω` with
  `IsProper`, `Smooth`, `IsCurve` (the setting of `Stacks.Zeta`); a line bundle
  is a divisor D on closed points; H⁰ is the Riemann–Roch space L(D) in the
  function field; the Petri map is multiplication L(D) ⊗ L(K − D) → ℂ(C); a
  canonical divisor has deg K = 2g − 2 and h⁰(K) = g. The surface is
  `IsAbelianVariety ℂ X` of dimension 2 with L ample, h⁰(L) = n ≥ 2 and
  Pic X = ℤ[L] + Pic⁰ X. The curves of |L| are zero schemes of sections;
  *generic* means off the zero set of a nonzero polynomial in the coordinates of
  a basis of H⁰(X, L).
- `Sheaves.lean`: `hi`, `chi`, `rk` (Stacks 0HAF), `degH` = c₁·H, defined as
  χ(L ⊗ F) − χ(F) − rk(F)·χ(L) (Riemann–Roch on an abelian surface), `slope`,
  `IsMuStable`, `IsMuSemistable`, Mukai's `lam`, `lmDual` = E^∨_{C,A} =
  ker(ℂ^h ⊗ 𝒪_X → i_*A), `pushedLineBundle` = i_*𝒪_C(D).

The curve (fully proved):

- `Curves.lean`: the reductions of the Petri condition. Every d ≠ g − 1 comes
  down to a base-point-free A with h⁰ ≥ 2 and deg A < g − 1 (remove base
  points; for d > g − 1 pass to K − A first).
- `RRFinite.lean`: dim L(D) < ∞. `BasePoints.lean`: removing base points keeps
  L(D).

Chapter 2:

- `NoLineBundle.lean`: part 1 from Prop 2.1 and Bogomolov (`part1_of`).
- `LMStability.lean`: Prop 2.1 from `LMConstruction`, `DegreeDivisible`,
  χ(H) = n and `LMNoFlatSubsheaf` (a nonzero subsheaf of E^∨ has c₁·H < 0).
  The argument is the dual of the thesis's and avoids homogeneous sheaves.
- `NoFlat.lean`: `LMNoFlatSubsheaf` from `TrivialSemistable`, `FlatInTrivial`,
  `KernelToCurve` and `SameRankSubsheaf`. Proved here: `h0Detects` (h⁰(F) = 0
  means no nonzero 𝒪^k → F, on X proper).
- `SameRank.lean`: `SameRankSubsheaf` from `TorsionDegreeNonneg`. Proved: χ is
  additive (Stacks 08AA), L ⊗ − is exact and keeps coherence, cokernels of
  coherent sheaves are coherent (01BY), rank is additive (0HAI,
  `rankAdditive`), so c₁·H is additive (`degH_add_of_shortExact`).
- `KernelCurve.lean`: `KernelToCurve` from `TrivialDegreeZero` and
  `CurveSubsheaf`, through 0 → ker φ → 𝒪^k → coim φ → 0. Proved: 𝒪^k is
  coherent of rank k, i_*A is coherent (02O5).
- `Trivial.lean`: `TrivialDegreeZero` from `ChiStructureZero`. Proved: χ and
  c₁·H are invariant under isomorphism, c₁(𝒪_X)·H = −χ(𝒪_X), 𝒪^{k+1} ≅ 𝒪 ⊞ 𝒪^k.
- `CurveSheaf.lean`: `CurveSubsheaf` from `PushedDegree` and
  `CurveQuotientDegree`. Proved: `PushedRankZero` (the generic point is off C
  because dim C = 1 < 2, and i_*A has no sections off C).
- `TrivialSemistable.lean`: **`TrivialSemistable` proved** from
  `TorsionDegreeNonneg` and `ChiStructureZero`. Proved: a rank-0 subsheaf of
  𝒪_X is 0 (`unitTorsionFree`), a subsheaf of 𝒪_X has c₁·H ≤ 0.
- `CurveQuotient.lean`: `CurveQuotientDegree` from `CurveQuotientZeroDim`.
  Proved: a coherent sheaf of rank 0 with zero-dimensional support has
  c₁·H = 0 (`degH_eq_zero_of_supp`, χ(L ⊗ F) = χ(F) by Stacks 0AYT (5)).

Chapter 3:

- `GenericPetri.lean`: part 2 from `InfinitesimalCriterion` and `HomIsOne`
  (hom(E_{C,A}, i_*(A^∨ ⊗ K_C)) = 1, computed as h⁰(C, 𝒪_C(K − D) ⊗ i^*E^∨)).
- `Stability.lean`, `LMBundleMaps.lean`: the Lemma on p. 20 (a kernel of
  E → i_*L is semistable) and **Prop 3.1** (every nonzero φ is onto).
- `Homogeneous.lean`: translations, `IsHomogeneous`, **Prop 3.3**, and
  `HomIsOne` derived.
- `HomFromKernels.lean`: the rest of `HomIsOne` from `CanonicalMap`, `Prop314`,
  `ExtensionStable`, `Prop315`, `StableIsSimple` and `HomCount`.
- `TorsionDegree.lean`: **`TorsionDegreeNonneg` proved** (a coherent sheaf of
  rank 0 has c₁·H ≥ 0, for L ample). Its support is a proper closed subset of
  the surface; in dimension 0, c₁·H = 0; in dimension 1, c₁·H = Σ m_Z (L·Z)
  over the curves Z of the support (Stacks 0BEN), and (L·Z) > 0 for L ample
  (Stacks 0BEV).
- `PushedDegree.lean`: `PushedDegree` from `CurveDegree`. Proved: for A of
  rank 1 on a closed curve Z ⊂ X, c₁(i_*A)·H = deg(L|_Z)
  (`degH_pushforward_rankOne`: projection formula, χ(i_*A) = χ(Z, A), and
  Stacks 0AYX).
- `AbelianSurface.lean`: the abelian surface X as the smooth projective surface
  the library theorems ask for (Riemann–Roch, Serre duality, Kodaira
  vanishing). Proved: X is smooth (Cartier, Stacks 047N), smooth of relative
  dimension 2, projective given an ample L, and K_X = ⋀²Ω_X ≅ 𝒪_X
  (`canonical_iso_unit`: Ω_X is free, Stacks 047I, of rank 2).
- `SurfaceDuality.lean`: `CurveDegree` from `ChiStructureZero`. Proved:
  χ(L⁻¹) = χ(L) (`chi_invL`: Serre duality on the surface with K_X ≅ 𝒪_X), a
  section cutting out a curve is nonzero hence regular, and from
  0 → 𝒪_X → L → L|_C → 0 and 0 → L⁻¹ → 𝒪_X → 𝒪_C → 0 (Stacks 0C6K),
  χ(L|_C) − χ(𝒪_C) = 2χ(L) − 2χ(𝒪_X) (`curveDegree_of`).
- `Kodaira.lean`: χ(H) = n proved. Hⁱ(X, L) = 0 for i > 0 and L ample
  (`finrank_cohomology_eq_zero_of_pos`: Serre duality, K_X ≅ 𝒪_X, L⁻¹ ≅ L^∨,
  and MMP's Kodaira vanishing), so χ(L) = h⁰(L) (`chi_eq_h0`).
- `MonoEnd.lean`: `MonoEndIsIso` proved. A coherent Q with χ(Q ⊗ L^m) = 0 for
  every twist is zero (`isZero_of_chi_twist_eq_zero`: the d-th mixed difference
  of the Euler polynomial, d = dim Supp Q, is Σ m_Z (L^d·Z) > 0 by Stacks 0BEN
  and 0BEV); the cokernel of an injective endomorphism is such a Q.
- `CurveGenus.lean`: `Adjunction` proved from `ChiStructureZero`. A smooth
  C = Z(t), t ≠ 0, is connected (Stacks 0FD9, depth ≥ 2 on the smooth surface),
  hence integral, of dimension 1, and χ(𝒪_C) = χ(𝒪_X) − χ(L⁻¹) = −n = 1 − g.
- `LMKernel.lean`: `LMConstruction` proved from `LMGeneration`. E^∨ is torsion
  free inside 𝒪_X^h; additivity on 0 → E^∨ → 𝒪_X^h → i_*A → 0 gives rk = h,
  c₁·H = −2n, χ = n − deg A.
- `ElementaryModification.lean`: `ElementaryKernel` proved from `LMStableE`.
  Additivity on 0 → ker φ → E → i_*A' → 0 with rk(i_*A') = 0,
  c₁(i_*A')·H = 2χ(L) and χ(i_*A') = deg A' + 1 − g (Riemann–Roch on C,
  `chi_pushedLineBundle`); ker φ is torsion free as a subsheaf of E.
- `ZeroSection.lean`: why part 1 and `Adjunction` say `t ≠ 0`. The zero section
  cuts out all of X, smooth but not a curve; without `t ≠ 0` both statements are
  false on every abelian surface (`not_isSmoothCurveOfGenus_zero`).
- `CurveQuotientZero.lean`: `CurveQuotientZeroDim` proved. At the generic point of
  C the stalk of i_*A is a line over the function field and a nonzero Q ⊆ i_*A
  fills it (A is torsion free), so the cokernel's support is a proper closed
  subset of C, of dimension ≤ 0.
- `StableSimple.lean`: `StableIsSimple` from `MonoEndIsIso`. Proved: a nonzero
  endomorphism of a μ_H-stable sheaf is injective (`mono_of_isMuStable`, the
  slope argument), using that a rank-0 subsheaf of a torsion-free sheaf is 0
  (`isZero_of_mono_torsionFree`).

The main theorem is restated after each reduction (`mainTheorem_of`,
`_of_fine`, `_of_finer`, `_of_finest`, `_of_21` … `_of_28`, `_of_30`, `_of_31`, `_of_32`, `_of_33`, `_of_34`, `_of_35`, `_of_36`, `_of_37`, `_of_38`); the last one is
the current state.

## Points in the thesis the formalization settles or isolates

- **Settled** (`Curves.lean`). Prop 3.15 and Cor 3.16 assume
  χ(E) = (g − 1) − d > 0, so only d < g − 1 is covered. The case d > g − 1
  follows by the symmetry A ↦ K_C ⊗ A^∨ (`rho_serre`, `lmCh2_serre`), which the
  thesis does not state. The base-point reduction (Avvertenza, p. 8) could land
  in degree g − 1; passing to K − A first avoids it.
- **Isolated** (`ExtensionStable`). Prop 3.15 cites the stability induction of
  Prop 2.3 for extensions by V ⊗ 𝒪_X. That induction uses distinct αᵢ ∈ Pic⁰
  (hom(N_{J′}, α_ī) = 0); with all αᵢ = 𝒪_X the stability needs its own
  argument. A direct sketch is in the docstring of `ExtensionStable`; it uses
  stability of E, NS = ℤH, c₁(E) = c₁(H) and Ext¹(𝒪_Z, 𝒪_X) = 0 for
  0-dimensional Z.
- Slips: the proof of 3.11 cites "3.11"; Cor 2.2 lacks a minus sign
  (`sq_sub_one_eq`); in 3.11 "se si avesse c₁(ker ψ)" is missing "= 0".

Not in any library on PF1: μ_H-stability, Bogomolov, c₂/ch₂ of bundles, the
Fourier–Mukai transform of an abelian variety, semi-homogeneous bundles, W^r_d,
the Petri map.

## Build

Same pins as MMP, Mordell and the canode store: Lean v4.35.0, Mathlib
`56a00585`, Stacks `c496df0d`. MMP and Mordell are path dependencies
(`../MMP`, `../Mordell` on PF1); `.lake/packages/*` are symlinks to the
packages MMP has already built, so nothing upstream is rebuilt. Loading MMP and
Mordell takes about 1 minute and 12 GB.

    lake build

The build shows warnings replayed from Stacks and Mordell (long lines,
deprecations); none come from this project. `lake build --log-level=error`
hides them.
