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

## Build

Same pins as MMP, Mordell and the canode store: Lean v4.35.0, Mathlib
`56a00585`, Stacks `c496df0d`. MMP and Mordell are path dependencies
(`../MMP`, `../Mordell` on PF1); `.lake/packages/*` are symlinks to the
packages MMP has already built, so nothing upstream is rebuilt. A file that
imports MMP and Mordell takes about 1 minute and 12 GB to load. `Statement.lean`
needed 85 Stacks modules that MMP had not built (`Curves.ZetaFunction` and its
étale-cohomology cone); they are now built in the shared package.

    lake build

## Plan

0. **Arithmetic** (`AbelianPetri/Numerics.lean`, done): Remark 1.5, the
   numerical parts of Cor. 2.2, Prop. 2.3, Cor. 2.4 and Prop. 2.6, the
   symmetry A ↦ K_C ⊗ A^∨. No sorry, standard axioms only.
1. **Statement** (`AbelianPetri/Statement.lean`, done): `AbelianPetri.MainTheorem : Prop`.
   - Curves are `f : C ⟶ Spec Ω` with `IsProper`, `Smooth`, `IsCurve` (the setting of
     `Stacks.Zeta`). A line bundle is a divisor `D` on closed points, `H⁰` is the
     Riemann–Roch space `L(D)` in the function field, and the Petri map is
     multiplication `L(D) ⊗ L(K − D) → ℂ(C)`.
   - A canonical divisor is defined numerically: `deg K = 2g − 2` and `h⁰(K) = g`.
     By Riemann–Roch this determines `K_C`. Proving that the dualizing sheaf has
     such a divisor is part of the proof, not of the statement.
   - The surface: `IsAbelianVariety ℂ X` of Krull dimension 2, `L` ample with
     `h⁰ = n ≥ 2`, and `Pic X = ℤ[L] + Pic⁰ X` (Mordell's `picZero`), which makes
     the type `(1, n)`.
   - The curves of `|L|` are the zero schemes of sections
     (`Stacks.RegularSectionSequence.zeroScheme`). *Generic* means: off the zero
     set of a nonzero polynomial in the coordinates of a basis of `H⁰(X, L)`.
   - Part 1 is for every `t` whose curve is smooth; part 2 is for the generic `t`,
     `d ≠ n = g − 1`. Both also claim that the curve is a smooth projective curve
     of genus `n + 1`.
   - It states the thesis's claim as written, including the cases its proof
     leaves open (below).
2. **Chapters 1–3 as proofs** over named statements. Each is a `Prop`
   with a thesis reference and enters as a hypothesis, not an axiom, so a
   theorem's hypothesis list is exactly what it still rests on.
   - `AbelianPetri/Sheaves.lean` (done): `hi`, `chi`, `rk` (Stacks 0HAF),
     `degH` = c₁·H (from χ by Riemann–Roch on an abelian surface), `slope`,
     `IsMuStable`, `IsMuSemistable`, Mukai's `lam` (for NS = ℤH), the
     evaluation map and `lmDual` = E^∨_{C,A} = ker(ℂ^h ⊗ 𝒪_X → i_*A),
     `pushedLineBundle` = i_*𝒪_C(D).
   - `AbelianPetri/Chapter2.lean` (done): **part 1 of `MainTheorem` is proved**
     (`part1_of`, standard axioms only) from:

     | named statement | thesis |
     |---|---|
     | `Adjunction` | Notazione 1.1: smooth C ∈ \|H\| is a curve of genus n + 1 |
     | `BasePointRemoval` | Avvertenza p. 8 |
     | `LazarsfeldMukaiStable` | Costruzione p. 8, invariants p. 9, Prop 2.1 |
     | `Bogomolov` | Proposizione p. 14 |
     | `chi X L = n` | vanishing of h¹, h² of an ample line bundle |

   - `AbelianPetri/Curves.lean` (done, fully proved): the reductions of the Petri
     condition on a curve. Removing base points keeps injectivity, Serre symmetry
     (Petri for K − D gives Petri for D), and h⁰ ≤ 1 is injective. Then
     `petri_of_base_case` reduces every d ≠ g − 1 to a base-point-free A with
     h⁰ ≥ 2 and deg < g − 1: for d < g − 1 remove the base points, and for
     d > g − 1 pass to K − A first. This settles the two points the thesis
     leaves implicit; they were missing steps, not holes.
   - `AbelianPetri/Chapter3.lean` (done): `part2_of`, and
     **`mainTheorem_of : … → MainTheorem`** (standard axioms only). Its
     hypotheses are everything the thesis's theorem still rests on:

     | named statement | thesis | kind |
     |---|---|---|
     | `BasePointRemoval` | Avvertenza p. 8 | curve, standard |
     | `RRSpaceFinite` | dim L(D) < ∞ | curve, standard |
     | `Adjunction` | Notazione 1.1 | surface, standard |
     | `chi X L = n` | h¹ = h² = 0 for ample L | surface, standard |
     | `Bogomolov` | p. 14 | big theorem |
     | `LazarsfeldMukaiStable` | Costruzione p. 8, p. 9, Prop 2.1 | **thesis** |
     | `InfinitesimalCriterion` | Prop 1.8 [Pareschi] + Sard, Cor 1.9, Lemma 1.10 | **thesis** (1.8 cited) |
     | `HomIsOne` | Lemma + Prop 3.1, 3.3, 3.14, 3.15, Cor 3.16, with 2.1 and ch. 4 | **thesis** |

     The two chapters meet in `homTwist` = hom(E_{C,A}, i_*(A^∨ ⊗ K_C)),
     computed as h⁰(C, 𝒪_C(K − D) ⊗ i^*E^∨). `HomIsOne` says it is 1 on every
     smooth C ∈ |H| for base-point-free A with deg A < g − 1.
     `InfinitesimalCriterion` says that if this holds on every smooth curve,
     Petri holds on the generic one. `IsLMData` pins down the Costruzione's
     data: the evaluation map is onto and H⁰(X, E^∨) = 0, so the sections
     are a basis.

   - `AbelianPetri/Stability.lean` + `Chapter3Steps.lean` (done): **the Lemma on
     p. 20 is proved**. `isMuSemistable_of_sub_stable` is the abstract slope
     argument; `kernel_isMuSemistable` applies it to `lmE` = E_{C,A} =
     (E^∨)^∨ (Stacks' `dualSheaf`) and φ : E → i_*L onto. Named inputs:
     `DegreeDivisible` (NS = ℤH as c₁·H ∈ 2χ(H)ℤ), `LMStableE` (Prop 2.1 for E),
     `ElementaryKernel` (rank, c₁ and torsion-freeness of ker φ).
   - **Proposizione 3.1 is proved** (`prop_3_1`): every nonzero
     φ : E_{C,A} → i_*(A^∨⊗K_C) is onto. Its image is i_*(A^∨⊗K_C(−P)), the
     kernel of the corestriction is semistable (p. 20), has c₁ = 0 and
     χ = deg P, and Bogomolov gives −rk·deg P ≥ 0. Named inputs added:
     `ImageOnCurve`, plus the χ clauses of `LMStableE` / `ElementaryKernel`.
     Bogomolov is now assumed in its standard semistable form
     (`BogomolovSemistable`); the stable form used in chapter 2 is derived.
   - `AbelianPetri/Homogeneous.lean` (done): translations `translate X a = 𝟙 + a`,
     `IsHomogeneous` (t_a^*F ≅ F for every ℂ-point). **Proposizione 3.3 is
     proved** (`prop_3_3`), and **`HomIsOne` is now derived** (`homIsOne_of`).
     `mainTheorem_of_fine` gives the theorem from the finest hypotheses:
     `MukaiKernelHomogeneous` (Mukai 4.14 + 4.6 for ker φ) and
     `HomFromHomogeneousKernels` (3.14, 3.15, 3.16, simplicity of E, hom count).
   - **The point to settle in 3.15.** The iteration E^(1), E^(2), … stops by
     λ(E^(k)) = λ(E) − kχ(E) (`lam_extension`, `card_le_of_extension_stable`).
     But it needs each non-split E^(k) to be μ_H-stable "by the arguments of
     2.3", and 2.3 extends by ⊕αᵢ with *distinct* αᵢ ∈ Pic⁰, whereas here every
     summand is 𝒪_X. `HomFromHomogeneousKernels` carries this.
   - `AbelianPetri/Chapter3End.lean` (done): `HomFromHomogeneousKernels` is
     derived (`homFromHomogeneousKernels_of`) from `CanonicalMap`, `Prop314`,
     `ExtensionStable`, `Prop315` (the rest of 3.15, given `ExtensionStable`),
     `StableIsSimple` and `HomCount`. `IsUnipotent` is defined as iterated
     extensions of 𝒪_X. `mainTheorem_of_finer` is the theorem from these.
   - **`ExtensionStable` is the 3.15 claim, isolated.** It appears to hold by a
     direct argument that does not go through 2.3. The sketch is in the
     docstring of `ExtensionStable`; it uses stability of E, NS = ℤH,
     c₁(E) = c₁(H), and Ext¹(𝒪_Z, 𝒪_X) = 0 for 0-dimensional Z. It is not yet
     formalized.
   - **Both curve statements are now proved.** `rrSpaceFinite` (`RRFinite.lean`):
     L(D) embeds in L(div s), which is the image of H⁰(C, L), finite by Serre.
     `basePointRemoval` (`BasePoints.lean`): D′ = D − B with B(x) the minimum
     of ord_x φ + D(x) over the nonzero φ ∈ L(D). `mainTheorem_of_finer`
     now rests only on the surface statements of `SurfaceBackgroundFiner`.
   - `AbelianPetri/Prop21.lean`: Proposizione 2.1 derived
     (`lazarsfeldMukaiStable_of`) from `LMConstruction` (p. 8–9 without
     stability), `DegreeDivisible`, χ(H) = n and `LMNoFlatSubsheaf` (a nonzero
     subsheaf of E^∨ has c₁·H < 0). The argument is the dual of the thesis's and
     avoids homogeneous sheaves (4.13, 4.15); the sketch of `LMNoFlatSubsheaf`
     is in the module docstring. `mainTheorem_of_finest` is the theorem with
     this split.
   - `AbelianPetri/NoFlat.lean`: `LMNoFlatSubsheaf` derived
     (`lmNoFlatSubsheaf_of`) from five standard statements. `TrivialSemistable`:
     𝒪^m is semistable. `FlatInTrivial`: a degree-0 subsheaf of 𝒪^m lies in some
     𝒪^k of the same rank. `H0Detects`: H⁰(F) = 0 means no nonzero 𝒪^k → F.
     `KernelToCurve`: the kernel of a nonzero 𝒪^k → i_*A has rank k and
     c₁·H = −H². `SameRankSubsheaf`: a same-rank subsheaf has smaller or
     equal c₁·H. `rk_eq_zero_of_isZero` is proved. `H0Detects` is proved for
     X proper over ℂ (`h0Detects`: Serre finiteness, H⁰ = Γ(X, F), and a map
     out of 𝒪^k is k sections), so `SurfaceBackground21` no longer lists it.
   - `AbelianPetri/SameRank.lean`: `SameRankSubsheaf` derived
     (`sameRankSubsheaf_of`) from one statement, `TorsionDegreeNonneg` (a
     coherent sheaf of rank 0 has c₁·H ≥ 0). The rest is proved from Stacks:
     χ is additive (Tag 08AA), L ⊗ − is exact and keeps coherence, cokernels
     of coherent sheaves are coherent (Tag 01BY), so c₁·H is additive
     (`degH_add_of_shortExact`). Rank additivity `rankAdditive` is proved
     (Tag 0HAI, and a coherent sheaf has finite rank,
     `rank_lt_aleph0_of_isCoherent`). `SurfaceBackground22` and
     `mainTheorem_of_22` carry this split: 20 named statements.
   - `AbelianPetri/KernelCurve.lean`: `KernelToCurve` derived
     (`kernelToCurve_of`) from `TrivialDegreeZero` (c₁(𝒪^k)·H = 0, i.e.
     χ(𝒪_X) = 0) and `CurveSubsheaf` (a nonzero coherent subsheaf of i_*A has
     rank 0 and c₁·H = C·H = 2χ(H)), through 0 → ker φ → 𝒪^k → coim φ → 0.
     Proved here: 𝒪^k is coherent of rank k, and i_*A is coherent (Stacks
     02O5). `SurfaceBackground23` and `mainTheorem_of_23`: 21 named
     statements, each narrower than the one it replaces.
   - `AbelianPetri/Trivial.lean`: `TrivialDegreeZero` derived
     (`trivialDegreeZero_of`) from `ChiStructureZero` (χ(𝒪_X) = 0). Proved:
     χ and c₁·H are invariant under isomorphism, c₁(𝒪_X)·H = −χ(𝒪_X)
     (L ⊗ 𝒪_X ≅ L, rk 𝒪_X = 1), 𝒪^{k+1} ≅ 𝒪 ⊞ 𝒪^k, then induction on k.
     `SurfaceBackground24` and `mainTheorem_of_24`: 21 named statements.
   - `AbelianPetri/CurveSheaf.lean`: `CurveSubsheaf` derived
     (`curveSubsheaf_of`) through 0 → Q → i_*A → i_*A/Q → 0 from
     `PushedRankZero`, `PushedDegree` (c₁(i_*A)·H = C·H = 2χ(H)) and
     `CurveQuotientDegree` (i_*A/Q has c₁·H = 0: finite support).
     `PushedRankZero` is proved on a surface (`pushedRankZero_of`: the generic
     point is off C because dim C = 1 < 2, and i_*A has no sections off C).
     `SurfaceBackground25` and `mainTheorem_of_25`: 22 named statements.
   - `Numerics.lean` is a module (`module`, `@[expose] public section`), so
     the build has no warnings from this project.
     `mainTheorem_of_21` is the theorem with this split. That means Prop 3.1 (every
     φ : E → i_*(A^∨⊗K) is onto), Prop 3.3 (ker φ is homogeneous), Prop
     3.14/3.15 (ker φ is trivial when χ > 0) and simplicity of E (from
     2.1), with Mukai's chapter 4 as named statements. Then prove the steps
     that are the thesis's own work.

3. **Discharge** those statements one by one.

Not in any library on PF1: μ_H-stability, Bogomolov, c₂/ch₂ of bundles,
the Fourier–Mukai transform of an abelian variety, semi-homogeneous bundles,
W^r_d, the Petri map.

## Points in the thesis the formalization must settle

- Prop 3.15 and Cor 3.16 assume χ(E) = (g − 1) − d > 0, so only d < g − 1 is
  covered. The case d > g − 1 needs the symmetry A ↦ K_C ⊗ A^∨ (`rho_serre`,
  `lmCh2_serre`), which the thesis does not state.
- The base-point reduction (Avvertenza, p. 8) can land in degree g − 1. Not
  covered: A with d ≠ g − 1 whose base-point-free part A′ has degree g − 1,
  with K_C − A′ also base-point-free.
- Prop 3.15 cites the stability induction of Prop 2.3 for extensions by
  V ⊗ 𝒪_X, but that induction uses distinct αᵢ (hom(N_{J′}, α_ī) = 0). With all
  αᵢ = 𝒪_X the stability of E′ needs its own argument.
- Slips: the proof of 3.11 cites "3.11"; Cor 2.2 lacks a minus sign
  (`sq_sub_one_eq`); in 3.11 "se si avesse c₁(ker ψ)" is missing "= 0".
