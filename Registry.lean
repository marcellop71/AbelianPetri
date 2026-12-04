/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import CA
import AbelianPetri

/-!
# The project's CA registry

Every declaration marked here is published under its content address
([CA](https://github.com/proofinity-it/CA), id scheme 1): its statement id `stmt` is computed
from the elaborated statement, with every constant it mentions addressed the same way, so it does
not depend on the names or files of this repository. `lake build` writes `registry/`
(`declarations.json`, `statements.json`, `meta.json`).

The 14 named statements the theorem rested on at first, each closed over the setting of
`MainTheorem` (`OpenPoints.lean`), are **open points**. Each published theorem is
classified by CA from its hypotheses: `conditional` when one of them reaches an open point (the
open points are listed in its `status_deps`), `proved` otherwise. An open point becomes
*proved* once a published theorem states it: `openLMGeneration` does so for `OpenLMGeneration`.
`OpenChiStructureZero` is reduced to the open point `OpenH1StructureTwo`
(`openChiStructureZero_of_h1`), which replaces it among the hypotheses of the theorem.
-/

namespace AbelianPetri

/-! ### Open points: the named statements of `SurfaceBackground38` -/

attribute [open_point "χ(𝒪_X) = 0 for an abelian surface"]
  OpenChiStructureZero
attribute [open_point "h¹(𝒪_X) ≥ 2 for an abelian surface (Hodge symmetry, h¹(𝒪) ≥ h⁰(Ω¹))"]
  OpenH1StructureTwo
attribute [open_point "c₁(F)·H ∈ 2χ(H)ℤ: NS(X) = ℤH (thesis hypothesis)"]
  OpenDegreeDivisible
attribute [open_point "a subsheaf of 𝒪^m with c₁·H = 0 lies in 𝒪^k, k its rank"]
  OpenFlatInTrivial
attribute [open_point "global generation of a base-point-free A by a basis of H⁰ (p. 8)"]
  OpenLMGeneration
attribute [open_point "the image of a nonzero E → i_*(A^∨ ⊗ K_C) (Prop 3.1)"]
  OpenImageOnCurve
attribute [open_point "the canonical map E → i_*(A^∨ ⊗ K_C) (§3)"]
  OpenCanonicalMap
attribute [open_point "a nonzero i^*E_{C,A} → N on the curve with [N] + [A] = [L|_C] (§3)"]
  OpenCanonicalQuotientOnCurve
attribute [open_point "the canonical sequence 0 → 𝒪^h → E → i_*(A^∨ ⊗ K_C) → 0 (p. 8, §3)"]
  OpenCanonicalSequence
attribute [open_point "χ(End F) = 2rχ(F) − c₁(F)² for μ_H-stable vector bundles (Riemann–Roch)"]
  OpenChiEndFormula
attribute [open_point "the cokernel of 𝒪^h → E_{C,A} is i_*N, N invertible with [N] + [A] = [L|_C]"]
  OpenCokernelOnCurve
attribute [open_point "the sheaf N on C with i_*N ≅ coker(𝒪^h → E_{C,A}) is invertible with [N] + \
  [A] = [L|_C]"]
  OpenCokernelClass
attribute [open_point "the generic C ∈ |L| is smooth of genus n + 1 (Bertini)"]
  OpenSmoothGenerically
attribute [open_point "Cor 1.9, families: a dense Petri failure has a point where every embedded \
  first-order deformation extends with A and its sections"]
  OpenSardStep
attribute [open_point "Prop 1.8 [Pareschi]: δ(C, A) w ≠ 0 gives a first-order deformation along \
  which A does not extend"]
  OpenPareschi18
attribute [open_point "Prop 1.8 on normal sections: A extending along the deformation of u ∈ \
  H⁰(N_C) forces ν(u) ⊥ im δ(C, A), ν = Serre duality"]
  OpenPareschi18Normal
attribute [open_point "|L| is base-point-free for n ≥ 3, and its generic member is smooth for n = \
  2"]
  OpenBertiniInput
attribute [open_point "the invertible N on C with i_*N ≅ coker(𝒪^h → E_{C,A}) has [N] + [A] = \
  [L|_C]"]
  OpenCokernelClassInv
attribute [open_point "|L| has no base points for n ≥ 3, and simple closed base points for n = 2"]
  OpenBaseLocus
attribute [open_point "a Brill–Noether piece over |L| for each stratum (r, d)"] OpenExistsBNPieces
attribute [open_point "Künneth: χ(pr₁^*L ⊗ pr₂^*L^∨) = χ(L) χ(L^∨) on X × X"] OpenKLChiProduct
attribute [open_point "on C₁ = Z(s₁): (L · C₁) = χ(𝒪_{C₁ ∩ C₂}) (0BEU on the curve)"] OpenCurveCut
attribute [open_point "h⁰ constant on the ℂ-fibres of a proper flat family over a reduced base ⇒ \
  h⁰ ≥ 2m over ℂ[ε]-points (Grauert)"]
  Sard.GrauertDualNumbers
attribute [open_point "Brill–Noether strata over |L| carrying a family of line bundles (relative \
  W^r_d)"]
  OpenBNStratumFamily
attribute [open_point "a two-term complex of finite free modules computing h⁰ near a point of a \
  proper flat family over an affine reduced base (EGA III 7)"]
  Sard.H0TwoTermComplex
attribute [open_point "the reduced W^r_d / Petri stratum in the relative Picard scheme over |L|, \
  with a Poincaré family étale-locally"]
  OpenBNStratumPoincare
attribute [open_point "the stalks of R²pr₁_*M are killed by the maximal ideal (K(L) is reduced)"]
  OpenKLStalkReduced
attribute [open_point "0 → j_*j^*A_ε → A_ε → j_*j^*A_ε → 0 on a first-order deformation (flatness)"]
  Sard.EpsSequence
attribute [open_point "the universal curve over 𝔸ⁿ restricted along dualPt c u is V(t + εu)"]
  OpenUniversalCurveBaseChange
attribute [open_point "Brill–Noether strata over the universal curve with their tangent extensions"]
  OpenPiecesUniversal
attribute [open_point "a relation among maps into i_*N that holds on stalks holds as sheaves \
  (twisted by N⁻¹)"]
  CanSeq.TwistFam.StalkTwistRelation
attribute [open_point "Koszul: χ(𝒪_{C₁ ∩ C₂}) = L·L for two members meeting in points"]
  OpenKoszulIdentity
attribute [open_point "on a 0-dimensional subscheme the lengths are ≥ 1 and sum to at most χ"]
  OpenZeroDimLength
attribute [open_point "the stalk of C₁ ∩ C₂ is A_P/(f₁, f₂): length one gives (f₁, f₂) = P locally"]
  OpenLocalLengthOne
attribute [open_point "V(a + εw) a deformation of C_t ⇒ V(a) = C_t"] Sard.ZeroSchemeClosedFibre
attribute [open_point "two sections of an invertible module with the same zero scheme differ by a \
  unit"]
  Sard.SameZeroSchemeUnit
attribute [open_point "h⁰(A_ε) ≤ 2 h⁰(A) for a line bundle A_ε on C[ε] extending A"]
  Sard.H0EpsUpperBound
attribute [open_point "Brill–Noether pieces over |L| with extensions with h⁰(A_ε) ≥ 2 h⁰(D) along \
  lifted directions"]
  OpenPiecesWithTangentBounds
attribute [open_point "Prop 1.8 split: vanishing on V(t + εs) and translations, translations \
  independent mod H⁰(L)|_C"]
  OpenPareschi18Split
attribute [open_point "Prop 1.8, vanishing clauses for the normal sections of translations"]
  OpenPareschi18Vanishing
attribute [open_point "Leray along pr₁: χ(μ^*L ⊗ pr₂^*L^∨) ≤ |K(L)|"] OpenKLChiKernelLe
attribute [open_point "Leray along pr₁: χ(μ^*L ⊗ pr₂^*L^∨) = |K(L)|"] OpenKLChiKernel
attribute [open_point "Prop 1.8 on the linear deformations V(t + εs) and the translations of C"]
  OpenPareschi18Explicit
attribute [open_point "K(L) = {a : t_a^*L ≅ L} has at least χ(L)² points"] OpenKLOrderChiLower
attribute [open_point "K(L) = {a : t_a^*L ≅ L} has exactly χ(L)² points (Mumford)"] OpenKLOrderChi
attribute [open_point "maps φ_k : N → i^*L, not all zero, whose twist 𝒪^h → i_*(i^*L ⊗ N⁻¹) kills \
  E^∨"]
  OpenTwistFamily
attribute [open_point "every linear first-order deformation of C_t ⊂ X is V(t + εu)"]
  OpenLinearIsDirection
attribute [open_point "Brill–Noether pieces over |L| per stratum, A extending along each lifted \
  direction"]
  OpenExistsPiecesWithTangents
attribute [open_point "the base points of |L| are closed points (no fixed component)"]
  OpenBasePointsClosed
attribute [open_point "intersection multiplicities on Bs|L| sum to at most L² = 2n, multiplicity \
  1 only at simple points"]
  OpenBaseLengthBound
attribute [open_point "K(L), of order n², acts freely on Bs|L| by translations"] OpenKLTranslations
attribute [open_point "a nonzero map N ⊗ A → i^*L for the invertible N with i_*N ≅ coker(𝒪^h → \
  E_{C,A})"]
  OpenCokernelPairing
attribute [open_point "on a smooth projective curve, h⁰(D) ≥ 1 implies h⁰(D) ≤ deg D + 1"]
  Sard.DegreeBound
attribute [open_point "h⁰ of the line bundle of D on C_t is h⁰(D)"] OpenLineBundleH0
attribute [open_point "on C × Spec ℂ[ε], h⁰ of a pulled-back line bundle is 2 h⁰"] Sard.TrivialH0
attribute [open_point "a finite-type Brill–Noether family over |L| covering the Petri failure \
  locus, realising the Sard conclusion at points where all directions lift"]
  OpenExistsBNFamily
attribute [open_point "generic smoothness in characteristic 0, pointwise: a finite-type scheme \
  over 𝔸^m with dense ℂ-points has a ℂ-point of a piece smooth over 𝔸^m"]
  Sard.ExistsSmoothPiece
attribute [open_point "on C × Spec ℂ[ε] every line bundle extends with all its sections"]
  OpenTrivialExtends
attribute [open_point "Prop 1.8 on normal sections, with deform linear or trivial on a spanning \
  set"]
  OpenPareschi18NormalSpan
attribute [open_point "hom(E, i_*(A^∨ ⊗ K_C)) = 1 from End(E) = ℂ (§3)"]
  OpenHomCount
attribute [open_point "Bogomolov: λ ≥ 0 for μ_H-semistable sheaves"]
  OpenBogomolovSemistable
attribute [open_point "Mukai: the kernel of φ is homogeneous (Mukai 4.6, 4.14)"]
  OpenMukaiKernelHomogeneous
attribute [open_point "Prop 2.1 for E = (E^∨)^∨: μ_H-stability and invariants"]
  OpenLMStableE
attribute [open_point "Prop 2.1: E_{C,A} is μ_H-stable"]
  OpenLMStability
attribute [open_point "Prop 3.14: the kernel of φ is unipotent"]
  OpenProp314
attribute [open_point "Prop 3.15: non-split extensions of E by 𝒪_X are stable"]
  OpenExtensionStable
attribute [open_point "Prop 3.15, the rest given ExtensionStable"]
  OpenProp315
attribute [open_point "Prop 1.8 [Pareschi], Cor 1.9, Lemma 1.10: hom = 1 on every curve ⇒ Petri"]
  OpenInfinitesimalCriterion

/-! ### The theorem and its current reduction -/

attribute [publish "Petri property for curves on abelian surfaces (Paris, thesis 2000)"]
  MainTheorem
attribute [publish "the thesis theorem from the 14 named statements"] mainTheorem_of_38
attribute [publish "the thesis theorem from the 13 named statements left"] mainTheorem_of_39
attribute [publish "the thesis theorem, conditional on the 3 open points left"]
  mainTheorem_of_openPoints
attribute [publish "Petri property with the ρ < 0 clause of part 2 (thesis p. 1, both clauses)"]
  MainTheoremFull
attribute [publish "the full statement follows from MainTheorem (Riemann–Roch, a canonical \
  divisor exists)"]
  mainTheoremFull_of_mainTheorem
attribute [publish "the full statement, conditional on the 3 open points left"]
  mainTheoremFull_of_openPoints
attribute [publish "a canonical divisor exists on a smooth projective curve over ℂ"]
  exists_isCanonicalDivisor
attribute [publish "two first-order deformations of C in X with the same normal section are equal"]
  InfBN.ENU.embeddedNormalUnique
attribute [publish "translation normal sections scale linearly"] InfBN.nTransSMul
attribute [publish "the two-parameter decomposition over ℂ[ε₁, ε₂] (flatness)"]
  InfBN.TPD.twoParamDecomp
attribute [publish "translation normal sections are additive"] InfBN.TPD.nTransAdd
attribute [publish "T₀K(L) = 0: the tangent space of the kernel of φ_L at the origin vanishes"]
  openTangentKernelZeroPic
attribute [publish "Pareschi18Split from its vanishing clauses"] openPareschi18Split_of_vanishing
attribute [publish "base-point freeness is open on each Brill–Noether stratum"] openBPFOpenOnStratum
attribute [publish "in a proper flat family, every fibre point carrying a non-vanishing section \
  is open on h⁰ = r + 1"]
  Sard.CutG.fibreNV_locally_open
attribute [publish "BNStratumPoincare from Petri failure being a minor condition"]
  openBNStratumPoincare_of_petri
attribute [publish "the thesis theorem conditional on BNStratumPoincare (superseded)"]
  mainTheorem_of_openPoints_strata
attribute [publish "the thesis theorem conditional on KLStalkReduced (superseded)"]
  mainTheorem_of_openPoints_stalk
attribute [publish "a line bundle on X[ε] with R² of length 2 is trivial (abelian surface)"]
  KL.dualTopTrivial
attribute [publish "KLStalkReduced from the first-order points of K(L)"]
  openKLStalkReduced_of_dualPoint
attribute [open_point "first-order points of K(L) along which R² has length 2"]
  OpenDualPointOfNonReduced
attribute [publish "the thesis theorem conditional on Pareschi18Vanishing (superseded)"]
  mainTheorem_of_openPoints_dualPetriVan
attribute [publish "Prop 1.8 [Pareschi], vanishing clauses"] openPareschi18Vanishing
attribute [publish "Prop 1.8 [Pareschi]"] openPareschi18Split
attribute [publish "a non-reduced stalk of R² on K(L) gives a first-order point"]
  openDualPointOfNonReduced
attribute [publish "K(L) is reduced (Lemma 1.10)"] openKLStalkReduced
attribute [publish "the thesis theorem conditional on Petri failure being closed on the strata"]
  mainTheorem_of_petriClosed
attribute [publish "the thesis theorem, full statement, conditional on Petri failure on the strata"]
  mainTheoremFull_of_petriClosed
attribute [publish "Petri failure is a minor condition on each Brill–Noether stratum"]
  openPetriClosedOnStratum
attribute [publish "multiplication of sections in kernel coordinates, compatible with base change"]
  Sard.KernelMul.kernelMulModelHolds'
attribute [publish "the theorem of the thesis"] mainTheorem
attribute [publish "the Brill–Noether strata over |L| with a Poincaré family"] openBNStratumPoincare
attribute [publish "Kodaira vanishing for an ample line bundle on an abelian surface"]
  finrank_cohomology_eq_zero_of_pos
attribute [publish "Riemann–Roch with Serre duality on a smooth projective curve"]
  h0_sub_h0_canonical
attribute [publish "base point free iff generated by global sections"]
  Sard.isBasePointFree_iff_generated
attribute [publish "base point free iff every point is a non-vanishing point of a section"]
  Sard.isBasePointFree_iff_nonvanishing
attribute [publish "the theorem of the thesis, full statement"] mainTheoremFull
attribute [publish "first-order translations of C twist the restriction by ε times the normal \
  section"]
  TwistProof.translationTwist
attribute [publish "the thesis theorem conditional on Pareschi18Split (superseded)"]
  mainTheorem_of_openPoints_split
attribute [publish "Pareschi18Split from its vanishing clauses, the two-parameter decomposition \
  and T₀K(L) = 0"]
  openPareschi18Split_of_decomp
attribute [publish "the relative Picard atlas over the smooth members of |L|, with a Poincaré \
  family"]
  openPicardAtlas
attribute [publish "the smooth members of |L| form an open set over which the universal curve is \
  smooth"]
  openSmoothLocus
attribute [publish "h⁰ of the family on a fibre is h⁰(D)"] Sard.fibreH0EqH0
attribute [publish "isomorphic line bundles: same degree, base-point freeness, Petri behaviour"]
  openLineBundleDivisorInvariant
attribute [publish "BNStratumPoincare from base-point freeness open and Petri failure closed on \
  the strata"]
  openBNStratumPoincare_of_split
attribute [open_point "base-point freeness is open on each Brill–Noether stratum"]
  OpenBPFOpenOnStratum
attribute [open_point "Petri failure is a minor condition on each Brill–Noether stratum"]
  OpenPetriClosedOnStratum
attribute [publish "the Petri condition forces ρ ≥ 0"] rho_nonneg_of_petri
attribute [publish "LMGeneration, proved"] lmGeneration
attribute [publish "OpenLMGeneration, proved"] openLMGeneration
attribute [publish "χ(𝒪_X) = 2 - h¹(𝒪_X) on an abelian surface"] chi_unit_eq
attribute [publish "h¹(𝒪_X) ≤ 2 on an abelian surface (Hodge symmetry, MMP)"] hi_unit_one_le_two
attribute [publish "Serre duality for vector bundles on the abelian surface"] finrank_dual_eq
attribute [publish "χ(F^∨) = χ(F) for a vector bundle F on the abelian surface"] chi_dual_eq
attribute [publish "E_{C,A} is a vector bundle"] isFiniteLocallyFree_lmE
attribute [publish "E^∨_{C,A} is a vector bundle"] isFiniteLocallyFree_lmDual
attribute [publish "ker(R^h ↠ R/(f)) ≅ R^h over a local ring"]
  LMDualAlgebra.nonempty_ker_linearEquiv_of_surjective
attribute [publish "rank, c₁·H and χ of E^∨_{C,A}"] lmDual_invariants
attribute [publish "χ(E_{C,A}) = n - deg A"] chi_lmE
attribute [publish "χ(𝒪_X) = 0 ↔ h¹(𝒪_X) ≥ 2"] chiStructureZero_iff
attribute [publish "Hodge symmetry in degree one, lower half: h⁰(Ω¹) ≤ h¹(𝒪) on a smooth \
  projective surface"]
  finrank_differentials_le_finrank_unit_one_of_surface
attribute [publish "h¹(𝒪_X) ≥ 2 on an abelian surface"] h1StructureTwo
attribute [publish "χ(𝒪_X) = 0 on an abelian surface"] chiStructureZero
attribute [publish "OpenH1StructureTwo, proved"] openH1StructureTwo
attribute [publish "OpenChiStructureZero, proved"] openChiStructureZero
attribute [publish "rk F^∨ = rk F for a vector bundle"] rk_dual
attribute [publish "c₁(F^∨)·H = -c₁(F)·H for a vector bundle on the abelian surface"] degH_dual
attribute [publish "rank, c₁·H, χ of E_{C,A} from those of E^∨_{C,A}"] lmE_invariants
attribute [publish "ImageOnCurve (Prop 3.1), proved"] imageOnCurve
attribute [publish "OpenImageOnCurve, proved"] openImageOnCurve
attribute [publish "LMStableE from LMStability: the invariants of E_{C,A} are proved"] lmStableE_of
attribute [publish "OpenLMStableE from OpenLMStability"] openLMStableE_of
attribute [publish "the thesis theorem from 11 named statements"] mainTheorem_of_41
attribute [publish "H⁰(C, B ⊗ (i^*E)^∨) ≃ Hom(E, i_*B) for E a vector bundle"] h0TwistLinearEquiv
attribute [publish "dim Hom(E, P) = 1 when every nonzero map factors through can and End(E) is a \
  division algebra"]
  finrank_hom_eq_one
attribute [publish "HomCount, proved"] homCount
attribute [publish "OpenHomCount, proved"] openHomCount
attribute [publish "the thesis theorem from 10 named statements"] mainTheorem_of_42
attribute [publish "the dual of a μ_H-stable vector bundle on the abelian surface is μ_H-stable"]
  isMuStable_dualSheaf
attribute [publish "rk F^∨ = rk F for F coherent"] rk_dualSheaf_of_isCoherent
attribute [publish "LMStability from DegreeDivisible and FlatInTrivial"] lmStability_of
attribute [publish "OpenLMStability from OpenDegreeDivisible and OpenFlatInTrivial"]
  openLMStability_of
attribute [publish "the thesis theorem from 9 named statements"] mainTheorem_of_43
attribute [publish "a degree-0 subsheaf of a trivial sheaf lies in a trivial subsheaf of its rank"]
  flatInTrivial
attribute [publish "an ideal of degree 0: every map to the structure sheaf extends"] hartogsUnit
attribute [publish "OpenFlatInTrivial is proved"] openFlatInTrivial
attribute [publish "the thesis theorem from 8 named statements"] mainTheorem_of_44
attribute [publish "2χ(L) divides c₁(G)·H for every coherent G when Pic = ℤL + Pic⁰"]
  degreeDivisible
attribute [publish "OpenDegreeDivisible is proved"] openDegreeDivisible
attribute [publish "OpenLMStability is proved"] openLMStability
attribute [publish "the thesis theorem from 7 named statements"] mainTheorem_of_45
attribute [publish "an extension by trivial sheaves splits as a trivial part plus a minimal \
  extension"]
  ExtSplit.extSplitOff
attribute [publish "a minimal extension of a stable E with c₁·H = H² by trivial sheaves is stable"]
  ExtMin.minimalExtensionStable
attribute [publish "the claim of Prop 3.15 taken from 2.3, for summands all trivial"]
  extensionStable
attribute [publish "OpenExtensionStable is proved"] openExtensionStable
attribute [publish "the thesis theorem from 6 named statements"] mainTheorem_of_46
attribute [publish "a numerically canonical divisor on C ∈ |L| has the class of L|_C"]
  divisorClass_canonical_eq_restriction
attribute [publish "CanonicalMap from a nonzero map on the curve and Bogomolov"]
  canonicalMap_of_quotient
attribute [publish "OpenCanonicalMap from OpenCanonicalQuotientOnCurve and OpenBogomolovSemistable"]
  openCanonicalMap_of
attribute [publish "the thesis theorem from 6 named statements, the construction on the curve"]
  mainTheorem_of_47
attribute [publish "Prop 3.15 from Bogomolov and the canonical sequence"]
  P315.prop315_of_canonicalSequence
attribute [publish "hom(E, i_*(A^∨ ⊗ K_C)) = 1 from Bogomolov and the canonical sequence, without \
  Mukai"]
  P315.homIsOne_of_canonicalSequence
attribute [publish "OpenProp315 from OpenBogomolovSemistable and OpenCanonicalSequence"]
  openProp315_of
attribute [publish "the thesis theorem from 3 named statements"] mainTheorem_of_48
attribute [publish "h⁰(End F) = h²(End F) = 1, h¹(End F) ≥ 2 for F stable locally free"]
  EndCoh.endCohomology
attribute [publish "BogomolovSemistable from Bogomolov for stable sheaves (Jordan–Hölder)"]
  Bogo.bogomolovSemistable_of_bogomolov
attribute [publish "F^∨∨ of a stable F is locally free, stable, with λ no larger"]
  Bogo.stableReflexiveReduction
attribute [publish "BogomolovSemistable from Riemann–Roch for End F"]
  bogomolovSemistable_of_chiEndFormula
attribute [publish "OpenBogomolovSemistable from OpenChiEndFormula"] openBogomolovSemistable_of
attribute [publish "the thesis theorem from 3 named statements, Bogomolov reduced to χ(End F)"]
  mainTheorem_of_49
attribute [publish "the dual of E^∨ ⊂ 𝒪^h is a monomorphism 𝒪^h → E_{C,A}"] CanSeq.mono_lmIota
attribute [publish "the canonical sequence from its cokernel on the curve"]
  CanSeq.canonicalSequence_of_cokernelOnCurve
attribute [publish "χ of the cokernel of 𝒪^h → E_{C,A} is n − deg A"] CanSeq.chi_cokernel_lmIota
attribute [publish "the thesis theorem from 3 named statements, the canonical sequence on the \
  curve"]
  mainTheorem_of_50
attribute [publish "Lemma 1.10: dim ker δ(C, A) + h⁰(𝒪_C) = hom(E, i_*(A^∨ ⊗ K_C))"]
  Costruzione.finrank_ker_delta_add
attribute [publish "InfinitesimalCriterion from Corollario 1.9 stated with δ"]
  infinitesimalCriterion_of_corollary19
attribute [publish "Corollario 1.9 from generic smoothness, the Sard step and Prop 1.8"]
  InfBN.corollary19_of
attribute [publish "the thesis theorem from 5 named statements, chapter 1 split"] mainTheorem_of_51
attribute [publish "the thesis theorem conditional on chapter 1 whole (superseded)"]
  mainTheorem_of_openPoints_three
attribute [publish "c₁(F) = c₁(det F) tested on every coherent sheaf of a surface"]
  ChiEndCore.detCore
attribute [publish "χ(End F) = 2rχ(F) − (c₁·H)²/H² on the abelian surface with NS = ℤH"]
  chiEndFormula
attribute [publish "OpenChiEndFormula is proved"] openChiEndFormula
attribute [publish "OpenBogomolovSemistable is proved"] openBogomolovSemistable
attribute [publish "the thesis theorem from 4 named statements"] mainTheorem_of_52
attribute [publish "the thesis theorem conditional on 5 open points (superseded)"]
  mainTheorem_of_openPoints_five
attribute [publish "a sheaf killed stalkwise by the ideal of a closed subscheme is a direct image"]
  CanSeq.essImage_of_germ
attribute [publish "the cokernel of 𝒪^h → E_{C,A} is a direct image from C"]
  CanSeq.cokernel_lmIota_mem_essImage
attribute [publish "CokernelOnCurve from CokernelClass"] CanSeq.cokernelOnCurve_of_class
attribute [publish "the thesis theorem from 4 named statements, the cokernel on the curve"]
  mainTheorem_of_53
attribute [publish "the thesis theorem conditional on CokernelOnCurve (superseded)"]
  mainTheorem_of_openPoints_cokernel
attribute [publish "ν : H⁰(N_C) ≃ H¹(𝒪_C)^∨ through N_C ≅ ω_C and Serre duality separates points"]
  InfBN.nu_separates
attribute [publish "Pareschi18 from Pareschi18Normal"] InfBN.pareschi18_of_normal
attribute [publish "the thesis theorem from 4 named statements, Prop 1.8 on normal sections"]
  mainTheorem_of_54
attribute [publish "the thesis theorem conditional on Pareschi18 (superseded)"]
  mainTheorem_of_openPoints_deformations
attribute [publish "the normal bundle i^*L of a smooth C ∈ |L| on an abelian surface is ω_C"]
  InfBN.normalIsCanonical
attribute [publish "Bertini in characteristic 0 for a base-point-free linear system (no immersion \
  hypothesis)"]
  CharZeroBertini.forGeneral_smooth_of_charZero
attribute [publish "for |L| base-point-free the generic C_t is smooth of genus n + 1"]
  GenericAlg.genericSmoothCurve_of_generates
attribute [publish "the thesis theorem from 4 named statements, Bertini proved"] mainTheorem_of_55
attribute [publish "the thesis theorem conditional on SmoothGenerically (superseded)"]
  mainTheorem_of_openPoints_smooth
attribute [publish "at a smooth ℂ-point every first-order deformation of the base lifts"]
  Sard.liftAtSmoothPoint
attribute [publish "Cor 1.9 from the decomposed Sard step and Prop 1.8 with spanning normal \
  sections"]
  Sard.corollary19_of_decomposed
attribute [publish "the thesis theorem from 6 named statements, the Sard step over |L| alone"]
  mainTheorem_of_56
attribute [publish "the thesis theorem conditional on SardStep and Pareschi18Normal (superseded)"]
  mainTheorem_of_openPoints_sard
attribute [publish "Ext¹(R/(f), R) ≅ R/(f) over a local ring, f a nonzerodivisor, in kernel form"]
  CanSeq.exists_cokernel_transpose
attribute [publish "the sheaf N on C with i_*N ≅ coker(𝒪^h → E_{C,A}) is invertible"]
  CanSeq.isInvertible_of_pushforward_iso_cokernel
attribute [publish "the thesis theorem from 6 named statements, N known invertible"]
  mainTheorem_of_57
attribute [publish "the thesis theorem conditional on CokernelClass (superseded)"]
  mainTheorem_of_openPoints_class
attribute [publish "Bertini in characteristic 0 for a linear system with simple closed base points"]
  SimpleBertini.forGeneral_smooth_of_simpleBasePoints
attribute [publish "BertiniInput from the base locus of |L|"] bertiniInput_of
attribute [publish "the thesis theorem from 6 named statements, Bertini with simple base points"]
  mainTheorem_of_58
attribute [publish "the thesis theorem conditional on BertiniInput (superseded)"]
  mainTheorem_of_openPoints_bertini
attribute [publish "generic smoothness in characteristic 0, pointwise"] existsSmoothPiece_proved
attribute [publish "TrivialExtends from h⁰ of line bundles and flat base change for H⁰"]
  Sard.trivialExtends_of
attribute [publish "the thesis theorem from 7 named statements, the Sard step by strata"]
  mainTheorem_of_59
attribute [publish "the thesis theorem conditional on the Brill–Noether family (superseded)"]
  mainTheorem_of_openPoints_family
attribute [publish "the class of N from a nonzero pairing N ⊗ A → i^*L (equal degrees)"]
  CanSeq.cokernelClassInv_of_pairing
attribute [publish "the thesis theorem from 7 named statements, the class of N from a pairing"]
  mainTheorem_of_60
attribute [publish "the thesis theorem conditional on CokernelClassInv (superseded)"]
  mainTheorem_of_openPoints_classInv
attribute [publish "BaseLocus by counting: at most 2n base points, at least n² if any"] baseLocus_of
attribute [publish "the thesis theorem from 9 named statements, the base locus by counting"]
  mainTheorem_of_61
attribute [publish "the thesis theorem conditional on BaseLocus (superseded)"]
  mainTheorem_of_openPoints_baseLocus
attribute [publish "h⁰(D) ≥ 1 ⇒ h⁰(D) ≤ deg D + 1 on a smooth projective curve"] degreeBound_proved
attribute [publish "h⁰ of the line bundle of D is h⁰(D) on the curves of |L|"] openLineBundleH0
attribute [publish "ExistsBNPieces from linear directions and pieces with tangents"]
  Sard.existsBNPieces_of
attribute [publish "the thesis theorem from 8 named statements"] mainTheorem_of_62
attribute [publish "the thesis theorem conditional on 9 open points (superseded)"]
  mainTheorem_of_openPoints_pieces
attribute [publish "the class of N from a nonzero map 𝒪^h → i_*(i^*L ⊗ N⁻¹) killing E^∨"]
  CanSeq.cokernelClassInv_of_twistMap
attribute [publish "the thesis theorem from 8 named statements, the class of N by twisting"]
  mainTheorem_of_63
attribute [publish "the thesis theorem conditional on CokernelPairing (superseded)"]
  mainTheorem_of_openPoints_pairing
attribute [publish "translations preserving L preserve the base locus of |L|"]
  KL.mapsTo_commonZeroSet
attribute [publish "KLTranslations from closed base points and |K(L)| ≥ χ(L)²"]
  openKLTranslations_of
attribute [publish "the thesis theorem conditional on KLTranslations (superseded)"]
  mainTheorem_of_openPoints_kl
attribute [publish "V(t + εs) is flat over ℂ[ε] with closed fibre C_t"] InfBN.linearZero_flat
attribute [publish "Prop 1.8 for linear or trivial deformations from the explicit families"]
  InfBN.pareschi18For_of_explicit
attribute [publish "the thesis theorem from 8 named statements, Prop 1.8 on explicit families"]
  mainTheorem_of_64
attribute [publish "the thesis theorem conditional on Pareschi18NormalSpan (superseded)"]
  mainTheorem_of_openPoints_normalSpan
attribute [publish "the base points of |L| are closed points (no fixed component)"]
  openBasePointsClosed
attribute [publish "the thesis theorem conditional on 8 open points (superseded)"]
  mainTheorem_of_openPoints_closed
attribute [publish "φ_L(a) = [t_a^*L] - [L] is additive (theorem of the square)"] KL.phi_mul
attribute [publish "the shear of X × X preserves χ: χ(μ^*L ⊗ pr₂^*L^∨) = χ(pr₁^*L ⊗ pr₂^*L^∨)"]
  KL.shearChi
attribute [publish "|K(L)| ≥ χ(L)² from Künneth and the Leray inequality"]
  openKLOrderChiLower_of_kunneth_le
attribute [publish "the thesis theorem conditional on |K(L)| ≥ χ(L)² (superseded)"]
  mainTheorem_of_openPoints_orderChi
attribute [publish "flat base change: Γ(C[ε], F[ε]) = Γ(C, F) ⊗ ℂ[ε]"] Sard.sectionsDualBaseChange
attribute [publish "along C × Spec ℂ[ε] every line bundle extends with its sections"]
  trivialH0_proved
attribute [publish "H⁰(L) restricts to H⁰(N_C) with codimension ≤ 2"] InfBN.restrictionCodim
attribute [publish "two members of |L| with no common curve component"]
  LengthBoundProof.twoMembers_of
attribute [publish "BaseLengthBound from Koszul, lengths and local length one"]
  openBaseLengthBound_of
attribute [publish "the thesis theorem conditional on 8 open points (superseded)"]
  mainTheorem_of_openPoints_length
attribute [publish "lengths on a 0-dimensional subscheme are ≥ 1 and sum to at most χ"]
  openZeroDimLength
attribute [publish "at length one the two local equations generate the maximal ideal"]
  openLocalLengthOne
attribute [publish "L·L = (L · C₁) for C₁ = Z(s₁)"] Koszul.selfIntersection_eq_curve
attribute [publish "the thesis theorem conditional on 11 open points (superseded)"]
  mainTheorem_of_openPoints_koszul
attribute [publish "TwistFamily from the stalk relation (φ_k built, some φ_k ≠ 0)"]
  CanSeq.TwistFam.twistFamily_of_stalkTwistRelation
attribute [publish "the thesis theorem conditional on TwistFamily (superseded)"]
  mainTheorem_of_openPoints_twist
attribute [publish "two sections with the same zero scheme differ by a unit (integral scheme)"]
  Sard.sameZeroSchemeUnit
attribute [publish "V(a + εw) a deformation of C_t ⇒ V(a) = C_t"] Sard.zeroSchemeClosedFibre
attribute [publish "the thesis theorem conditional on the zero-scheme facts (superseded)"]
  mainTheorem_of_openPoints_zeroScheme
attribute [publish "(L · C₁) = χ(𝒪_{C₁ ∩ C₂}): the Koszul identity on the curve"] openCurveCut
attribute [publish "the thesis theorem conditional on CurveCut (superseded)"]
  mainTheorem_of_openPoints_curveCut
attribute [publish "the canonical sequence: TwistFamily on every abelian surface"] openTwistFamily
attribute [publish "the thesis theorem conditional on StalkTwistRelation (superseded)"]
  mainTheorem_of_openPoints_klStalk
attribute [publish "Künneth for χ: χ(pr₁^*L ⊗ pr₂^*L^∨) = χ(L) χ(L^∨) on X × X"] openKLChiProduct
attribute [publish "|K(L)| ≥ χ(L)² from ℂ-linear Leray and Mumford's three facts"]
  openKLOrderChiLower_of_edge'
attribute [publish "the thesis theorem conditional on ChiProduct (superseded)"]
  mainTheorem_of_openPoints_chiProduct
attribute [publish "0 → A → A_ε → A → 0 on a first-order deformation"] Sard.epsSequence
attribute [publish "the universal curve along c + εu is V(t + εu)"] openUniversalCurveBaseChange
attribute [publish "the thesis theorem conditional on the universal curve's base change \
  (superseded)"]
  mainTheorem_of_openPoints_univ
attribute [publish "the Leray edge isomorphism Hⁿ(Y, F) ≅ Γ(Z, Rⁿf_*F) is ℂ-linear"]
  KL.lerayEdgeLinear
attribute [publish "ChiKernelLe from Mumford's three facts on R^q pr₁_*M"]
  openKLChiKernelLe_of_mumford
attribute [publish "R^q pr₁_*M = 0 for q ≠ 2 from global vanishing and zero-dimensional support"]
  KL.mumfordVanish_of_global
attribute [publish "ChiKernelLe from global vanishing, zero-dimensional support, length ≤ 1"]
  openKLChiKernelLe_of_global
attribute [publish "a nontrivial P ∈ Pic⁰(X) has no cohomology (Mumford §8 (vii))"]
  KLVanish.hi_eq_zero
attribute [publish "Hⁿ(X × X, μ^*L ⊗ pr₂^*L^∨) = 0 for n ≠ 2"] openKLGlobalVanishM
attribute [publish "ChiKernelLe from base change along pr₁, K(L) finite, length ≤ 1"]
  openKLChiKernelLe_of_bc
attribute [publish "constant rank over a reduced base is constant to first order: dim ker (D₀ + \
  εD₁) = 2m"]
  Sard.kernelDimDualNumbers
attribute [publish "the thesis theorem conditional on GrauertDualNumbers and BNStratumFamily \
  (superseded)"]
  mainTheorem_of_openPoints_grauert
attribute [publish "cohomology and base change along pr₁: no fibre cohomology at a ⇒ a ∉ supp \
  Rᵠpr₁_*M"]
  openKLMumfordBaseChange
attribute [publish "top-degree base change: R²pr₁_*M ⊗ κ(x) ≅ H² of the fibre"]
  KL.mumfordTopBaseChange
attribute [publish "ChiKernelLe from K(L) finite and reduced"] openKLChiKernelLe_of_reduced
attribute [publish "H0TwoTermComplex from a finite free complex computing H⁰ after any base change"]
  Sard.h0TwoTermComplex_of
attribute [publish "near a point of a proper flat family, a matrix whose kernel is H⁰ after every \
  base change"]
  Sard.h0BaseChangeComplex
attribute [publish "the two-term complex for h⁰ near a point (EGA III 7)"] h0TwoTermComplex
attribute [publish "the thesis theorem conditional on the two-term complex (superseded)"]
  mainTheorem_of_openPoints_twoTerm
attribute [publish "an irreducible curve in an infinite K(L) would have C² = 0, against NS = ℤL"]
  openKLCurveIsotropic
attribute [publish "K(L) is closed: the ℂ-points of supp R²pr₁_*M"] openKLClosed
attribute [publish "ChiKernelLe from the seesaw's local half and K(L) reduced"]
  openKLChiKernelLe_of_seesaw
attribute [publish "the seesaw, local half: trivial on every fibre ⇒ trivial near each point of \
  the base"]
  seesawOpen
attribute [publish "K(L) is finite for L ample"] openKLFinite
attribute [publish "the thesis theorem conditional on ChiKernelLe (superseded)"]
  mainTheorem_of_openPoints_chiKernel
attribute [publish "ChiKernelLe from K(L) finite and length ≤ 1"] openKLChiKernelLe_of_finite
attribute [publish "the thesis theorem conditional on the canonical sequence (superseded)"]
  mainTheorem_of_openPoints_sequence
attribute [publish "the thesis theorem conditional on Bogomolov (superseded)"]
  mainTheorem_of_openPoints_bogomolov
attribute [publish "the thesis theorem conditional on 6 open points (superseded)"]
  mainTheorem_of_openPoints_six
attribute [publish "the thesis theorem from 12 named statements"] mainTheorem_of_40
attribute [publish "OpenChiStructureZero from OpenH1StructureTwo"] openChiStructureZero_of_h1

/-! ### Reductions and results proved on the way -/

attribute [publish "χ(L) = h⁰(L) for L ample on an abelian surface"] chi_eq_h0
attribute [publish "Adjunction: a smooth C ∈ |L| has genus n + 1, given χ(𝒪_X) = 0"] adjunction_of
attribute [publish "E^∨ = ker(𝒪^h → i_*A): torsion free, rk = h, c₁·H = −2n, χ = n − deg A"]
  lmConstruction_of
attribute [publish "the kernel of E → i_*A' is torsion free with the expected invariants"]
  elementaryKernel_of
attribute [publish "an injective endomorphism of a coherent sheaf on an abelian surface is an iso"]
  monoEndIsIso
attribute [publish "a coherent sheaf of rank 0 has c₁·H ≥ 0 for L ample"] torsionDegreeNonneg
attribute [publish "the quotient of i_*A by a nonzero subsheaf has 0-dimensional support"]
  curveQuotientZeroDim
attribute [publish "without t ≠ 0 the adjunction statement fails: the zero section is not a curve"]
  not_isSmoothCurveOfGenus_zero
attribute [publish "base points can be removed without changing L(D)"] basePointRemoval
attribute [publish "Riemann–Roch spaces are finite dimensional"] rrSpaceFinite

/-! ### Every declaration stated on the wiki pages -/

attribute [publish] Adjunction
attribute [publish] CurveDegree
attribute [publish] curveDegree_of
attribute [publish] TorsionDegreeNonneg
attribute [publish] MonoEndIsIso
attribute [publish] StableIsSimple
attribute [publish] stableIsSimple_of
attribute [publish] CurveQuotientZeroDim
attribute [publish] TrivialSemistable
attribute [publish] trivialSemistable_of
attribute [publish] exists_section_span_germ_eq_top
attribute [publish] exists_epi_evalMap
attribute [publish] petri_of_base_case
attribute [publish] part1_of
attribute [publish] LazarsfeldMukaiStable
attribute [publish] lazarsfeldMukaiStable_of
attribute [publish] LMConstruction
attribute [publish] LMNoFlatSubsheaf
attribute [publish] lmNoFlatSubsheaf_of
attribute [publish] Bogomolov
attribute [publish] bogomolov_of_semistable
attribute [publish] part2_of
attribute [publish] GenericPetriBasePointFree
attribute [publish] genericPetri_of
attribute [publish] HomIsOne
attribute [publish] homIsOne_of
attribute [publish] prop_3_1
attribute [publish] prop_3_3
attribute [publish] HomFromHomogeneousKernels
attribute [publish] homFromHomogeneousKernels_of
attribute [publish] ElementaryKernel

end AbelianPetri

#ca_registry "registry/"
