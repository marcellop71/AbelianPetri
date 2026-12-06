/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.FiniteLength

/-!
# The numbers of the theta transform for a `g^r_n`, without `h⁰(A) = 2`

Item W1c′ of the plan for the case `k = 2` in every rank (§5, Q2). Setting of
`Theta/GenericPoint.lean` and `Theta/FiniteLength.lean`, with `h⁰(A)` arbitrary: `X` an abelian
surface over `ℂ`, `NS(X) = ℤ[L]`, `h⁰(L) = n ≥ 2`, `C = Z(t) ∈ |L|` smooth of genus `n + 1`,
`A = 𝒪_C(D)` base-point-free of degree `n`, `𝒲 = ker(𝒪^h → i_* A)` (`lmDual`), `E = 𝒲^∨`,
`𝒯 = R²Φ_N(𝒲)` (`thetaSheaf`), `N = L⁻¹ ⊗ P_{x₀}⁻¹` (`twistN`).

## Where `h⁰(A) = 2` entered the pencil numerics (Q2)

In `Theta.exists_theta_numerics_lmE` the hypothesis `h2` is used at two places only:

* `exists_point_hi_two_eq_zero` (the point `a₀`) uses `finite_inZ_fibre`, the rank-`2`
  description of the fibres `Z_l ⊂ φ_L⁻¹{±c}` (`KernelsSymmetry`). Finiteness of `Z_l` holds in
  every rank (`PencilIncidenceFibres.finite_inZ_fibre_higherRank`), and that is all that is
  needed.
* `theta_numerics_twistN_of_eq` substitutes `h = 2` into `theta_numerics_of_point`, whose chain
  (`theta_numerics_of_chi_one`) is stated for `s : Fin 2`; its proof uses `h` only through
  `χ(R²Φ(𝒪^h)) = h χ(L)²`. So in rank `r` the number is **`χ(𝒯) = h⁰(A) n² = (r + 1) n²`**, not
  `2n²`: "`χ(𝒯) ≤ 2n²`" is **false** for `r ≥ 2`. It is not what `Theta/A2Finite` consumes:
  `Theta.finite_supp_cokernel` takes `rk 𝒯 = 0` and `deg_H 𝒯 ≤ 2n²`.

`deg_H 𝒯 ≤ 2n²` (`Theta.degH_thetaSheaf_pencil_le`) used `h⁰ = 2` only through
`h⁰(K - D) = 2 > 0` (a nonzero `𝒪_C(D) → 𝒪_C(K)`) and `s : Fin 2`; `deg_H 𝒯` does not depend on
`h`. By Riemann–Roch `h⁰(K - D) = h⁰(D)` at degree `g - 1`, so the bound holds in every rank.

## Proved here (any `h⁰(A) ≥ 1`)

* `finrank_h0_residual_rank`: `h⁰(K - D) = h⁰(D)` for `deg D = g - 1`.
* `exists_lineBundle_hom_ne_zero_rank`, `exists_curveSequence_rank`: the curve sequence (I1)
  `0 → i_* 𝒪_C(D) → i_* 𝒪_C(K) → T → 0`, `χ(T) = n`, `dim supp T ≤ 0`.
* `degH_thetaSheaf_rank_le`: `deg_H 𝒯 ≤ 2n²` from `FiniteLengthTransform`, sections `Fin h`.
* `theta_numerics_of_chi_one_rank`: `χ(𝒯) = c₀ + h n²`, `deg_H 𝒯 = c₁ - c₀`, `rk 𝒯 = 0`.
* `theta_numerics_of_point_rank`, `theta_numerics_twistN_rank`: `χ(𝒯) = h n²`, `rk 𝒯 = 0`,
  from one point `a₀` with `φ_L(a₀) ≠ 0`, `H²(𝒲 ⊗ P_{a₀}) = 0`.
* `exists_point_hi_two_eq_zero_rank`: such a point `a₀` exists, given a second homomorphism
  `φ ∉ ℂ q`.
* `theta_numerics_lmE_rank`, `degH_thetaSheaf_lmE_rank_le` and, packaged,
  **`exists_theta_numerics_degH_lmE_rank`**: there is `x₀ ∉ C + K(L)` with
  `χ(𝒯) = h⁰(A) n²`, `rk 𝒯 = 0` and `deg_H 𝒯 ≤ 2n²`, for `N = L⁻¹ ⊗ P_{x₀}⁻¹`.

## NOT proved here

* **`A₂` finite in rank `r`.** `Theta.exists_A2_finite_lmE` needs, besides the numbers above
  (all now available in rank `r`), a section `u : P → 𝒯` from an invertible `P ∈ Pic⁰` whose
  image has infinite, `K(L)`-stable support. For pencils it is built from the normal forms of
  `End(ker)` (`Spectral.NormaliseG1InputsA2`, `PencilEnd.exists_normalForms_lmE`), which exist
  only for `h⁰(A) = 2`. No such section is constructed here.
* `deg_H 𝒯 = 2n²` (only the upper bound, as for pencils).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Rank

open Stacks.ProjectionFormula (tensorRightInvertible)
open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof
open DualCurveInfinite Spectral.Theta
open Stacks.Zeta

attribute [local instance] KernelsDet.ofRank_one

section Residual

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- **`h⁰(K - D) = h⁰(D)`** for `deg D = g - 1` (Riemann–Roch), any `h⁰(D)`. -/
theorem finrank_h0_residual_rank (n : ℕ) (hg : genus (curveOf X L t) = n + 1)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K) (hdeg : divDeg D = n) :
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t (K - D)) 0) =
      h0 (curveOf X L t) D := by
  have hrep := h0_eq_finrank_rep (curveOf X L t) (K - D)
  have hres := Sanity.h0_residual (curveOf X L t) hKc D
  rw [hdeg, hg] at hres
  push_cast at hres
  have h0' : h0 (curveOf X L t) (K - D) = h0 (curveOf X L t) D := by omega
  rw [← h0']
  exact hrep.symm

end Residual

section Curve

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

variable (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (n : ℕ) (hg : genus (curveOf X L t) = n + 1)
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (hKc : IsCanonicalDivisor (curveOf X L t) K) (hpos : 0 < h0 (curveOf X L t) D)
  (hdeg : divDeg D = n)

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
include hg hKc hpos hdeg in
/-- A nonzero `𝒪_C(D) ⟶ 𝒪_C(K)` on the curve, from `h⁰(K - D) = h⁰(D) ≥ 1` (any rank). -/
theorem exists_lineBundle_hom_ne_zero_rank :
    ∃ φ : lineBundle L t D ⟶ lineBundle L t K, φ ≠ 0 := by
  let C := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
  have hA := DualCurveInfinite.isInvertibleModule_lineBundle L t D
  have hB := DualCurveInfinite.isInvertibleModule_lineBundle L t K
  have hR := DualCurveInfinite.isInvertibleModule_lineBundle L t (K - D)
  have hAf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lineBundle L t D) :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} _ 1
  have hAd : Stacks.Ample.IsInvertibleModule C (Stacks.Duality.dualModule (lineBundle L t D)) :=
    instIsInvertibleModuleDualModule (X := Over.mk (curveOf X L t)) (lineBundle L t D)
  have hcd : cls (Stacks.Duality.dualModule (lineBundle L t D)) = -cls (lineBundle L t D) :=
    cls_dualModule_deg (X := Over.mk (curveOf X L t)) (lineBundle L t D)
  have hP : Stacks.Ample.IsInvertibleModule C ((Scheme.Modules.pullback (𝟙 C)).obj
      (Stacks.Duality.dualModule (lineBundle L t D))) :=
    KernelsDet.isInvertibleModule_of_iso (A := Stacks.Duality.dualModule (lineBundle L t D))
      ((Scheme.Modules.pullbackId C).app (Stacks.Duality.dualModule (lineBundle L t D))).symm
  have hcp : cls ((Scheme.Modules.pullback (𝟙 C)).obj
      (Stacks.Duality.dualModule (lineBundle L t D))) =
      cls (Stacks.Duality.dualModule (lineBundle L t D)) :=
    KernelsDet.cls_congr
      ((Scheme.Modules.pullbackId C).app (Stacks.Duality.dualModule (lineBundle L t D)))
  obtain ⟨e⟩ : Nonempty (tens C (lineBundle L t K) ((Scheme.Modules.pullback (𝟙 C)).obj
      (Stacks.Duality.dualModule (lineBundle L t D))) ≅ lineBundle L t (K - D)) := by
    apply KernelsDet.nonempty_iso_of_cls_eq
    have hcl : ∀ E : ClosedPoint C →₀ ℤ,
        (haveI := DualCurveInfinite.isInvertibleModule_lineBundle L t E
        cls (lineBundle L t E)) = divisorClass (curveOf X L t) E :=
      fun E => Stacks.Picard.classOf_picardRepresentative _ _
    rw [KernelsDet.cls_tens, hcp, hcd, hcl K, hcl D, hcl (K - D), map_sub, sub_eq_add_neg]
  have hpos' : ∀ (q : C ⟶ Spec (.of ℂ)) (_ : q = curveOf X L t), 0 < Module.finrank ℂ
      (cohomologyOverField ℂ q (Scheme.Modules.tensorProductModule _ (lineBundle L t K)
        ((Scheme.Modules.pullback (𝟙 C)).obj
          (Stacks.Duality.dualModule (lineBundle L t D)))) 0) := by
    rintro q rfl
    have h1 := finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) e 0
    have h2' := finrank_h0_residual_rank L t n hg D K hKc hdeg
    change 0 < Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      (tens C (lineBundle L t K) ((Scheme.Modules.pullback (𝟙 C)).obj
        (Stacks.Duality.dualModule (lineBundle L t D)))) 0)
    omega
  have : IsProper (𝟙 C ≫ curveOf X L t) := by rw [Category.id_comp]; infer_instance
  obtain ⟨φ, hφ⟩ := exists_ne_zero_of_finrank_pos (𝟙 C) (curveOf X L t) (lineBundle L t D)
    (Stacks.Duality.dualModule (lineBundle L t D)) hAf (Iso.refl _) (lineBundle L t K)
    (hpos' _ (Category.id_comp _))
  refine ⟨φ ≫ ((Scheme.Modules.pushforwardId C).app (lineBundle L t K)).hom, fun h0 => hφ ?_⟩
  have h1 := congrArg (· ≫ ((Scheme.Modules.pushforwardId C).app (lineBundle L t K)).inv) h0
  simpa using h1

include hdim hamp hNS hg hKc hpos hdeg in
/-- **(I1)** `0 ⟶ i_* 𝒪_C(D) ⟶ i_* 𝒪_C(K) ⟶ T ⟶ 0` with `T` coherent, of zero-dimensional
support and `χ(T) = n` (any rank). -/
theorem exists_curveSequence_rank :
    ∃ (f₁ : pushedLineBundle L t D ⟶ pushedLineBundle L t K) (_ : Mono f₁),
      (cokernel f₁).IsCoherent ∧
        topologicalKrullDim (_root_.SheafOfModules.supp (cokernel f₁)) ≤ 0 ∧
        chi X (cokernel f₁) = n := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨φ, hφ⟩ := exists_lineBundle_hom_ne_zero_rank L t n hg D K hKc hpos hdeg
  let C := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
  have ht0 := ne_zero_of_isCurve X L hdim t
  have hint : IsIntegral C := Spectral.KInv.isIntegral_zeroScheme L hamp hNS hdim t ht0
  have hA := DualCurveInfinite.isInvertibleModule_lineBundle L t D
  have hB := DualCurveInfinite.isInvertibleModule_lineBundle L t K
  have hint' : IsIntegral (Over.mk (curveOf X L t)).left := hint
  have hln : IsLocallyNoetherian (Over.mk (curveOf X L t)).left :=
    ‹IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme›
  have hA' : Stacks.Ample.IsInvertibleModule (Over.mk (curveOf X L t)).left
    (lineBundle L t D) := hA
  have hB' : Stacks.Ample.IsInvertibleModule (Over.mk (curveOf X L t)).left
    (lineBundle L t K) := hB
  obtain ⟨hAc, hAtf, hA1⟩ :=
    KernelsPicZero.invertible_basics (X := Over.mk (curveOf X L t)) (lineBundle L t D)
  obtain ⟨hBc, hBtf, -⟩ :=
    KernelsPicZero.invertible_basics (X := Over.mk (curveOf X L t)) (lineBundle L t K)
  have hmono : Mono φ := KernelsPicZero.mono_of_ne_zero_of_rk_one
    (X := Over.mk (curveOf X L t)) hAc hAtf hA1 hBc hBtf φ hφ
  have := Functor.preservesMonomorphisms_of_adjunction
    (Scheme.Modules.pullbackPushforwardAdjunction (curveι L t))
  let f₁ : pushedLineBundle L t D ⟶ pushedLineBundle L t K :=
    (Scheme.Modules.pushforward (curveι L t)).map φ
  have hf : Mono f₁ := Functor.map_mono _ φ
  have hDc := pushedCoherent X L t D
  have hKc' := pushedCoherent X L t K
  have hTc : (cokernel f₁).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hDc hKc' f₁
  have hnz : ¬ IsZero (pushedLineBundle L t D) :=
    CanSeq.not_isZero_pushforward (curveι L t) (lineBundle L t D)
  have hdimT := curveQuotientZeroDim X L t K _ f₁ hf hDc hnz
  have hS : (ShortComplex.mk f₁ (cokernel.π f₁) (cokernel.condition f₁)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f₁ }
  have hχ := chi_add_of_shortExact hS hDc hKc' hTc
  dsimp only at hχ
  rw [chi_pushedLineBundle, chi_pushedLineBundle, hKc.1, hdeg, hg] at hχ
  refine ⟨f₁, hf, hTc, hdimT, ?_⟩
  push_cast at hχ
  linarith

end Curve

section Main

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

include hdim in
/-- **`deg_H 𝒯 ≤ 2n²`** for a base-point-free `g^r_n`, any `h⁰(A) ≥ 1` and sections indexed by
any `Fin h`, from `FiniteLengthTransform` (`Theta.degH_thetaSheaf_pencil_le` without `h⁰ = 2`). -/
theorem degH_thetaSheaf_rank_le (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (hg : genus (curveOf X L t) = n + 1)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hd : divDeg D = n) (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (hpos : 0 < h0 (curveOf X L t) D)
    {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D)))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0)
    (hF : FiniteLengthTransform L N) :
    degH X L (thetaSheaf L N (pushedLineBundle L t D) s) ≤ 2 * (n : ℤ) ^ 2 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hin : hi X L 0 = n := hh0
  obtain ⟨V, eV, f₂, g₂, w₂, h₂⟩ := exists_sectionSequence hdim L t hamp n hh0 K hKc
  obtain ⟨f₁, hf₁, hTc, hTd, hTχ⟩ := exists_curveSequence_rank hdim L t hamp hNS n hg D K hKc
    hpos hd
  obtain ⟨hTr, hTdeg⟩ := hF _ hTc hTd
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  have hVc : V.IsCoherent := by
    have := isWeakSerreClass_coherentModules X.left
    exact ObjectProperty.prop_of_iso (P := fun P : X.left.Modules => P.IsCoherent) eV.symm hLc
  -- `W = 𝒪^n ⊗ N ≅ Φ⁰(L)`
  obtain ⟨e0⟩ := nonempty_thetaFunctor_zero_self_iso hdim L N hamp
  rw [hin] at e0
  have hFc : ∀ G : X.left.Modules, G.IsCoherent →
      ((tensorRightInvertible X.left N).obj G).IsCoherent := fun G _ =>
    haveI := isInvertible_of_rankOne N
    SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X.left G N
  obtain ⟨hWr, hWd⟩ := rk_degH_obj_trivialSheaf L (tensorRightInvertible X.left N) hFc n
  change rk X (tens X.left (trivialSheaf X.left n) N) =
    n * rk X (tens X.left (structureModule X.left) N) at hWr
  change degH X L (tens X.left (trivialSheaf X.left n) N) =
    n * degH X L (tens X.left (structureModule X.left) N) at hWd
  have hU : Stacks.Ample.IsInvertibleModule X.left (tens X.left (structureModule X.left) N) :=
    KernelsDet.isInvertibleModule_of_iso (KL.unitTensIso X.left N).symm
  have hUcls : cls (tens X.left (structureModule X.left) N) - (-1 : ℤ) • cls L ∈
      Faltings.picZero ℂ X := by
    rw [KernelsDet.cls_congr (KL.unitTensIso X.left N), neg_one_zsmul, sub_neg_eq_add]
    exact hN
  have hUd := Spectral.degH_eq_of_cls hdim L hamp hNS _ (-1) hUcls
  have hUr := (KernelsPicZero.invertible_basics (tens X.left (structureModule X.left) N)).2.2
  have hWc : (tens X.left (trivialSheaf X.left n) N).IsCoherent :=
    hFc _ (trivialSheaf_isCoherent X.left n)
  let ej : tens X.left (trivialSheaf X.left n) N ≅ (thetaFunctor L N 0).obj V :=
    e0.symm ≪≫ (thetaFunctor L N 0).mapIso eV.symm
  have hj : Mono ej.hom := CanSeq.mono_iso_hom ej
  have hV1 : IsZero ((thetaFunctor L N 1).obj V) :=
    (isZero_thetaFunctor_self hdim L N hamp 1 one_pos).of_iso ((thetaFunctor L N 1).mapIso eV)
  have hS₁ : (ShortComplex.mk f₁ (cokernel.π f₁) (cokernel.condition f₁)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f₁ }
  have hmain := degH_thetaSheaf_le_of_sequences hdim L N hamp n hn hh0 hNS
    (pushedCoherent X L t D) s hepi (pushedSuppDim L t D)
    (rk_thetaSheaf_eq_zero hdim L N (pushedCoherent X L t D) s a₀ ha)
    (isZero_thetaFunctor_of_isZero_Phi0 L N 0 h0) hVc (pushedCoherent X L t K) hTc
    f₂ g₂ w₂ h₂ f₁ (cokernel.π f₁) (cokernel.condition f₁) hS₁ hV1 hWc ej.hom (-(2 * (n : ℤ) ^ 2))
    (by
      rw [hWr, hUr, mul_one]
      rw [hTχ] at hTr
      exact_mod_cast hTr)
    (by
      rw [hWd, hUd, hχ]
      apply le_of_eq
      ring)
    hTdeg
  linarith


include hdim in
/-- **T2 reduced to two numbers, sections `Fin h`.** With `c₀ = χ(R¹Φ_N(i_*A))` and
`c₁ = χ(R¹Φ_{N ⊗ L}(i_*A))`: `χ(𝒯) = c₀ + h n²`, `deg_H 𝒯 = c₁ - c₀`, `rk 𝒯 = 0`
(`Theta.theta_numerics_of_chi_one` for any `h`). -/
theorem theta_numerics_of_chi_one_rank (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0)
    (c₀ c₁ : ℤ)
    (h₀ : chi X ((thetaFunctor L N 1).obj (pushedLineBundle L t D)) = c₀)
    (h₁ : chi X ((thetaFunctor L (tens X.left N L) 1).obj (pushedLineBundle L t D)) = c₁) :
    chi X (thetaSheaf L N _ s) = c₀ + h * (n : ℤ) ^ 2 ∧
      degH X L (thetaSheaf L N _ s) = c₁ - c₀ ∧
      rk X (thetaSheaf L N _ s) = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hv := mumfordVanish hdim L hamp n hn hh0 hNS
  have hsR : KL.MumfordRTwoSuppDim X L :=
    openKLRqSuppFinite_of openKLMumfordBaseChange openKLFinite X hdim L hamp n hn hh0 hNS 2
  have hM : (pushedLineBundle L t D).IsCoherent := pushedCoherent X L t D
  have hS := pushedSuppDim L t D
  have hrk := rk_thetaSheaf_eq_zero hdim L N hM s a₀ ha
  refine ⟨?_, ?_, hrk⟩
  · rw [chi_thetaSheaf_eq' hdim L N hamp hv hsR hM s hepi hS, h₀, hχ]
  · rw [degH_thetaSheaf_eq' hdim L N hamp hv hsR hM s hepi hS hrk, h₀, h₁]

include hdim in
/-- **T2 from one point, sections `Fin h`.** `χ(𝒯) = h n²` and `rk 𝒯 = 0`, for `N` of class
`-[L] + ξ`, `ξ ∈ Pic⁰` with `ξ + φ_L(y) ≠ 0` on `C`, given one `ℂ`-point `a₀` off `K(L)` with
`H²(X, 𝒲 ⊗ P_{a₀}) = 0` (`Theta.theta_numerics_of_point` for any `h`). -/
theorem theta_numerics_of_point_rank (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hg : genus (curveOf X L t) = n + 1) (hd : divDeg D = n)
    (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (hx : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), cls N + cls L + KL.phi X L (ptX L t y hy) ≠ 0)
    {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hφ : KL.phi X L a₀ ≠ 0)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0) :
    chi X (thetaSheaf L N _ s) = h * (n : ℤ) ^ 2 ∧ rk X (thetaSheaf L N _ s) = 0 := by
  have hA := isInvertibleModule_lineBundle L t D
  have h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D)) :=
    isZero_Phi0_zero_of_point L t (lineBundle L t D) a₀
      (hi_pushedLineBundle_tens_fibreBundle hdim L hamp hNS t D n hg hd s hepi a₀ hφ ha)
  have hc := chi_thetaFunctor_one_pushedLineBundle hdim L hamp hNS N t D hN hx h0
  obtain ⟨h1, -, h3⟩ := theta_numerics_of_chi_one_rank hdim L N hamp n hn hh0 hNS t D s hepi a₀
    ha 0 _ hc rfl
  exact ⟨by rw [h1, zero_add], h3⟩

attribute [local instance] isInvertibleModule_twistN

include hdim in
/-- **T2 with the twist chosen, sections `Fin h`.** For `x₀ ∉ C + K(L)` and
`N = L⁻¹ ⊗ P_{x₀}⁻¹`: `χ(𝒯) = h n²` and `rk 𝒯 = 0`, given one `ℂ`-point `a₀` off `K(L)` with
`H²(X, 𝒲 ⊗ P_{a₀}) = 0`. -/
theorem theta_numerics_twistN_rank (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hg : genus (curveOf X L t) = n + 1) (hd : divDeg D = n)
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hx₀ : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L x₀ ≠ KL.phi X L (ptX L t y hy))
    {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hφ : KL.phi X L a₀ ≠ 0)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0) :
    chi X (thetaSheaf L (twistN L x₀) _ s) = h * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L (twistN L x₀) _ s) = 0 := by
  have hc : cls (twistN L x₀) + cls L = -KL.phi X L x₀ := by rw [cls_twistN]; abel
  refine theta_numerics_of_point_rank hdim L (twistN L x₀) hamp n hn hh0 hNS t D hg hd ?_ ?_ s
    hepi a₀ hφ ha
  · rw [hc]
    exact (Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L x₀)
  · intro y hy h
    rw [hc, neg_add_eq_zero] at h
    exact hx₀ y hy h

end Main

section LM

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme PencilIncidenceFibres

attribute [local instance] isInvertibleModule_twistN AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The point `a₀` in every rank.** For a base-point-free `D` on `C = Z(t)` (any `h⁰(D)`), the
canonical sequence with quotient `q` and a second homomorphism `φ ∉ ℂ q`, there is a `ℂ`-point
`a₀` off `K(L)` with `H²(X, 𝒲 ⊗ P_{a₀}) = 0` (`Theta.exists_point_hi_two_eq_zero` with
`finite_inZ_fibre_higherRank` in place of the rank-`2` `finite_inZ_fibre`). -/
theorem exists_point_hi_two_eq_zero_rank (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a₀ ≠ 0 ∧
      hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨Z, hZ, hmem⟩ := isClosed_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have hfin : ∀ l : ℂ, {a | PtIn X (⟨Z, hZ⟩ : TopologicalSpace.Closeds (fam X)) a l}.Finite :=
    fun l => (finite_inZ_fibre_higherRank hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hφ
      l).subset fun a ha => (hmem a l).1 ha
  obtain ⟨a, haS, hal⟩ := exists_point_not_ptIn hdim ⟨Z, hZ⟩ hfin (KL.kernelSet X L)
    (openKLFinite X hdim L hamp n hn hh0 hNS)
  have hφa : KL.phi X L a ≠ 0 := fun h => haS ((KL.mem_kernelSet_iff X L a).2 h)
  refine ⟨a, hφa, ?_⟩
  have := isInvertibleModule_fibreBundle L a
  have hW : (lmDual (pushedLineBundle L t D) s).IsCoherent :=
    isCoherent_lmDual (pushedCoherent X L t D) s
  refine hi_two_tens_eq_zero_of_hom hdim _ _ fun u => ?_
  by_contra hu
  obtain ⟨l, hl⟩ := (exists_inZ_iff hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ hφa).2
    ⟨u, hu⟩
  exact hal l ((hmem a l).2 hl)

/-- **T2 in every rank.** In the setting of `exists_point_hi_two_eq_zero_rank`, for
`x₀ ∉ C + K(L)` and `N = L⁻¹ ⊗ P_{x₀}⁻¹`: `χ(𝒯) = h⁰(A) n²` and `rk 𝒯 = 0`. -/
theorem theta_numerics_lmE_rank (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hx₀ : ∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L x₀ ≠ KL.phi X L (ptX L t y hy)) :
    chi X (thetaSheaf L (twistN L x₀) _ s) = h0 (curveOf X L t) D * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L (twistN L x₀) _ s) = 0 := by
  obtain ⟨a₀, hφa, ha⟩ := exists_point_hi_two_eq_zero_rank hdim hamp n hn hh0 hNS t D K hKc s hD
    hs j q w hS φ hq hφ
  exact theta_numerics_twistN_rank hdim L hamp n hn hh0 hNS t D hg.2 hdeg x₀ hx₀ s hs.1 a₀ hφa ha

/-- **`deg_H 𝒯 ≤ 2n²` in every rank**, `N = L⁻¹ ⊗ P_{x₀}⁻¹` for any `ℂ`-point `x₀`, in the
setting of `exists_point_hi_two_eq_zero_rank` with `h⁰(A) ≥ 1`. -/
theorem degH_thetaSheaf_lmE_rank_le (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (hpos : 0 < h0 (curveOf X L t) D)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    degH X L (thetaSheaf L (twistN L x₀) _ s) ≤ 2 * (n : ℤ) ^ 2 := by
  obtain ⟨a₀, hφa, ha⟩ := exists_point_hi_two_eq_zero_rank hdim hamp n hn hh0 hNS t D K hKc s hD
    hs j q w hS φ hq hφ
  have hA := isInvertibleModule_lineBundle L t D
  have hN : cls (twistN L x₀) + cls L ∈ Faltings.picZero ℂ X := by
    have hc : cls (twistN L x₀) + cls L = -KL.phi X L x₀ := by rw [cls_twistN]; abel
    rw [hc]
    exact (Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L x₀)
  have h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D)) :=
    isZero_Phi0_zero_of_point L t (lineBundle L t D) a₀
      (hi_pushedLineBundle_tens_fibreBundle hdim L hamp hNS t D n hg.2 hdeg s hs.1 a₀ hφa ha)
  exact degH_thetaSheaf_rank_le hdim L (twistN L x₀) hamp n hn hh0 hNS hN t hg.2 D K hdeg hKc
    hpos s hs.1 h0 a₀ ha (finiteLengthTransform hdim L (twistN L x₀) hamp hNS hN)

/-- **The numbers of `𝒯` in every rank, packaged**: there is a `ℂ`-point `x₀ ∉ C + K(L)` such
that, for `N = L⁻¹ ⊗ P_{x₀}⁻¹`, `χ(𝒯) = h⁰(A) n²`, `rk 𝒯 = 0` and `deg_H 𝒯 ≤ 2n²`
(`Theta.exists_theta_numerics_degH_lmE` without `h⁰(A) = 2`). -/
theorem exists_theta_numerics_degH_lmE_rank (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (hpos : 0 < h0 (curveOf X L t) D)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    ∃ x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      (∀ (y : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
        (hy : y ≫ curveOf X L t = 𝟙 _), KL.phi X L x₀ ≠ KL.phi X L (ptX L t y hy)) ∧
      chi X (thetaSheaf L (twistN L x₀) _ s) = h0 (curveOf X L t) D * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L (twistN L x₀) _ s) = 0 ∧
      degH X L (thetaSheaf L (twistN L x₀) _ s) ≤ 2 * (n : ℤ) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_phi_ne hdim L t (openKLFinite X hdim L hamp n hn hh0 hNS)
  obtain ⟨hχ, hr⟩ := theta_numerics_lmE_rank hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ
    hq hφ hdeg hg x₀ hx₀
  exact ⟨x₀, hx₀, hχ, hr, degH_thetaSheaf_lmE_rank_le hdim hamp n hn hh0 hNS t D K hKc s hD hs
    hpos j q w hS φ hq hφ hdeg hg x₀⟩

end LM

end AbelianPetri.Rank
