/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.OpenPoints
import StacksFrontier.AlgebraicGeometry.Curves.DualizingInvertibleDimensionDuality

/-!
# A canonical divisor exists; the `ρ < 0` clause of part 2

* `exists_isCanonicalDivisor`: on a smooth projective curve over `ℂ` there is `K` with
  `deg K = 2g - 2`, `h⁰(K) = g` (a divisor of the class of `ω_C`).
* `h0_sub_h0_canonical`: Riemann–Roch with Serre duality, `h⁰(D) - h⁰(K - D) = deg D + 1 - g`.
* `rho_nonneg_of_petri`: the Petri condition forces `ρ ≥ 0`.
* `MainTheoremFull`, `mainTheoremFull_of_mainTheorem`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta TensorProduct

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri

section Curve

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- `ω_C` is invertible (Stacks spelling). -/
theorem dualizing_isInvertible :
    Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (Stacks.Duality.dualizingSheafOverField g) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
    (isInvertible_dualizingSheafOverField_of_isCurve g)

/-- `K` is a divisor of the class of `ω_C`. -/
def IsDualizingDivisor (K : ClosedPoint C →₀ ℤ) : Prop :=
  divisorClass g K = Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property _
    (dualizing_isInvertible g)

/-- `h⁰(D)` is `h⁰` of the chosen invertible module of the class of `D`. -/
theorem h0_eq_finrank_rep (D : ClosedPoint C →₀ ℤ) :
    h0 g D = Module.finrank ℂ (cohomologyOverField ℂ g
      (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).obj 0) := by
  unfold AbelianPetri.h0
  rw [finrank_rrSpace]
  rfl

/-- A divisor of the class of `ω_C` is canonical in the numerical sense. -/
theorem isCanonicalDivisor_of_isDualizingDivisor {K : ClosedPoint C →₀ ℤ}
    (hK : IsDualizingDivisor g K) : IsCanonicalDivisor g K := by
  have hdim1 : topologicalKrullDim C = 1 := IsCurve.topologicalKrullDim_eq_one (f := g)
  have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g.appTop) := isIso_globalSections_of_isAlgClosed ℂ g
  have hωag : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2
      (Stacks.Duality.dualizingSheafOverField g) := isInvertible_dualizingSheafOverField_of_isCurve g
  have hω := dualizing_isInvertible g
  have hdω : Stacks.Picard.picardDegree g (topologicalKrullDim_le_one g) (divisorClass g K) =
      2 * (genus g : ℤ) - 2 := by
    rw [hK]
    exact (Stacks.Picard.picardDegreeFun_picardClass g (topologicalKrullDim_le_one g) _ hω).trans
      (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible ℂ g _)
  refine ⟨?_, ?_⟩
  · have h := picardDegree_divisorClass g K
    rw [hdω] at h
    exact h.symm
  · rw [h0_eq_finrank_rep]
    set R := Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g K)
    have hRc : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property R.obj
        R.property = divisorClass g K :=
      Stacks.Picard.classOf_picardRepresentative C.toRingedSpace _
    obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ R.property hω).1 (hRc.trans hK)
    rw [finrank_cohomologyOverField_eq_of_iso ℂ g e 0]
    exact Stacks.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField g hdim1.le

theorem exists_isDualizingDivisor : ∃ K : ClosedPoint C →₀ ℤ, IsDualizingDivisor g K :=
  exists_divisorClass_eq g _

/-- **A canonical divisor exists.** -/
theorem exists_isCanonicalDivisor : ∃ K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor g K :=
  let ⟨K, hK⟩ := exists_isDualizingDivisor g
  ⟨K, isCanonicalDivisor_of_isDualizingDivisor g hK⟩

/-- **Serre duality for `𝒪(D)`**: `h¹(D) = h⁰(K - D)`. -/
theorem h1_eq_h0_canonical_sub {K : ClosedPoint C →₀ ℤ} (hK : IsDualizingDivisor g K)
    (D : ClosedPoint C →₀ ℤ) :
    Module.finrank ℂ (cohomologyOverField ℂ g
      (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).obj 1) =
      h0 g (K - D) := by
  have hdim1 : topologicalKrullDim C = 1 := IsCurve.topologicalKrullDim_eq_one (f := g)
  have hω := dualizing_isInvertible g
  set A := Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)
  have hA : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A.obj :=
    A.property
  have hAcl : Stacks.SheafOfModules.picardClass _ _ A.obj hA = divisorClass g D :=
    Stacks.Picard.classOf_picardRepresentative _ _
  have hAag : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 A.obj :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hA
  have hdual := finrank_cohomologyOverField_one_eq_zero_tensorPowerModuleNegOneTensorDualizing
    ℂ g hdim1.le A.obj
  rw [hdual]
  have hNi : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (Stacks.SheafOfModules.Invertible.tensorPowerModule A.obj (-1)) :=
    @Stacks.SheafOfModules.Invertible.tensorPower_isInvertible _ _ _ _ _ _ _ A.obj hA (-1)
  have hT : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨C.presheaf,
            CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp _ C.presheaf
              (CategoryTheory.forget₂ CommRingCat RingCat) C.ringCatSheaf.property⟩).obj
            (Stacks.SheafOfModules.Invertible.tensorPowerModule A.obj (-1))).obj
              (Stacks.Duality.dualizingSheafOverField g))) :=
    haveI := hNi
    haveI := hω
    Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _
  have hsum : (Stacks.SheafOfModules.picardClass _ _ _ hNi : Stacks.Picard.ofScheme C) +
      (Stacks.SheafOfModules.picardClass _ _ _ hω : Stacks.Picard.ofScheme C) =
      Stacks.SheafOfModules.picardClass _ _ _ hT :=
    Scheme.picardClass_tensorSheaf _ _ _ hNi hω hT
  have hneg : (Stacks.SheafOfModules.picardClass _ _ _ hNi : Stacks.Picard.ofScheme C) =
      -Stacks.SheafOfModules.picardClass _ _ A.obj hA :=
    @Stacks.SheafOfModules.picardClass_tensorPower_neg_one _ _ _ _ _ _ _ A.obj hA
  have hTcl : (Stacks.SheafOfModules.picardClass _ _ _ hT : Stacks.Picard.ofScheme C) =
      divisorClass g (K - D) := by
    have hK' : divisorClass g K = Stacks.SheafOfModules.picardClass C.sheaf.obj
        C.ringCatSheaf.property _ hω := hK
    refine hsum.symm.trans ?_
    rw [hneg, hAcl, map_sub]
    exact (congrArg (fun z => -(divisorClass g D) + z) hK'.symm).trans (neg_add_eq_sub _ _)
  rw [h0_eq_finrank_rep]
  set R := Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g (K - D))
  have hRc : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property R.obj
      R.property = divisorClass g (K - D) :=
    Stacks.Picard.classOf_picardRepresentative C.toRingedSpace _
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hT R.property).1
    (hTcl.trans hRc.symm)
  exact finrank_cohomologyOverField_eq_of_iso ℂ g e 0

/-- **Riemann–Roch**: `h⁰(D) - h⁰(K - D) = deg D + 1 - g`. -/
theorem h0_sub_h0_canonical {K : ClosedPoint C →₀ ℤ} (hK : IsDualizingDivisor g K)
    (D : ClosedPoint C →₀ ℤ) :
    (h0 g D : ℤ) - (h0 g (K - D) : ℤ) = divDeg D + 1 - (genus g : ℤ) := by
  have hRR := h0_sub_h1 g (divisorClass g D)
  rw [h1_eq_h0_canonical_sub g hK D, picardDegree_divisorClass] at hRR
  rw [h0_eq_finrank_rep]
  exact hRR

set_option linter.deprecated false in
/-- The product of two Riemann–Roch spaces lies in the Riemann–Roch space of the sum. -/
theorem petriMap_mem (D K : ClosedPoint C →₀ ℤ)
    (z : letI := ffAlg g; rrSpace g D ⊗[ℂ] rrSpace g (K - D)) :
    letI := ffAlg g
    petriMap g D K z ∈ rrSpace g K := by
  let := ffAlg g
  have : IsIntegral C := inferInstance
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul x y =>
    show petriMap g D K (x ⊗ₜ[ℂ] y) ∈ rrSpace g K
    rw [petriMap_tmul]
    by_cases hx : (x : C.functionField) = 0
    · rw [hx, zero_mul]; exact Submodule.zero_mem _
    by_cases hy : (y : C.functionField) = 0
    · rw [hy, mul_zero]; exact Submodule.zero_mem _
    refine (mem_rrSpace g).2 (Or.inr fun p => ?_)
    have h1 := ((mem_rrSpace g).1 x.2).resolve_left hx p
    have h2 := ((mem_rrSpace g).1 y.2).resolve_left hy p
    have := dvr_closedPoint g p
    rw [Scheme.ord_mul hx hy]
    have h3 : (K - D) p = K p - D p := rfl
    omega

/-- An injective Petri map forces `h⁰(D) · h⁰(K - D) ≤ h⁰(K)`. -/
theorem h0_mul_le_of_petri (D K : ClosedPoint C →₀ ℤ)
    (hinj : Function.Injective (petriMap g D K)) :
    h0 g D * h0 g (K - D) ≤ h0 g K := by
  let := ffAlg g
  have : IsIntegral C := inferInstance
  have f1 : FiniteDimensional ℂ (rrSpace g D) := rrSpaceFinite g D
  have f2 : FiniteDimensional ℂ (rrSpace g (K - D)) := rrSpaceFinite g (K - D)
  have f3 : FiniteDimensional ℂ (rrSpace g K) := rrSpaceFinite g K
  have hle : LinearMap.range (petriMap g D K) ≤ rrSpace g K := by
    rintro _ ⟨z, rfl⟩
    exact petriMap_mem g D K z
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 := Submodule.finrank_mono hle
  rw [h1, Module.finrank_tensorProduct] at h2
  exact h2

/-- **The Petri condition forces `ρ ≥ 0`.** -/
theorem rho_nonneg_of_petri (r d : ℕ) (D : ClosedPoint C →₀ ℤ) (hdeg : divDeg D = d)
    (hh : h0 g D = r + 1) (hP : PetriCondition g r d) : 0 ≤ rho (genus g) r d := by
  obtain ⟨K, hK⟩ := exists_isDualizingDivisor g
  have hKc := isCanonicalDivisor_of_isDualizingDivisor g hK
  have hmul := h0_mul_le_of_petri g D K (hP D K hKc hdeg hh)
  have hrr := h0_sub_h0_canonical g hK D
  rw [hKc.2, hh] at hmul
  rw [hh, hdeg] at hrr
  rw [rho_nonneg_iff]
  have hm : (((r + 1) * h0 g (K - D) : ℕ) : ℤ) ≤ (genus g : ℤ) := by exact_mod_cast hmul
  push_cast at hm hrr
  have e : (h0 g (K - D) : ℤ) = (genus g : ℤ) - d + r := by linarith
  rw [e] at hm
  exact hm

end Curve

/-- **Teorema** (p. 1), with the `ρ < 0` clause of part 2 stated: `MainTheorem` plus, on the
generic curve and for `d ≠ g - 1`, no `A` with `h⁰ = r + 1` and `deg = d` when `ρ(g, r, d) < 0`. -/
def MainTheoremFull : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
    topologicalKrullDim X.left = 2 →
  ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
    Scheme.Modules.IsAmple X.left L →
  ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
    (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X) →
    (∀ t : Γ(L, ⊤), t ≠ 0 → Smooth (curveOf X L t) →
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → rho (n + 1) r d < -(r * (r + 2)) →
        NoLineBundle' (curveOf X L t) r d) ∧
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧
      ∀ r d : ℕ, 1 ≤ r → d ≠ n →
        PetriCondition' (curveOf X L t) r d ∧
        (rho (n + 1) r d < 0 → NoLineBundle' (curveOf X L t) r d))

/-- **`MainTheorem` gives `MainTheoremFull`.** -/
theorem mainTheoremFull_of_mainTheorem (h : MainTheorem) : MainTheoremFull := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  obtain ⟨h1, b, Q, hsp, hli, hQ, hP⟩ := h X hdim L hamp n hn hh0 hNS
  refine ⟨h1, b, Q, hsp, hli, hQ, fun c hc => ?_⟩
  obtain ⟨hs, hpet⟩ := hP c hc
  refine ⟨hs, fun r d hr hd => ⟨hpet r d hr hd, fun hρ => ?_⟩⟩
  intro i1 i2 i3 i4 D hdeg hh
  have hp := hpet r d hr hd
  have hnn := rho_nonneg_of_petri _ r d D hdeg hh hp
  rw [hs.2] at hnn
  push_cast at hnn
  linarith

theorem mainTheorem_of_mainTheoremFull (h : MainTheoremFull) : MainTheorem := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  obtain ⟨h1, b, Q, hsp, hli, hQ, hP⟩ := h X hdim L hamp n hn hh0 hNS
  exact ⟨h1, b, Q, hsp, hli, hQ, fun c hc =>
    ⟨(hP c hc).1, fun r d hr hd => ((hP c hc).2 r d hr hd).1⟩⟩

/-- The full theorem from the three open points. -/
theorem mainTheoremFull_of_openPoints_split (hred : OpenKLStalkReduced) (hS : OpenBNStratumPoincare)
    (hp : OpenPareschi18Split) : MainTheoremFull :=
  mainTheoremFull_of_mainTheorem (mainTheorem_of_openPoints_split hred hS hp)

end AbelianPetri
