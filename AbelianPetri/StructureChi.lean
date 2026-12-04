/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Kodaira
import AbelianPetri.Trivial
import AbelianPetri.LMKernel
import MMP.AlgebraicGeometry.Analytic.SurfaceHodge.DegreeOneSymmetry
import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharDirectSum.Basic
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing

/-!
# `χ(𝒪_X) = 2 - h¹(𝒪_X)`, and `h¹(𝒪_X) ≤ 2`

On the abelian surface `X`:

* `hi_unit_zero`: `h⁰(𝒪_X) = 1` (global functions on an integral proper scheme over `ℂ`);
* `hi_unit_two`, `hi_unit_of_three_le`: `h²(𝒪_X) = h⁰(K_X) = 1` and `h^i(𝒪_X) = 0` for `i ≥ 3`
  (Serre duality, `K_X ≅ 𝒪_X`);
* `chi_unit_eq`: hence `χ(𝒪_X) = 2 - h¹(𝒪_X)`;
* `hi_unit_one_le_two`: `h¹(𝒪_X) ≤ h⁰(Ω¹_X) = 2` (MMP's Hodge symmetry in degree one for
  surfaces, with `Ω¹_X ≅ 𝒪_X²`).

So `ChiStructureZero` is exactly the lower bound `h¹(𝒪_X) ≥ 2` (`H1StructureTwo`,
`chiStructureZero_iff`): the other half of Hodge symmetry in degree one,
`h¹(𝒪_X) ≥ h⁰(Ω¹_X)`, proved in `HodgeSymmetry.lean` from MMP's degree-one Hodge decomposition.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.SheafOfModules.Invertible

namespace AbelianPetri

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- `h⁰(𝒪_X) = 1`. -/
theorem hi_unit_zero : hi X (structureModule X.left) 0 = 1 :=
  (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections ℂ X.hom).trans
    (finrank_globalSections_eq_one ℂ X.hom)

/-- `𝒪_X^{-1} ≅ 𝒪_X`. -/
noncomputable def invUnitIso :
    letI : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
        (structureModule X.left) :=
      (Stacks.SheafOfModules.isInvertible_unit X.left.sheaf.obj
        X.left.ringCatSheaf.property).toAlgebraicGeometry
    invL X (structureModule X.left) ≅ structureModule X.left :=
  letI : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
      (structureModule X.left) :=
    Stacks.SheafOfModules.isInvertible_unit X.left.sheaf.obj X.left.ringCatSheaf.property
  (tensorProductLeftUnitor X.left.presheaf X.left.ringCatSheaf.2 _).symm ≪≫
    tensorProductBraiding X.left.presheaf X.left.ringCatSheaf.2 _ _ ≪≫
    tensorPowerSuccIso X.left.presheaf X.left.ringCatSheaf.2 (structureModule X.left) (-1) ≪≫
    tensorPowerReindex X.left.presheaf X.left.ringCatSheaf.2 (structureModule X.left)
      (by norm_num : (-1 : ℤ) + 1 = 0)

section Serre

variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L) (hdim : topologicalKrullDim X.left = 2)

include hamp hdim in
/-- Serre duality for `𝒪_X`: `h^i(𝒪_X) = h^{2-i}(𝒪_X)` for `i ≤ 2`, and `0` for `i ≥ 3`. -/
theorem hi_unit_duality (i : ℕ) :
    hi X (structureModule X.left) i =
      if i ≤ 2 then hi X (structureModule X.left) (2 - i) else 0 := by
  have := isProjectiveVariety X L hamp
  have := smoothOfRelativeDimension_two X hdim
  let : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
      (structureModule X.left) :=
    Stacks.SheafOfModules.isInvertible_unit X.left.sheaf.obj X.left.ringCatSheaf.property
  let : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
      (structureModule X.left) :=
    (Stacks.SheafOfModules.isInvertible_unit X.left.sheaf.obj
      X.left.ringCatSheaf.property).toAlgebraicGeometry
  have S := Faltings.finrank_cohomologyOverField_eq_finrank_cohomologyOverField_canonical_twist
    ℂ X.hom (structureModule X.left) i
  rw [ite_eq_left (by omega), Int.toNat_natCast] at S
  change hi X _ i = _
  unfold hi
  rw [S]
  obtain ⟨eK⟩ := canonical_iso_unit X hdim
  let e : twistedSheaf (Scheme.Modules.exteriorPower X.hom.relativeDifferentials 2)
      (fun _ : Fin 1 => structureModule X.left) (fun _ => -1) ≅ structureModule X.left :=
    tensorProductIso X.left.presheaf X.left.ringCatSheaf.2 eK (Iso.refl _) ≪≫
      tensorProductLeftUnitor X.left.presheaf X.left.ringCatSheaf.2 _ ≪≫ invUnitIso X
  split_ifs with h1 h2 h2
  · rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom e,
      show (2 - (i : ℤ)).toNat = 2 - i by omega]
  · omega
  · omega
  · rfl

include hamp hdim in
/-- `h²(𝒪_X) = h⁰(K_X) = 1`. -/
theorem hi_unit_two : hi X (structureModule X.left) 2 = 1 := by
  rw [hi_unit_duality X L hamp hdim 2, ite_eq_left le_rfl]
  exact hi_unit_zero X

include hamp hdim in
/-- **`χ(𝒪_X) = 2 - h¹(𝒪_X)`.** -/
theorem chi_unit_eq :
    chi X (structureModule X.left) = 2 - hi X (structureModule X.left) 1 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hU := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have h := eulerCharacteristic_eq_of_finrank_eq_zero' ℂ X.hom (structureModule X.left)
    (fun n hn => by
      have := hi_unit_duality X L hamp hdim n
      rw [ite_eq_right (by omega)] at this
      exact this)
  change chi X _ = _ at h
  rw [h]
  change (hi X _ 0 : ℤ) - hi X _ 1 + hi X _ 2 = _
  rw [hi_unit_zero X, hi_unit_two X L hamp hdim]
  ring

end Serre

/-- `h^i(𝒪_X^m) = m · h^i(𝒪_X)`. -/
theorem hi_trivialSheaf (m i : ℕ) :
    hi X (trivialSheaf X.left m) i = m * hi X (structureModule X.left) i := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hfin : ∀ k, FiniteDimensional ℂ (cohomologyOverField ℂ X.hom (trivialSheaf X.left k) i) :=
    fun k => by
      have := trivialSheaf_isCoherent X.left k
      exact finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom _ i
  have hU : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom (structureModule X.left) i) := by
    have := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
    exact finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom _ i
  induction m with
  | zero =>
    have hZ := isZero_trivialSheaf_zero X.left
    obtain ⟨e⟩ := nonempty_cohomologyOverField_biprod_linearEquiv ℂ X.hom
      (trivialSheaf X.left 0) (trivialSheaf X.left 0) i
    have h1 := finrank_cohomologyOverField_eq_of_iso ℂ X.hom
      (hZ.iso ((biprod_isZero_iff _ _).2 ⟨hZ, hZ⟩) : trivialSheaf X.left 0 ≅ _ ⊞ _) i
    have h2 := e.finrank_eq
    rw [Module.finrank_prod] at h2
    unfold hi
    simp only [zero_mul]
    omega
  | succ k ih =>
    obtain ⟨e⟩ := nonempty_cohomologyOverField_biprod_linearEquiv ℂ X.hom
      (structureModule X.left) (trivialSheaf X.left k) i
    have h1 := finrank_cohomologyOverField_eq_of_iso ℂ X.hom (trivialSheafSuccIso X.left k) i
    have h2 := e.finrank_eq
    rw [Module.finrank_prod] at h2
    unfold hi at ih ⊢
    rw [h1, h2, ih]
    ring

/-- **`h¹(𝒪_X) ≥ 2`** (in fact `= 2 = dim X`): the named statement `ChiStructureZero` is reduced
to. -/
def H1StructureTwo : Prop := 2 ≤ hi X (structureModule X.left) 1

section Hodge

variable (hdim : topologicalKrullDim X.left = 2)

include hdim in
/-- `h⁰(Ω¹_X) = 2`: `Ω¹_X ≅ 𝒪_X²`. -/
theorem h0_differentials :
    Module.finrank ℂ (cohomologyOverField ℂ X.hom X.hom.relativeDifferentials 0) = 2 := by
  obtain ⟨I, ⟨e⟩⟩ := @GroupSchemeDifferentials.exists_free_iso_relativeDifferentials_of_field ℂ _
    X.left X.hom ‹GrpObj X›
  obtain ⟨_, hc⟩ := card_differentials_index X hdim I e
  let e' := e ≪≫ Stacks.SheafOfModules.freeIsoOfEquiv (Fintype.equivFinOfCardEq hc)
  rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom e']
  have h := hi_trivialSheaf X 2 0
  rw [hi_unit_zero X] at h
  exact h

variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)

include hamp hdim in
/-- **`h¹(𝒪_X) ≤ 2`**: Hodge symmetry in degree one, `h¹(𝒪_X) ≤ h⁰(Ω¹_X)` (MMP). -/
theorem hi_unit_one_le_two : hi X (structureModule X.left) 1 ≤ 2 := by
  let _ : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  have : IsProjectiveVariety ℂ (X.left ↘ Spec (.of ℂ)) := isProjectiveVariety X L hamp
  have : SmoothOfRelativeDimension 2 (X.left ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_two X hdim
  have h := MMP.Analytic.finrank_cohomologyOverField_unit_one_le_of_surface (X := X.left)
    (n := 2) rfl
  exact h.trans (h0_differentials X hdim).le

include hamp hdim in
/-- **`χ(𝒪_X) ≥ 0`.** -/
theorem chi_unit_nonneg : 0 ≤ chi X (structureModule X.left) := by
  rw [chi_unit_eq X L hamp hdim]
  have := hi_unit_one_le_two X hdim L hamp
  omega

include hamp hdim in
/-- **`ChiStructureZero` is `h¹(𝒪_X) ≥ 2`**, the half of Hodge symmetry in degree one the
libraries do not have (`h¹(𝒪_X) ≥ h⁰(Ω¹_X)`). -/
theorem chiStructureZero_iff : ChiStructureZero X ↔ H1StructureTwo X := by
  unfold ChiStructureZero H1StructureTwo
  change chi X (structureModule X.left) = 0 ↔ _
  rw [chi_unit_eq X L hamp hdim]
  have := hi_unit_one_le_two X hdim L hamp
  omega

end Hodge

end AbelianPetri
