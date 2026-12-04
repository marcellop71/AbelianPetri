/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.StructureChi
import Mordell.AlgebraicGeometry.Surface.SerreDuality
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.RegularDimensionTwo
import StacksFrontier.AlgebraicGeometry.ReflexiveStalkCriterion.Basic

/-!
# Serre duality for vector bundles on the abelian surface

For a finite locally free `F` on the abelian surface `X`, `h^i(F^∨) = h^{2-i}(F)`
(`finrank_dual_eq`): the perfect Serre pairing `H^{2-i}(ω_X ⊗ F^∨) × H^i(F) → ℂ` of the Stacks
library (`Stacks.Duality.serrePairing_isPerfPair`, Tag 0FVU for locally free sheaves) with
`ω_X ≅ ⋀² Ω_X ≅ 𝒪_X`. Hence `χ(F^∨) = χ(F)` (`chi_dual_eq`).

The dual of a coherent sheaf on `X` is a vector bundle (`isFiniteLocallyFree_dualSheaf`): it is
coherent and reflexive, and on a regular scheme of dimension two reflexive coherent sheaves are
locally free (Stacks 0B3N). In particular `E_{C,A}` is a vector bundle (`isFiniteLocallyFree_lmE`).
-/

open AlgebraicGeometry CategoryTheory Stacks.SheafOfModules.Invertible

namespace AbelianPetri

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L) (hdim : topologicalKrullDim X.left = 2)

include hamp hdim in
/-- **Serre duality for a vector bundle on the abelian surface**: for `F` finite locally free,
`h^i(F) = h^{2-i}(F^∨)` (both sides zero outside `0 ≤ i ≤ 2`). -/
theorem finrank_dual_eq (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) (i : ℤ) :
    (if 0 ≤ i then Module.finrank ℂ (cohomologyOverField ℂ X.hom F i.toNat) else 0) =
      if 0 ≤ 2 - i then
        Module.finrank ℂ (cohomologyOverField ℂ X.hom (Stacks.Duality.dualModule F) (2 - i).toNat)
      else 0 := by
  have := isProjectiveVariety X L hamp
  have := smoothOfRelativeDimension_two X hdim
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 2 X.hom
  have hequi : TopologicalSpace.Equidimensional X.left := by
    intro Z hZ W hW
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ hW
    rw [hZ, hW]
  have hP := Stacks.Duality.serrePairing_isPerfPair X.hom
    (isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field X.hom)) hequi 2
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 2 X.hom) F hF (2 - i) i
    (by push_cast; ring)
  have eω :=
    (Stacks.Duality.nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth
      X.hom 2).2.some
  obtain ⟨eK⟩ := canonical_iso_unit X hdim
  have eT : Stacks.Duality.dualModule F ≅
      Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule X.hom)
        (Stacks.Duality.dualModule F) :=
    (tensorProductLeftUnitor X.left.presheaf X.left.ringCatSheaf.property _).symm ≪≫
      tensorProductIso X.left.presheaf X.left.ringCatSheaf.property (eK.symm ≪≫ eω.symm)
        (Iso.refl _)
  rw [finrank_cohomologyOverField_eq_of_iso ℂ X.hom eT, ← Faltings.finrank_sheafCohomology_eq_ite,
    ← Faltings.finrank_sheafCohomology_eq_ite]
  exact ((LinearEquiv.ofBijective _ hP.bijective_left).finrank_eq.trans
    Subspace.dual_finrank_eq).symm

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `χ = h⁰ - h¹ + h²` when the cohomology vanishes from degree 3 on. -/
theorem chi_eq_of_hi_eq_zero (F : X.left.Modules) (h : ∀ n, 3 ≤ n → hi X F n = 0) :
    chi X F = (hi X F 0 : ℤ) - hi X F 1 + hi X F 2 := by
  unfold chi
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3)]
  · simp [Finset.sum_range_succ]
    ring
  · intro n hn
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hn ⊢
    by_contra hn'
    exact hn (by rw [h n (by omega)]; simp)

include hamp hdim in
/-- **`χ(F^∨) = χ(F)`** for a vector bundle `F` on the abelian surface. -/
theorem chi_dual_eq (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    chi X (Stacks.Duality.dualModule F) = chi X F := by
  have S := finrank_dual_eq X L hamp hdim F hF
  have S' : ∀ i : ℕ, i ≤ 2 → hi X F i = hi X (Stacks.Duality.dualModule F) (2 - i) := by
    intro i hi'
    have h := S i
    rw [ite_eq_left (by omega), ite_eq_left (by omega), Int.toNat_natCast,
      show (2 - (i : ℤ)).toNat = 2 - i by omega] at h
    exact h
  rw [chi_eq_of_hi_eq_zero X F, chi_eq_of_hi_eq_zero X]
  · rw [S' 0 (by norm_num), S' 1 (by norm_num), S' 2 (by norm_num)]
    ring
  · intro n hn
    have h := S (2 - n)
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (2 - (2 - (n : ℤ))).toNat = n
        by omega] at h
    exact h.symm
  · intro n hn
    have h := S n
    rw [ite_eq_left (by omega), ite_eq_right (by omega), Int.toNat_natCast] at h
    exact h

omit [GrpObj X] [IsAbelianVariety ℂ X] in
include hdim in
/-- **The dual of a coherent sheaf on a smooth surface is a vector bundle**: coherent and
reflexive, hence finite locally free (Stacks 0B3N). -/
theorem isFiniteLocallyFree_dualSheaf [Smooth X.hom] [IsIntegral X.left] (F : X.left.Modules)
    (hF : F.IsCoherent) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0}
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf F) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨hc, hr⟩ :=
    Stacks.AlgebraicGeometry.ReflexiveStalkCriterion.isCoherent_and_isReflexive_dualSheaf
      (fun G hG => @Stacks.AlgebraicGeometry.ReflexiveEquivalence.isCoherent_dualSheaf _ _ G hG)
      F hF
  exact (@isReflexive_iff_isFiniteLocallyFree_of_isRegular_of_dim_le_two X.left
    (isRegular_of_smooth_over_field X.hom) hdim.le _ hc).1 hr

include hdim in
/-- **`E_{C,A}` is a vector bundle**: it is the dual of the coherent `E^∨_{C,A}`. -/
theorem isFiniteLocallyFree_lmE {M : X.left.Modules} {h : ℕ} (s : Fin h → M.sections)
    (hc : (lmDual M s).IsCoherent) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lmE M s) :=
  have : Smooth X.hom := smooth_hom X
  isFiniteLocallyFree_dualSheaf X hdim (lmDual M s) hc

end AbelianPetri
