/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Split
import AbelianPetri.Pareschi.NuNat

/-!
# Plumbing for the split, I: maps from `𝒪` and `𝒪^h` lift along a map onto on `H⁰`
-/

open AlgebraicGeometry AlgebraicGeometry.CurveDuality CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
namespace Plumb

/-- **Maps from `𝒪` lift along a map onto on `H⁰`.** -/
theorem exists_lift_unit {Z : Scheme.{0}} (g : Z ⟶ Spec (.of ℂ)) {M Q : Z.Modules}
    (p : M ⟶ Q) (hp : Function.Surjective (cohomologyOverFieldMap ℂ g p 0).hom)
    (ψ : (SheafOfModules.unit Z.ringCatSheaf) ⟶ Q) :
    ∃ φ : (SheafOfModules.unit Z.ringCatSheaf) ⟶ M, φ ≫ p = ψ := by
  letI : Linear ℂ Z.Modules := modulesLinear ℂ (Over.mk g)
  obtain ⟨a, ha⟩ := hp (unitHomCohomologyZeroLinearEquiv ℂ g Q ψ)
  refine ⟨(unitHomCohomologyZeroLinearEquiv ℂ g M).symm a,
    (NuNat.unitHom_symm_naturality g p a).symm.trans ?_⟩
  rw [ha]
  exact (unitHomCohomologyZeroLinearEquiv ℂ g Q).symm_apply_apply ψ

/-- **Maps from `𝒪^I` lift along a map onto on `H⁰`.** -/
theorem exists_lift_free {Z : Scheme.{0}} (g : Z ⟶ Spec (.of ℂ)) {M Q : Z.Modules}
    (p : M ⟶ Q) (hp : Function.Surjective (cohomologyOverFieldMap ℂ g p 0).hom) {I : Type}
    (ψ : (SheafOfModules.free (R := Z.ringCatSheaf) I) ⟶ Q) :
    ∃ φ : (SheafOfModules.free (R := Z.ringCatSheaf) I) ⟶ M, φ ≫ p = ψ := by
  choose φ hφ using fun i => exists_lift_unit g p hp (SheafOfModules.ιFree i ≫ ψ)
  refine ⟨M.freeHomEquiv.symm (fun i => M.unitHomEquiv (φ i)), ?_⟩
  apply Q.freeHomEquiv.injective
  funext i
  apply Q.unitHomEquiv.symm.injective
  have h1 := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
    (M.freeHomEquiv.symm (fun i => M.unitHomEquiv (φ i)) ≫ p) i
  have h2 := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply ψ i
  have h3 := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
    (M.freeHomEquiv.symm (fun i => M.unitHomEquiv (φ i))) i
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h3
  rw [h1, h2]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [← h3]
  exact hφ i

end Plumb
end AbelianPetri
