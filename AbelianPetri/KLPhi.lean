/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.BasePointsClosed
import AbelianPetri.PareschiExplicit
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.Cube.Main
/-!
# `K(L)` is the kernel of `φ_L`

`φ_L(a) = [t_a^*L] - [L]` (`KL.phi`) is additive by the theorem of the square (`phi_mul`, from the
cube relation), and `K(L)` is its kernel (`mem_kernelSet_iff`, `kernelSet_eq_ker`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory RingedSpaceModuleAdjunction
open scoped CategoryTheory.MonObj

namespace AbelianPetri.KL

open Stacks.SheafOfModules (pullbackPicardClass)

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [GrpObj X] in
/-- `L` invertible in the Stacks spelling. -/
theorem hInv : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatIsSheaf L :=
  inferInstance

/-- **`φ_L(a) = t_a^* L − L`** in `Pic X`. -/
noncomputable def phi (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :=
  pullbackPicardClass (translate X a).left L (hInv X L) -
    pullbackPicardClass (𝟙 X.left) L (hInv X L)

/-- Membership in `K(L)` is the vanishing of `φ_L`. -/
theorem mem_kernelSet_iff (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    a ∈ kernelSet X L ↔ phi X L a = 0 := by
  rw [phi, sub_eq_zero]
  refine Iff.trans ?_ (X.left.picardClass_eq_iff _ _ _ _).symm
  have eid := (modulePullbackId X.left.toRingedSpace).app L
  have et := (Stacks.ProjectiveBundleQuotients.pullbackIso (translate X a).left).app L
  constructor
  · rintro ⟨e⟩
    exact ⟨et.symm ≪≫ e ≪≫ eid.symm⟩
  · rintro ⟨e⟩
    exact ⟨et ≪≫ e ≪≫ eid⟩

omit [GrpObj X] in
/-- The pullback along a morphism through a `ℂ`-point is trivial. -/
theorem pullbackPicardClass_comp_point_eq_zero {B : Over (Spec (.of ℂ))}
    (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (b : B ⟶ 𝟙_ (Over (Spec (.of ℂ)))) :
    pullbackPicardClass (b ≫ x).left L (hInv X L) = 0 := by
  have hx := Stacks.Groupoids.isInvertible_pullbackOver x L (hInv X L)
  have htriv : Stacks.SheafOfModules.IsTrivial (Spec (CommRingCat.of ℂ)).presheaf
      (Spec (CommRingCat.of ℂ)).ringCatIsSheaf (Stacks.Groupoids.pullbackOver x L) :=
    have := hx
    Stacks.PicardUFD.isTrivial_of_isInvertible_spec ℂ _
  refine (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _ _).mpr ?_
  exact ⟨(modulePullbackComp b.left.toLRSHom.toShHom x.left.toLRSHom.toShHom).app L ≪≫
    (modulePullback b.left.toLRSHom.toShHom).mapIso htriv.some ≪≫
    modulePullbackObjUnitIso b.left.toLRSHom.toShHom⟩

variable [IsAbelianVariety ℂ X]

/-- **Theorem of the square**: `φ_L(a b) = φ_L(a) + φ_L(b)`. -/
theorem phi_mul (a b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    phi X L (a * b) = phi X L a + phi X L b := by
  have h := Stacks.Groupoids.pullbackPicardClass_cubeRelation X
    (Stacks.Cube.hasTheoremOfTheCube (A := X)) L (hInv X L) (𝟙 X) (toUnit X ≫ a) (toUnit X ≫ b)
  rw [pullbackPicardClass_comp_point_eq_zero X L a, pullbackPicardClass_comp_point_eq_zero X L b,
    ← MonObj.comp_mul, pullbackPicardClass_comp_point_eq_zero X L (a * b), add_zero, add_zero,
    add_zero, _root_.mul_assoc, ← MonObj.comp_mul] at h
  have ht : ∀ c, translate X c = 𝟙 X * (toUnit X ≫ c) := fun _ => rfl
  simp only [phi, ht]
  rw [Over.id_left] at h
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at h
  rw [← h]
  abel

/-- `φ_L` as a homomorphism from the group of `ℂ`-points to `Pic X`. -/
noncomputable def phiHom : Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) →+
    Stacks.SheafOfModules.PicardGroup X.left.presheaf X.left.ringCatIsSheaf where
  toFun a := phi X L a.toMul
  map_zero' := by
    have := phi_mul X L 1 1
    rw [_root_.mul_one] at this
    simpa using this
  map_add' a b := phi_mul X L a.toMul b.toMul

/-- **`K(L) = ker φ_L`**, a subgroup of the `ℂ`-points. -/
theorem kernelSet_eq_ker :
    Additive.ofMul ⁻¹' (phiHom X L).ker = kernelSet X L := by
  ext a
  rw [mem_kernelSet_iff]
  rfl

end AbelianPetri.KL
