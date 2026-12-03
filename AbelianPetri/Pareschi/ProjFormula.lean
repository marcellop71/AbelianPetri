/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Deform
import StacksFrontier.AlgebraicGeometry.ProjectionFormulaInvertible.Basic

/-!
# The projection formula for an invertible module, at `Deform.projMap`

`projMap h L B : h_*B ⊗ L → h_*(B ⊗ h^*L)` is Stacks'
`Stacks.ProjectionFormula.projectionFormulaMap' h B L` (`projMap_eq`), an isomorphism for an
invertible `L` (`Stacks.ProjectionFormula.isIso_projectionFormulaMap`, Stacks 0FZE/01CD/0B8L).
Any morphism of schemes `h`, any `B`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance pfModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace ProjFormula

open TorPart Deform

variable {Z W : Scheme.{0}} (h : Z ⟶ W) (L : W.Modules)

theorem uncurry_right {M N : W.Modules} (k : M ⟶ N) (B : W.Modules) :
    ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨W.toRingedSpace.presheaf, W.toRingedSpace.IsSheaf⟩)).map
        (((k, 𝟙 B)) : ((M, B) : W.Modules × W.Modules) ⟶ ((N, B) : W.Modules × W.Modules))) =
      k ▷ B :=
  Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ k (𝟙 B)

/-- **`projMap` is Stacks' projection-formula map.** -/
theorem projMap_eq (B : Z.Modules) :
    projMap h L B = Stacks.ProjectionFormula.projectionFormulaMap' h.toLRSHom.toShHom B L := by
  unfold projMap Stacks.ProjectionFormula.projectionFormulaMap' adjunctionTensorMap
  rw [← uncurry_right]
  rfl

/-- **The projection formula (Stacks 0FZE) for an invertible `L`:** `projMap h L B` is an
isomorphism, for every morphism of schemes `h` and every `B`. -/
theorem isIso_projMap
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property L]
    (B : Z.Modules) : IsIso (projMap h L B) := by
  haveI : Stacks.SheafOfModules.IsInvertible W.toRingedSpace.sheaf.obj
      (Stacks.RingedSpace.structureRingSheaf W.toRingedSpace).property L := hL
  rw [projMap_eq]
  exact Stacks.ProjectionFormula.isIso_projectionFormulaMap h.toLRSHom.toShHom B L

/-- The projection-formula isomorphism `h_*B ⊗ L ≅ h_*(B ⊗ h^*L)`. -/
noncomputable def projIso
    [AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property L]
    (B : Z.Modules) :
    (Scheme.Modules.pushforward h).obj B ⊗ L ≅
      (Scheme.Modules.pushforward h).obj (B ⊗ (Scheme.Modules.pullback h).obj L) :=
  haveI := isIso_projMap h L B
  asIso (projMap h L B)

theorem projIso_hom
    [AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property L]
    (B : Z.Modules) : (projIso h L B).hom = projMap h L B := rfl

end ProjFormula
end AbelianPetri
