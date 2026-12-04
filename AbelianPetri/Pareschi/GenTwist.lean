/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.TorPart

/-!
# `PullbackTwist`, generally: `h^*(a·) = (ν⁻¹ ≫ h^*a)·` through the comparison of Tag 01CD

For any morphism of schemes `h : Z → W`, modules `M`, `L` on `W` and `a : 𝒪_W → L`:
`h^*((ρ_M)⁻¹ ≫ M ◁ a) ≫ c = (ρ_{h^*M})⁻¹ ≫ h^*M ◁ (ν⁻¹ ≫ h^*a)`, `ν : h^*𝒪_W ≅ 𝒪_Z`.
This is Stacks' `PullbackSectionMul.pullbackTensorComparison_mulSection`, written in the strict
monoidal structure, carried to `sheafTensorMonoidal` by the two bridges
`tensorProductRightUnitor_eq` and `sheafifyWhiskerLeft_eq_whiskerLeft` (each crossing in a term).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance gtModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace GenTwist

open TorPart

variable {Z W : Scheme.{0}} (h : Z ⟶ W)

/-- `ν : h^*𝒪_W → 𝒪_Z` (Stacks' structure-sheaf comparison). -/
noncomputable def nu : (Scheme.Modules.pullback h).obj (𝟙_ W.Modules) ⟶ 𝟙_ Z.Modules :=
  Stacks.PullbackTensorCoherence.pullbackUnitComparison h.toLRSHom.toShHom

instance : IsIso (nu h) :=
  Stacks.PullbackTensorCoherence.isIso_pullbackUnitComparison h.toLRSHom.toShHom

/-- The strict structure on `X.Modules`. -/
noncomputable abbrev strict (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Stacks.AlgebraicGeometry.PullbackSectionMul.schemeTensorStrict X

theorem rightUnitor_inv_eq (X : Scheme.{0}) (M : X.Modules) :
    (ρ_ M).inv = (@MonoidalCategoryStruct.rightUnitor _ _ (strict X).toMonoidalCategoryStruct
        M).inv :=
  congrArg Iso.inv (Stacks.AlgebraicGeometry.PullbackSectionMul.tensorProductRightUnitor_eq X M)

theorem whiskerLeft_eq (X : Scheme.{0}) (M : X.Modules) {N N' : X.Modules} (g : N ⟶ N') :
    M ◁ g = @MonoidalCategoryStruct.whiskerLeft _ _ (strict X).toMonoidalCategoryStruct M _ _ g :=
  Stacks.AlgebraicGeometry.PullbackSectionMul.sheafifyWhiskerLeft_eq_whiskerLeft _ _ M g

theorem tw_eq (X : Scheme.{0}) (M L : X.Modules) (a : 𝟙_ X.Modules ⟶ L) :
    (ρ_ M).inv ≫ M ◁ a =
      (@MonoidalCategoryStruct.rightUnitor _ _ (strict X).toMonoidalCategoryStruct M).inv ≫
        @MonoidalCategoryStruct.whiskerLeft _ _ (strict X).toMonoidalCategoryStruct M _ _ a :=
  congrArg₂ (· ≫ ·) (rightUnitor_inv_eq X M) (whiskerLeft_eq X M a)

/-- **`PullbackTwist`, general.** -/
theorem pullback_tw (M L : W.Modules) (a : 𝟙_ W.Modules ⟶ L) :
    (Scheme.Modules.pullback h).map ((ρ_ M).inv ≫ M ◁ a) ≫ (pbTensor h M L).hom =
      (ρ_ _).inv ≫ _ ◁ (inv (nu h) ≫ (Scheme.Modules.pullback h).map a) := by
  have key := Stacks.AlgebraicGeometry.PullbackSectionMul.pullbackTensorComparison_mulSection
    h.toLRSHom.toShHom M L a
  refine (congrArg (fun φ => (Scheme.Modules.pullback h).map φ ≫ (pbTensor h M L).hom)
    (tw_eq W M L a)).trans ?_
  refine key.trans ?_
  exact (tw_eq Z _ _ _).symm

end GenTwist
end AbelianPetri
