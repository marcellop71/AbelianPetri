/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Plan
import AbelianPetri.Spectral.Theta.Translate

/-!
# M5, inputs (2a), (3a), (3b): translation

## Proved here

* `chartTrans a f`: `t_a × 𝟙` on the chart `X × Spec B`; `chartTrans_toFam₀`
  (`toFam₀ ≫ t_a × 𝟙 = chartTrans ≫ toFam₀`), `chartTrans_chartY`, `fibre_chartTrans`.
* `chartQuotTransIso`: the eigen-quotient of `t_a^* (G, Y)` is `chartTrans^*` of that of
  `(G, Y)` (`EigenQuotient.compIso`, `congrIso`, `baseChangeIso`).
* `translateInvertible : TranslateInvertible X` (2a) — invertibility passes to `chartTrans^*`.
* `translateFibre : TranslateFibre X` (3a).
* `picZeroTranslate : PicZeroTranslate X` (3b), from
  `Theta.schemePullbackClass_translate_of_mem_picZero`.

## Not proved here

The other inputs of `ReconstructM5Plan` ((2b), (3c), (3d), `NormalisationAt`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial EigenQuotient
open PencilEndRestrict ProductSigma DoubleCover

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] (a : unitOver ⟶ X) (f : Polynomial ℂ)

/-- `t_a × 𝟙` on the chart `X × Spec B`. -/
def chartTrans : prodChart₀ X f ⟶ prodChart₀ X f :=
  pullback.lift (pullback.fst _ _ ≫ (translate X a).left) (pullback.snd _ _)
    (by rw [Category.assoc, translate_hom, pullback.condition])

theorem chartTrans_toFam₀ :
    toFam₀ X (f := f) ≫ (transPost a).ψ = chartTrans a f ≫ toFam₀ X (f := f) := by
  apply pullback.hom_ext
  · simp only [transPost, chartTrans, toFam₀, Category.assoc, pullback.lift_fst, baseMap_fst,
      baseMap_fst_assoc]
  · simp only [transPost, chartTrans, toFam₀, Category.assoc, pullback.lift_snd, baseMap_snd,
      pullback.lift_snd_assoc]

theorem chartTrans_chartY : (chartTrans a f).appTop.hom (chartY X f) = chartY X f := by
  rw [chartY, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, chartTrans, pullback.lift_snd]

/-- The eigen-quotient of the translate is the pull-back along `chartTrans` of the
eigen-quotient. -/
def chartQuotTransIso (G : (fam X).Modules) (Y : G ⟶ G) :
    chartQuot X f ((Scheme.Modules.pullback (transPost a).ψ).obj G)
        ((Scheme.Modules.pullback (transPost a).ψ).map Y) ≅
      (Scheme.Modules.pullback (chartTrans a f)).obj (chartQuot X f G Y) :=
  (compIso (chartY X f) (toFam₀ X (f := f)) (transPost a).ψ G Y).symm ≪≫
    congrIso (chartTrans_toFam₀ a f) (chartTrans_chartY a f).symm G Y ≪≫
    (baseChangeIso (toFam₀ X (f := f)) (chartY X f) (chartTrans a f) G Y).symm

theorem fibre_chartTrans (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) :
    (lift (𝟙 X) (toUnit X ≫ τ)).left ≫ chartTrans a f =
      (translate X a).left ≫ (lift (𝟙 X) (toUnit X ≫ τ)).left := by
  rw [SeesawReduced.lift_left_eq_fibre]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, chartTrans, pullback.lift_fst, ← Category.assoc]
    erw [SeesawReduced.fibre_fst]
    rw [Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, chartTrans, pullback.lift_snd]
    erw [SeesawReduced.fibre_snd]
    rw [← Category.assoc, translate_hom]

variable (X) in
/-- **(2a)** Invertibility of the eigen-quotients passes to the translate. -/
theorem translateInvertible : TranslateInvertible X := by
  intro C a f f₁ ⟨h₀, h₁⟩
  refine ⟨?_, ?_⟩
  · have h : Stacks.SheafOfModules.IsInvertible (prodChart₀ X f).presheaf
        (structureSheafRing (prodChart₀ X f).toRingedSpace).property (chartQuot X f C.G₀ C.Y₀) :=
      h₀
    have h' := Stacks.Modules.isInvertible_pullback (chartTrans a f) (chartQuot X f C.G₀ C.Y₀)
    exact Stacks.SheafOfModules.isInvertible_of_iso _ _ (chartQuotTransIso a f C.G₀ C.Y₀).symm
  · have h : Stacks.SheafOfModules.IsInvertible (prodChart₀ X f₁).presheaf
        (structureSheafRing (prodChart₀ X f₁).toRingedSpace).property
        (chartQuot X f₁ C.G₁ C.Y₁) := h₁
    have h' := Stacks.Modules.isInvertible_pullback (chartTrans a f₁) (chartQuot X f₁ C.G₁ C.Y₁)
    exact Stacks.SheafOfModules.isInvertible_of_iso _ _ (chartQuotTransIso a f₁ C.G₁ C.Y₁).symm

variable (X) in
/-- **(3a)** The fibre of the eigen-quotient of the translate is the translate of the fibre. -/
theorem translateFibre : TranslateFibre X := by
  intro a f G Y τ
  exact ⟨(Scheme.Modules.pullback (lift (𝟙 X) (toUnit X ≫ τ)).left).mapIso
      (chartQuotTransIso a f G Y) ≪≫
    ((Scheme.Modules.pullbackComp _ _).app _) ≪≫
    eqToIso (by rw [fibre_chartTrans]) ≪≫
    ((Scheme.Modules.pullbackComp _ _).app _).symm⟩

section PicZero

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

variable (X) in
/-- **(3b) The Pic⁰ bridge**: `t_a^* P ≅ P` for `[P] ∈ Pic⁰(X)`. -/
theorem picZeroTranslate [IsAbelianVariety ℂ X] : PicZeroTranslate X := by
  intro a P _ hP
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X a).left).obj P) := isInvertible_pullbackObj _ P
  refine KernelsDet.nonempty_iso_of_cls_eq ?_
  rw [← schemePullbackClass_cls]
  exact Theta.schemePullbackClass_translate_of_mem_picZero hP a

end PicZero

end AbelianPetri.Spectral.Reconstruct
