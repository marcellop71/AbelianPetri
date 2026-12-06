/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5

/-!
# M5, input (1): `Y₀² = f` and `Y₁² = f₁` for the translate, the twist and the fold

The squares `hY`, `hY'`, `hY₁`, `hY₁'` of `Reconstruct.nonempty_configIso_of_charts` for the M5
pair `C = translateConfig a (Config.ofPencil …)`,
`C' = twistConfig (refConfig (Config.ofPencil …) a₀ N₀) c`.

## Proved here

* `translateConfig_Y₁_sq`, `twistConfig_Y₁_sq`, `foldConfig_Y₁`, `refConfig_Y₁_sq`: `Y₁² = f₁`
  passes to the translate, the twist, the fold and the reference (as `ReconstructTwist` does for
  `Y₀`).
* `translate_ofPencil_sq`: both squares for the translated pencil, in the form
  `globalSmulCenter (fam X) (polyFn X f)` that `nonempty_configIso_of_charts` takes.
* `twist_refConfig_ofPencil_sq`: both squares for the twisted reference, same form.

## Not proved here

Nothing else of M5: invertibility, fibres, normalisations and the overlap are in
`ReconstructM5Plan` (as hypotheses) and the other `ReconstructM5*` files.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial PencilEndRestrict

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

section General

variable {X : Over (Spec (.of ℂ))}

/-- `Y₁² = f₁` passes to the translate. -/
theorem translateConfig_Y₁_sq [GrpObj X] (a : unitOver ⟶ X) (C : Config X)
    (f₁ : Polynomial ℂ) (h : C.Y₁ ≫ C.Y₁ = f₁ • 𝟙 C.G₁) :
    (translateConfig a C).Y₁ ≫ (translateConfig a C).Y₁ = f₁ • 𝟙 _ := by
  change (Scheme.Modules.pullback (transPost a).ψ).map C.Y₁ ≫
    (Scheme.Modules.pullback (transPost a).ψ).map C.Y₁ = _
  rw [← Functor.map_comp, h, PencilEndFibre.pullback_map_smul (famA X) (famA X) (transPost a).ψ
    (RingHom.id _) (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]; exact
      pullback.lift_snd _ _ _), CategoryTheory.Functor.map_id]
  rfl

/-- `Y₁² = f₁` passes to the twist. -/
theorem twistConfig_Y₁_sq (C : Config X) (c : Fin (dim C.m) → ℂ) (f₁ : Polynomial ℂ)
    (h : C.Y₁ ≫ C.Y₁ = f₁ • 𝟙 C.G₁) :
    (twistConfig C c).Y₁ ≫ (twistConfig C c).Y₁ = f₁ • 𝟙 _ :=
  twEnd_sq _ _ f₁ h

theorem foldConfig_Y₁ (C : Config X) (k : ℤ) : (foldConfig C k).Y₁ = C.Y₁ := rfl

/-- `Y₁² = f₁` for the reference, from `Y₁² = f₁` for `P`. -/
theorem refConfig_Y₁_sq [GrpObj X] (P : Config X) (a : unitOver ⟶ X)
    (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (f₁ : Polynomial ℂ)
    (h : P.Y₁ ≫ P.Y₁ = f₁ • 𝟙 P.G₁) :
    (refConfig P a N).Y₁ ≫ (refConfig P a N).Y₁ = f₁ • 𝟙 _ :=
  twistConfig_Y₁_sq _ _ f₁ (translateConfig_Y₁_sq a P f₁ h)

end General

section Pencil

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] [GrpObj X] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (hQ : Q.IsFiniteType)
  (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
  [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
  (hft : (kernel (pencilFamily φ q)).IsFiniteType)
  (y₀ : End (kernel (pencilFamily φ q))) (y₁ : End (kernel (pencilFamilyInfty φ q))) (m : ℕ)
  (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
        (endLin (R := Polynomial ℂ) _ y₁) ≫ (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
        (endLin (R := Polynomial ℂ) _ y₀))
  (f f₁ : Polynomial ℂ) (hf : y₀ * y₀ = f • (1 : End _)) (hf₁ : y₁ * y₁ = f₁ • (1 : End _))

include hf hf₁ in
/-- **(1) for the translated pencil**: `Y₀² = f`, `Y₁² = f₁` for
`translateConfig a (Config.ofPencil … (endLin _ y₀) (endLin _ y₁) …)`, as multiplication by
`polyFn X f`, `polyFn X f₁`. -/
theorem translate_ofPencil_sq (a : unitOver ⟶ X) :
    (translateConfig a (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft)).Y₀ ≫
      (translateConfig a (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft)).Y₀ =
      (globalSmulCenter (fam X) (polyFn X f)).app _ ∧
    (translateConfig a (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft)).Y₁ ≫
      (translateConfig a (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft)).Y₁ =
      (globalSmulCenter (fam X) (polyFn X f₁)).app _ := by
  refine ⟨?_, ?_⟩
  · rw [translateConfig_Y₀_sq a _ f (ofPencil_Y₀_sq φ q hQ h h' hft y₀ _ m rel f hf),
      smul_id_eq_globalSmulCenter]
  · rw [translateConfig_Y₁_sq a _ f₁ (ofPencil_Y₁_sq φ q hQ h h' hft _ y₁ m rel f₁ hf₁),
      smul_id_eq_globalSmulCenter]

include hf hf₁ in
/-- **(1) for the twisted reference**: `Y₀² = f`, `Y₁² = f₁` for
`twistConfig (refConfig (Config.ofPencil …) a₀ N₀) c`, as multiplication by `polyFn X f`,
`polyFn X f₁`. -/
theorem twist_refConfig_ofPencil_sq (a₀ : unitOver ⟶ X) (N₀ : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (c : Fin (dim (refConfig (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft) a₀ N₀).m) → ℂ) :
    (twistConfig (refConfig (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft) a₀ N₀) c).Y₀ ≫
      (twistConfig (refConfig (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft) a₀ N₀) c).Y₀ =
      (globalSmulCenter (fam X) (polyFn X f)).app _ ∧
    (twistConfig (refConfig (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft) a₀ N₀) c).Y₁ ≫
      (twistConfig (refConfig (Config.ofPencil φ q hQ h h' (endLin (R := Polynomial ℂ) _ y₀)
        (endLin (R := Polynomial ℂ) _ y₁) m rel hft) a₀ N₀) c).Y₁ =
      (globalSmulCenter (fam X) (polyFn X f₁)).app _ := by
  refine ⟨?_, ?_⟩
  · rw [twistConfig_Y₀_sq _ c f (refConfig_Y₀_sq _ a₀ N₀ f
      (ofPencil_Y₀_sq φ q hQ h h' hft y₀ _ m rel f hf)), smul_id_eq_globalSmulCenter]
  · rw [twistConfig_Y₁_sq _ c f₁ (refConfig_Y₁_sq _ a₀ N₀ f₁
      (ofPencil_Y₁_sq φ q hQ h h' hft _ y₁ m rel f₁ hf₁)), smul_id_eq_globalSmulCenter]

end Pencil

end AbelianPetri.Spectral.Reconstruct
