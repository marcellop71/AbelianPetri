/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5ZeroPlan

/-!
# `M5ZeroAt`, inputs `PullFold` and `PullComp`

Two of the inputs of `ReconstructM5ZeroPlan.m5ZeroAt_of_inputs`.

## Proved here

* `pullFold : PullFold X`: the pull-back of a configuration along a `PostMap` commutes with
  `foldConfig` (the scalar `T^k` is pulled back to itself, `PostMap.gmA`).
* `PostMap.comp`, `Config.Iso.pullComp`: pull-backs along two `PostMap`s compose
  (the gluing square is `SpecLocus.glue_cube`); `gPost_comp`, and `pullComp : PullComp X`.

## Not proved here

* The other inputs of the plan: `PtPull`, `PullTwist`, `PencilConst`, `MatTwist`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial FibreLine

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))}

/-! ### The fold -/

/-- **`pullConfig` commutes with `foldConfig`.** -/
def Config.Iso.pullFold (P : PostMap X) (C : Config X) (k : ℤ) :
    Config.Iso (pullConfig P (foldConfig C k)) (foldConfig (pullConfig P C) k) where
  e₀ := Iso.refl _
  e₁ := Iso.refl _
  hY₀ := by
    change (Scheme.Modules.pullback P.ψ).map C.Y₀ ≫ 𝟙 _ =
      𝟙 _ ≫ (Scheme.Modules.pullback P.ψ).map C.Y₀
    rw [Category.comp_id, Category.id_comp]
  hY₁ := by
    change (Scheme.Modules.pullback P.ψ).map C.Y₁ ≫ 𝟙 _ =
      𝟙 _ ≫ (Scheme.Modules.pullback P.ψ).map C.Y₁
    rw [Category.comp_id, Category.id_comp]
  hglue := by
    change ((squareIso P.zero C.G₀).hom ≫ (Scheme.Modules.pullback P.ψg).map
        (C.glue.hom ≫ ((T k : LaurentPolynomial ℂ) • 𝟙 _)) ≫ (squareIso P.inf C.G₁).inv) ≫
          (Scheme.Modules.pullback (chart X (T (-1)))).map (𝟙 _) =
      (Scheme.Modules.pullback (chart X (T 1))).map (𝟙 _) ≫
        (((squareIso P.zero C.G₀).hom ≫ (Scheme.Modules.pullback P.ψg).map C.glue.hom ≫
          (squareIso P.inf C.G₁).inv) ≫ ((T k : LaurentPolynomial ℂ) •
            𝟙 ((Scheme.Modules.pullback (chart X (T (-1)))).obj
              ((Scheme.Modules.pullback P.ψ).obj C.G₁))))
    rw [Functor.map_comp, PencilEndFibre.pullback_map_smul (famGmA X) (famGmA X) P.ψg _
      P.gmA', CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      RingHom.id_apply]

theorem pullFold : PullFold X := fun P C k => ⟨Config.Iso.pullFold P C k⟩

/-! ### Composition -/

/-- First `Q`, then `P`: the pull-back along `P` followed by the pull-back along `Q` is the
pull-back along `PostMap.comp P Q`. -/
def PostMap.comp (P Q : PostMap X) : PostMap X where
  ψ := Q.ψ ≫ P.ψ
  ψg := Q.ψg ≫ P.ψg
  zero := by rw [Category.assoc, P.zero, ← Category.assoc, Q.zero, Category.assoc]
  inf := by rw [Category.assoc, P.inf, ← Category.assoc, Q.inf, Category.assoc]
  gmA := by rw [Category.assoc, P.gmA, Q.gmA]

theorem pullbackCongr_hom_inv_app {A B : Scheme.{0}} {u v : A ⟶ B} (e : u = v) (K : B.Modules) :
    (Scheme.Modules.pullbackCongr e.symm).hom.app K =
      (Scheme.Modules.pullbackCongr e).inv.app K := by
  subst e
  rfl

theorem squareIso_symm_hom {W A B Y : Scheme.{0}} {j : W ⟶ A} {c : A ⟶ Y} {g : W ⟶ B}
    {l : B ⟶ Y} (h : j ≫ c = g ≫ l) (K : Y.Modules) :
    (squareIso h.symm K).hom = (squareIso h K).inv := by
  rw [← cancel_epi (squareIso h K).hom, Iso.hom_inv_id]
  simp only [squareIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [pullbackCongr_hom_inv_app h.symm, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  rfl

theorem hom_comp_eq_of_inv {𝒞 : Type*} [Category 𝒞] {A B A' B' : 𝒞} (L : A ≅ B) (R : A' ≅ B')
    (u : B ⟶ B') (v : A ⟶ A') (h : u ≫ R.inv = L.inv ≫ v) : L.hom ≫ u = v ≫ R.hom := by
  rw [← cancel_epi L.inv, Iso.inv_hom_id_assoc, ← Category.assoc, ← h, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Pull-backs compose.** -/
def Config.Iso.pullComp (P Q : PostMap X) (C : Config X) :
    Config.Iso (pullConfig Q (pullConfig P C)) (pullConfig (P.comp Q) C) where
  e₀ := comp2 Q.ψ P.ψ (k := (P.comp Q).ψ) rfl C.G₀
  e₁ := comp2 Q.ψ P.ψ (k := (P.comp Q).ψ) rfl C.G₁
  hY₀ := comp2_naturality Q.ψ P.ψ (k := (P.comp Q).ψ) rfl C.Y₀
  hY₁ := comp2_naturality Q.ψ P.ψ (k := (P.comp Q).ψ) rfl C.Y₁
  hglue := by
    have key := glue_cube (r := Q.ψg) (p := Q.ψ) (l := P.ψ) (lg := P.ψg) (l' := (P.comp Q).ψ)
      (lg' := (P.comp Q).ψg) Q.zero.symm Q.inf.symm
      P.zero P.inf rfl rfl (P.comp Q).zero (P.comp Q).inf C.glue.inv
    rw [squareIso_symm_hom Q.inf, squareIso_symm_hom Q.zero] at key
    have key' : (Scheme.Modules.pullback (chart X (T (-1)))).map
          (comp2 Q.ψ P.ψ (k := (P.comp Q).ψ) rfl C.G₁).hom ≫ ((squareIso (P.comp Q).inf C.G₁).hom ≫
            (Scheme.Modules.pullback (P.comp Q).ψg).map C.glue.inv ≫
              (squareIso (P.comp Q).zero C.G₀).inv) =
        ((squareIso Q.inf ((Scheme.Modules.pullback P.ψ).obj C.G₁)).hom ≫
          (Scheme.Modules.pullback Q.ψg).map ((squareIso P.inf C.G₁).hom ≫
            (Scheme.Modules.pullback P.ψg).map C.glue.inv ≫ (squareIso P.zero C.G₀).inv) ≫
          (squareIso Q.zero ((Scheme.Modules.pullback P.ψ).obj C.G₀)).inv) ≫
          (Scheme.Modules.pullback (chart X (T 1))).map
            (comp2 Q.ψ P.ψ (k := (P.comp Q).ψ) rfl C.G₀).hom := by
      simp only [Category.assoc]
      rw [← key, Iso.hom_inv_id_assoc]
    have hL : (pullConfig Q (pullConfig P C)).glue.inv =
        (squareIso Q.inf ((Scheme.Modules.pullback P.ψ).obj C.G₁)).hom ≫
          (Scheme.Modules.pullback Q.ψg).map ((squareIso P.inf C.G₁).hom ≫
            (Scheme.Modules.pullback P.ψg).map C.glue.inv ≫ (squareIso P.zero C.G₀).inv) ≫
          (squareIso Q.zero ((Scheme.Modules.pullback P.ψ).obj C.G₀)).inv := by
      simp only [pullConfig, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]
    have hR : (pullConfig (P.comp Q) C).glue.inv =
        (squareIso (P.comp Q).inf C.G₁).hom ≫
          (Scheme.Modules.pullback (P.comp Q).ψg).map C.glue.inv ≫
            (squareIso (P.comp Q).zero C.G₀).inv := by
      simp only [pullConfig, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]
    refine hom_comp_eq_of_inv (pullConfig Q (pullConfig P C)).glue
      (pullConfig (P.comp Q) C).glue _ _ ?_
    rw [hL, hR]
    exact key'

theorem gPost_comp (g g' : X ⟶ X) : gPost (g' ≫ g) = PostMap.comp (gPost g) (gPost g') := by
  have h1 : (gPost (g' ≫ g)).ψ = (PostMap.comp (gPost g) (gPost g')).ψ := by
    apply pullback.hom_ext
    · simp [gPost, PostMap.comp]
    · simp [gPost, PostMap.comp]
  have h2 : (gPost (g' ≫ g)).ψg = (PostMap.comp (gPost g) (gPost g')).ψg := by
    apply pullback.hom_ext
    · simp [gPost, PostMap.comp]
    · simp [gPost, PostMap.comp]
  generalize gPost (g' ≫ g) = A at h1 h2
  generalize PostMap.comp (gPost g) (gPost g') = B at h1 h2
  cases A
  cases B
  subst h1 h2
  rfl

theorem pullComp : PullComp X := fun g g' C => by
  rw [gPost_comp]
  exact ⟨Config.Iso.pullComp (gPost g) (gPost g') C⟩

end AbelianPetri.Spectral.Reconstruct
