/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.GenTwist
import AbelianPetri.Pareschi.EpsPush
import AbelianPetri.Pareschi.Deform

/-!
# `t = -ε s'` on `Pε = pr_* ι_* A_ε`

General pieces (any scheme): `whiskerLeft_add`, `whiskerLeft_globalSmul`,
`pushforward_globalSmul`, `bridge` (the pullback of `a : 𝒪 → L` read on `1` is
`pullbackGlobalSections` of `a(1)`), `tw_push_zero'` (B2 for a section with a given value).
Then, on `X[ε]`, `t + εs'` kills `ι_* A_ε` (B2), and pushing forward along `pr` through
`projMap` gives `t· = -(q ≫ s'· ≫ m ▷ L)` on `Pε`, given that `projMap pr L` is mono
(`ProjMapMono`, the projection formula for an invertible `L`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance erModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance erModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace EpsRel

open TorPart Deform GenTwist

section General

variable {Y : Scheme.{0}}

theorem uncurry_left (B : Y.Modules) {M N : Y.Modules} (k : M ⟶ N) :
    ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩)).map
        (((𝟙 B, k)) : ((B, M) : Y.Modules × Y.Modules) ⟶ ((B, N) : Y.Modules × Y.Modules))) =
      B ◁ k :=
  Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 B) k

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.sheafTensor
  PresheafOfModules.tensorObj TopCat.Presheaf.IsSheaf in
/-- (Stacks' `OnSpace.tensorSheafMap_add_right`, in an unbuilt module; same proof.) -/
theorem whiskerLeft_add (B : Y.Modules) {M N : Y.Modules} (f g : M ⟶ N) :
    B ◁ (f + g) = B ◁ f + B ◁ g := by
  rw [← uncurry_left, ← uncurry_left, ← uncurry_left]
  refine (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 B) (f + g)).trans
    (Eq.trans ?_ (congrArg₂ (· + ·)
      (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 B) f).symm
      (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 B) g).symm))
  rw [show (f + g).val = f.val + g.val from rfl]
  erw [PresheafOfModules.tensorHom_add_right]
  apply CategoryTheory.Functor.map_add

theorem globalSmulCenter_app (c : Γ(Y, ⊤)) (M : Y.Modules) :
    (Stacks.RegularSequence.globalSmulCenter Y c).app M = globalSmul c M := by
  ext U x
  rw [globalSmul_app]
  rfl

theorem whiskerLeft_globalSmul (B L : Y.Modules) (c : Γ(Y, ⊤)) :
    B ◁ globalSmul c L = globalSmul c (B ⊗ L) := by
  rw [← globalSmulCenter_app, ← globalSmulCenter_app, ← uncurry_left]
  exact AlgebraicGeometry.tensorSheafMap_globalSmulCenter_right Y c B L

theorem pushforward_globalSmul {Z : Scheme.{0}} (i : Z ⟶ Y) (c : Γ(Y, ⊤)) (A : Z.Modules) :
    globalSmul c ((Scheme.Modules.pushforward i).obj A) =
      (Scheme.Modules.pushforward i).map (globalSmul (i.appTop c) A) := by
  ext U x
  rw [globalSmul_app]
  change _ = (globalSmul (i.appTop c) A).app (i ⁻¹ᵁ U) x
  erw [globalSmul_app]
  change (i.app U).hom (restrictTop c U) • x = _
  congr 1
  have hn := congrArg (fun φ => φ.hom c) (i.naturality (homOfLE (le_top : U ≤ ⊤)).op)
  exact hn

/-- B2 for a section with a prescribed value at `⊤`. -/
theorem tw_push_zero' (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (σ : L.sections) (hσ : σ.eval (op ⊤) = s)
    (A : (AlgebraicGeometry.zeroScheme Y L s).subscheme.Modules) :
    AbelianPetri.Tor.tw L σ
      ((Scheme.Modules.pushforward (AlgebraicGeometry.zeroScheme Y L s).subschemeι).obj A) = 0 := by
  subst hσ
  exact AbelianPetri.Tor.tw_pushforward_eq_zero L σ A

theorem sections_ext {M : Y.Modules} (σ τ : M.sections)
    (h : σ.eval (op ⊤) = τ.eval (op ⊤)) : σ = τ := by
  apply Subtype.ext
  funext U
  have h1 := σ.property ((homOfLE le_top : U.unop ⟶ ⊤).op)
  have h2 := τ.property ((homOfLE le_top : U.unop ⟶ ⊤).op)
  exact h1.symm.trans ((congrArg _ h).trans h2)

end General

section Bridge

/-- `1` as a global section of the unit module. -/
noncomputable abbrev one1 (Y : Scheme.{0}) : Γ(𝟙_ Y.Modules, ⊤) := (1 : Γ(Y, ⊤))

variable {Z W : Scheme.{0}} (h : Z ⟶ W)

theorem pgs_eq (F : W.Modules) (s : Γ(F, ⊤)) :
    pullbackGlobalSections h F s =
      Stacks.RingedSpace.pullbackUnit h.toLRSHom.toShHom F (op ⊤) s := by
  unfold pullbackGlobalSections
  have e : ((eqToHom (by simp) : (⊤ : Z.Opens) ⟶ h ⁻¹ᵁ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
  erw [ConcreteCategory.comp_apply, e, CategoryTheory.Functor.map_id]
  rfl

theorem pgs_eq' (F : W.Modules) (s : Γ(F, ⊤)) :
    pullbackGlobalSections h F s =
      ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app F).app ⊤ s := by
  unfold pullbackGlobalSections
  have e : ((eqToHom (by simp) : (⊤ : Z.Opens) ⟶ h ⁻¹ᵁ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
  erw [ConcreteCategory.comp_apply, e, CategoryTheory.Functor.map_id]
  rfl

theorem pgs_natural {F G : W.Modules} (a : F ⟶ G) (x : Γ(F, ⊤)) :
    ((Scheme.Modules.pullback h).map a).app ⊤ (pullbackGlobalSections h F x) =
      pullbackGlobalSections h G (a.app ⊤ x) := by
  rw [pgs_eq', pgs_eq']
  have hn := congrArg (fun φ => φ.app ⊤ x)
    ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.naturality a)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Functor.id_map,
    Functor.comp_map, Scheme.Modules.pushforward_map_app] at hn
  exact hn.symm

/-- **The pullback of `a : 𝒪_W → L`, read on `1`, is the pulled-back section `a(1)`.** -/
theorem bridge (L : W.Modules) (a : 𝟙_ W.Modules ⟶ L) :
    (inv (nu h) ≫ (Scheme.Modules.pullback h).map a).app ⊤ (one1 Z) =
      pullbackGlobalSections h L (a.app ⊤ (one1 W)) := by
  have hν : (nu h).app ⊤ (pullbackGlobalSections h (𝟙_ W.Modules) (one1 W)) = one1 Z := by
    rw [pgs_eq]
    exact Stacks.PullbackTensorCoherence.pullbackUnitComparison_oneSec _ (op ⊤)
  have hinv : (inv (nu h)).app ⊤ (one1 Z) =
      pullbackGlobalSections h (𝟙_ W.Modules) (one1 W) := by
    refine (congrArg (fun y => (inv (nu h)).app ⊤ y) hν).symm.trans ?_
    simp only [← ConcreteCategory.comp_apply]
    rw [Category.assoc, ← Scheme.Modules.Hom.comp_app, IsIso.hom_inv_id, Scheme.Modules.Hom.id_app,
      Category.comp_id]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hinv]
  exact pgs_natural h a (one1 W)

end Bridge

end EpsRel
end AbelianPetri
