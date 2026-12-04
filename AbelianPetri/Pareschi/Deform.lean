/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.TorPart

/-!
# The deformation equation, reduced to `X`

`split_of_rho` asks for `ρ : i^*P' → A` with `i^*τ ≫ c ≫ ρ ▷ N = ev ≫ u·`. Through the
adjunction `i^* ⊣ i_*` this is an equation on `Y`:

* `projMap B : i_*B ⊗ L → i_*(B ⊗ N)`, the adjoint of `c ≫ counit ▷ N`;
* `homEquiv_twist` (adjunction algebra): `(i^*x ≫ c ≫ f^♭ ▷ N)^♯ = x ≫ f ▷ L ≫ projMap`;
* `rho_of_star`: an `X`-level `φ' : P' → i_*A` with `τ ≫ φ' ▷ L = ev ≫ D'`, where
  `i_*(u·) = D' ≫ projMap`, gives `ρ`;
* `star_of_epsModule`: `φ'` from a module `Pε` on `Y` with `0 → i_*A →m Pε →q i_*A`,
  a lift `s̃` of `ev` through `q`, and `t· = -D ≫ ε` on `Pε` (`ε = q ≫ m`), `D` lifting `D'`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance dfModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance dfModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace Deform

open TorPart

section Adj

variable {Z W : Scheme.{0}} (h : Z ⟶ W) (L : W.Modules)

/-- The projection map `h_*B ⊗ L → h_*(B ⊗ h^*L)`. -/
noncomputable def projMap (B : Z.Modules) :
    (Scheme.Modules.pushforward h).obj B ⊗ L ⟶
      (Scheme.Modules.pushforward h).obj (B ⊗ (Scheme.Modules.pullback h).obj L) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _)
    ((pbTensor h _ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction h).counit.app B ▷ _)

theorem homEquiv_twist {V M : W.Modules} {B : Z.Modules} (x : V ⟶ M ⊗ L)
    (f : M ⟶ (Scheme.Modules.pushforward h).obj B) :
    ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _)
      ((Scheme.Modules.pullback h).map x ≫ (pbTensor h M L).hom ≫
        (((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm f) ▷ _) =
      x ≫ f ▷ L ≫ projMap h L B := by
  rw [Adjunction.homEquiv_naturality_left]
  congr 1
  rw [projMap, ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Adjunction.homEquiv_counit, comp_whiskerRight, reassoc_of% (pbTensor_naturality h f L)]

/-- **Projection map and twisting**: if pulling back `a·` gives `a'·` (`hTW`), then
`h_*(a'·) = (a·) ≫ projMap`. -/
theorem projTwist_of_pullbackTwist (a : 𝟙_ W.Modules ⟶ L)
    (a' : 𝟙_ Z.Modules ⟶ (Scheme.Modules.pullback h).obj L)
    (hTW : ∀ M : W.Modules, (Scheme.Modules.pullback h).map ((ρ_ M).inv ≫ M ◁ a) ≫
      (pbTensor h M L).hom = (ρ_ _).inv ≫ _ ◁ a') (B : Z.Modules) :
    (Scheme.Modules.pushforward h).map ((ρ_ B).inv ≫ B ◁ a') =
      ((ρ_ _).inv ≫ _ ◁ a) ≫ projMap h L B := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction h
  have e1 : adj.homEquiv _ _ (adj.counit.app B ≫ (ρ_ B).inv ≫ B ◁ a') =
      (Scheme.Modules.pushforward h).map ((ρ_ B).inv ≫ B ◁ a') := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
      Adjunction.right_triangle_components, Category.id_comp]
  rw [← e1, projMap, ← Adjunction.homEquiv_naturality_left, reassoc_of% (hTW _)]
  congr 1
  exact (AbelianPetri.Tor.tw_comm a' (adj.counit.app B)).symm.trans (Category.assoc _ _ _)

end Adj

section Star

variable {Y : Scheme.{0}} (L : Y.Modules)
  [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] (σ : L.sections)

theorem tensorRight_additive : (tensorRight L).Additive := by
  have := AbelianPetri.Tor.isEquivalence_tensorRight L
  exact Functor.additive_of_preserves_binary_products _

theorem neg_whiskerRight {M M' : Y.Modules} (f : M ⟶ M') : (-f) ▷ L = -(f ▷ L) := by
  have := tensorRight_additive L
  exact (tensorRight L).map_neg

/-- **From `ρ`'s adjoint.** `i_*(u·) = D' ≫ projMap` and `τ ≫ φ' ▷ L = ev ≫ D'` give the
deformation equation of `split_of_rho` for `ρ = φ'^♭`. -/
theorem rho_of_star (S : ShortComplex Y.Modules)
    (A : (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.Modules)
    (eA : S.X₃ ≅ (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A)
    (u : 𝟙_ _ ⟶ (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L)
    (D' : (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A ⟶
      (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A ⊗ L)
    (hD : (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).map ((ρ_ A).inv ≫ A ◁ u) =
      D' ≫ projMap (AbelianPetri.Tor.iz L σ) L A)
    (τ : S.X₂ ⟶ S.X₁ ⊗ L) (φ' : S.X₁ ⟶ (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A)
    (hφ : τ ≫ φ' ▷ L = (S.g ≫ eA.hom) ≫ D') :
    (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map τ ≫
        (pbTensor (AbelianPetri.Tor.iz L σ) S.X₁ L).hom ≫
        (((Scheme.Modules.pullbackPushforwardAdjunction
            (AbelianPetri.Tor.iz L σ)).homEquiv _ _).symm
          φ') ▷ _ =
      ((Scheme.Modules.pullbackPushforwardAdjunction (AbelianPetri.Tor.iz L σ)).homEquiv _ _).symm
        (S.g ≫ eA.hom) ≫ (ρ_ A).inv ≫ A ◁ u := by
  apply
      ((Scheme.Modules.pullbackPushforwardAdjunction (AbelianPetri.Tor.iz L σ)).homEquiv
          _ _).injective
  rw [homEquiv_twist, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, hD,
    reassoc_of% hφ, Category.assoc]

/-- **`φ'` from a module `Pε` on `Y`.** `0 → B →m Pε →q B` exact, `s̃ ≫ q = ev`,
`t· = -D ≫ ε ▷ L` on `Pε` (`ε = q ≫ m`) with `D ≫ q ▷ L = q ≫ D'`: then
`τ ≫ φ' ▷ L = ev ≫ D'` for `φ'` with `φ' ≫ m = -(S.f ≫ s̃)`. -/
theorem star_of_epsModule (S : ShortComplex Y.Modules) {B Pε : Y.Modules} (ev : S.X₂ ⟶ B)
    (hev : S.f ≫ ev = 0) (m : B ⟶ Pε) [Mono m] (q : Pε ⟶ B) (hmq0 : m ≫ q = 0)
    (hmq : (ShortComplex.mk m q hmq0).Exact) (s : S.X₂ ⟶ Pε) (hs : s ≫ q = ev)
    (D : Pε ⟶ Pε ⊗ L) (D' : B ⟶ B ⊗ L) (hDq : D ≫ q ▷ L = q ≫ D')
    (hσ : AbelianPetri.Tor.tw L σ Pε = -(D ≫ (q ≫ m) ▷ L))
    (τ : S.X₂ ⟶ S.X₁ ⊗ L) (hτ : τ ≫ S.f ▷ L = AbelianPetri.Tor.tw L σ S.X₂) :
    ∃ φ' : S.X₁ ⟶ B, τ ≫ φ' ▷ L = ev ≫ D' := by
  have h0 : (S.f ≫ s) ≫ q = 0 := by rw [Category.assoc, hs, hev]
  refine ⟨-hmq.lift (S.f ≫ s) h0, ?_⟩
  have := AbelianPetri.Tor.isEquivalence_tensorRight L
  have hm : Mono (m ▷ L) := (tensorRight L).map_mono m
  rw [neg_whiskerRight, Preadditive.comp_neg, ← cancel_mono (m ▷ L), Preadditive.neg_comp,
    Category.assoc, ← comp_whiskerRight, hmq.lift_f, comp_whiskerRight]
  have e := congrArg (· ≫ s ▷ L) hτ
  rw [Category.assoc] at e
  rw [e, AbelianPetri.Tor.tw_naturality, hσ, Preadditive.comp_neg, neg_neg, comp_whiskerRight,
    reassoc_of% hDq, reassoc_of% hs, Category.assoc]

/-- `star_of_epsModule` with `t·` on `Pε` given as `-(q ≫ D' ≫ m ▷ L)` (`t = -ε D'`). -/
theorem star_of_epsModule' (S : ShortComplex Y.Modules) {B Pε : Y.Modules} (ev : S.X₂ ⟶ B)
    (hev : S.f ≫ ev = 0) (m : B ⟶ Pε) [Mono m] (q : Pε ⟶ B) (hmq0 : m ≫ q = 0)
    (hmq : (ShortComplex.mk m q hmq0).Exact) (s : S.X₂ ⟶ Pε) (hs : s ≫ q = ev)
    (D' : B ⟶ B ⊗ L) (hσ : AbelianPetri.Tor.tw L σ Pε = -(q ≫ D' ≫ m ▷ L))
    (τ : S.X₂ ⟶ S.X₁ ⊗ L) (hτ : τ ≫ S.f ▷ L = AbelianPetri.Tor.tw L σ S.X₂) :
    ∃ φ' : S.X₁ ⟶ B, τ ≫ φ' ▷ L = ev ≫ D' := by
  have h0 : (S.f ≫ s) ≫ q = 0 := by rw [Category.assoc, hs, hev]
  refine ⟨-hmq.lift (S.f ≫ s) h0, ?_⟩
  have := AbelianPetri.Tor.isEquivalence_tensorRight L
  have hm : Mono (m ▷ L) := (tensorRight L).map_mono m
  rw [neg_whiskerRight, Preadditive.comp_neg, ← cancel_mono (m ▷ L), Preadditive.neg_comp,
    Category.assoc, ← comp_whiskerRight, hmq.lift_f, comp_whiskerRight]
  have e := congrArg (· ≫ s ▷ L) hτ
  rw [Category.assoc] at e
  rw [e, AbelianPetri.Tor.tw_naturality, hσ, Preadditive.comp_neg, neg_neg, reassoc_of% hs,
    Category.assoc]

end Star

end Deform
end AbelianPetri
