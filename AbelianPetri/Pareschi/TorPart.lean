/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Split
import AbelianPetri.Pareschi.Snake2
import AbelianPetri.Pareschi.Core
import AbelianPetri.Pareschi.MonoFree

/-!
# The Tor map, with its equations

`0 → P' →f P → i_*A → 0` short exact on `Y`, `i : Z(s) → Y`, `tw = s·`. On `C = Z(s)`:

* `τ : P → P' ⊗ L` lifts `tw P` through `f ⊗ L`;
* `γ : i^*P → ker(i^*f) ⊗ N` (`N = i^*L`) is `i^*τ` corestricted, and is **epi** (snake);
* `ev : i^*P → A` is the adjoint of `P → i_*A`;
* `κ : A → N ⊗ i^*P'` (the Tor map) has `ev ≫ κ = γ ≫ ι ▷ N ≫ β` and `κ ≫ N ◁ i^*f = 0`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance tpModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance tpModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace TorPart

section Comparison

variable {Z W : Scheme.{0}} (h : Z ⟶ W)

/-- `h^*(M ⊗ N) ≅ h^*M ⊗ h^*N` (Stacks 01CD). -/
noncomputable def pbTensor (M N : W.Modules) :
    (Scheme.Modules.pullback h).obj (M ⊗ N) ≅
      (Scheme.Modules.pullback h).obj M ⊗ (Scheme.Modules.pullback h).obj N :=
  @asIso _ _ _ _ ((Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
      ((M, N) : W.Modules × W.Modules)) (Stacks.RingedSpace.comparisonNatTrans_app_isIso _ _)

theorem pbTensor_hom (M N : W.Modules) : (pbTensor h M N).hom =
    (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
      ((M, N) : W.Modules × W.Modules) := rfl

theorem pbTensor_naturality {A B : W.Modules} (g : A ⟶ B) (N : W.Modules) :
    (Scheme.Modules.pullback h).map (g ▷ N) ≫ (pbTensor h B N).hom =
      (pbTensor h A N).hom ≫
          ((Scheme.Modules.pullback h).map g ▷ (Scheme.Modules.pullback h).obj N) := by
  let c := Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom
  have hwhisker : ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨((W.toRingedSpace)).presheaf, ((W.toRingedSpace)).IsSheaf⟩))).map
        (((g, 𝟙 N)) : ((A, N) : W.Modules × W.Modules) ⟶ ((B, N) : W.Modules × W.Modules)) =
      g ▷ N :=
    Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ g (𝟙 N)
  have hwhisker' : ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩))).map
        (((Scheme.Modules.pullback h).map g, 𝟙 ((Scheme.Modules.pullback h).obj N)) :
          ((Scheme.Modules.pullback h).obj A, (Scheme.Modules.pullback h).obj N) ⟶
            ((Scheme.Modules.pullback h).obj B, (Scheme.Modules.pullback h).obj N)) =
      (Scheme.Modules.pullback h).map g ▷ (Scheme.Modules.pullback h).obj N :=
    Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ _ _
  have hn := c.naturality (X := ((A, N) : W.Modules × W.Modules))
    (Y := ((B, N) : W.Modules × W.Modules)) (g, 𝟙 N)
  have hid : (((Scheme.Modules.pullback h).map g, (Scheme.Modules.pullback h).map (𝟙 N)) :
        ((Scheme.Modules.pullback h).obj A, (Scheme.Modules.pullback h).obj N) ⟶
          ((Scheme.Modules.pullback h).obj B, (Scheme.Modules.pullback h).obj N)) =
      ((Scheme.Modules.pullback h).map g, 𝟙 ((Scheme.Modules.pullback h).obj N)) :=
    Prod.ext rfl ((Scheme.Modules.pullback h).map_id N)
  rw [pbTensor_hom, pbTensor_hom]
  exact (congrArg (fun k => (Scheme.Modules.pullback h).map k ≫
      c.app ((B, N) : W.Modules × W.Modules)) hwhisker.symm).trans
    (hn.trans ((congrArg (fun k => c.app ((A, N) : W.Modules × W.Modules) ≫
      ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩))).map k) hid).trans
      (congrArg (c.app ((A, N) : W.Modules × W.Modules) ≫ ·) hwhisker')))

end Comparison

section Generic

variable {Y : Scheme.{0}} (L : Y.Modules)
  [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] (σ : L.sections)

theorem tw_comp_unit (M : Y.Modules) :
    AbelianPetri.Tor.tw L σ M ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (AbelianPetri.Tor.iz L σ)).unit.app
          (M ⊗ L) = 0 := by
  obtain ⟨e, he⟩ := AbelianPetri.Tor.exists_cokernelIso_tw L σ M
  rw [← he, ← Category.assoc, cokernel.condition, zero_comp]

theorem pullback_map_eq_homEquiv_symm {M M' : Y.Modules} (f : M ⟶ M') :
    (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map f =
      ((Scheme.Modules.pullbackPushforwardAdjunction (AbelianPetri.Tor.iz L σ)).homEquiv _ _).symm
        (f ≫
            (Scheme.Modules.pullbackPushforwardAdjunction
                (AbelianPetri.Tor.iz L σ)).unit.app M') := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.left_triangle_components, Category.comp_id]

/-- `i^*(s ·) = 0`. -/
theorem pullback_tw (M : Y.Modules) :
    (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map (AbelianPetri.Tor.tw L σ M) = 0 := by
  rw [pullback_map_eq_homEquiv_symm, tw_comp_unit, Adjunction.homEquiv_counit, Functor.map_zero,
    zero_comp]

variable [SheafOfModules.IsInvertible
    (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.sheaf.obj
    (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.ringCatSheaf.property
    ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L)]

set_option maxHeartbeats 1000000 in
-- the elaboration of this proof is long
/-- **The Tor data.** -/
theorem torData (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (A : (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.Modules)
    (eA : S.X₃ ≅ (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A)
        (hm : Mono (AbelianPetri.Tor.tw L σ S.X₂)) :
    ∃ (τ : S.X₂ ⟶ S.X₁ ⊗ L)
      (γ : (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj S.X₂ ⟶
        kernel ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) ⊗
          (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L)
      (κ : A ⟶ (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L ⊗
          (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj S.X₁),
      τ ≫ S.f ▷ L = AbelianPetri.Tor.tw L σ S.X₂ ∧ Epi γ ∧
      γ ≫ kernel.ι ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) ▷ _ =
        (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map τ ≫
            (pbTensor (AbelianPetri.Tor.iz L σ) S.X₁ L).hom ∧
      ((Scheme.Modules.pullbackPushforwardAdjunction (AbelianPetri.Tor.iz L σ)).homEquiv _ _).symm
          (S.g ≫ eA.hom) ≫ κ =
        γ ≫ kernel.ι ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) ▷ _ ≫
            (β_ _ _).hom ∧
      κ ≫ _ ◁ (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f = 0 := by
  let P := Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)
  let Q := Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (AbelianPetri.Tor.iz L σ)
  have := Stacks.ClosedImmersion.full_pushforward (AbelianPetri.Tor.iz L σ)
  have := Stacks.ClosedImmersion.faithful_pushforward (AbelianPetri.Tor.iz L σ)
  have := AbelianPetri.Tor.isEquivalence_tensorRight L
  let T := S.map (tensorRight L)
  have hT : T.ShortExact := hS.map_of_exact (tensorRight L)
  have h3 : AbelianPetri.Tor.tw L σ S.X₃ = 0 := by
    have e := AbelianPetri.Tor.tw_naturality L σ eA.hom
    rw [AbelianPetri.Tor.tw_pushforward_eq_zero, comp_zero] at e
    have : IsIso (eA.hom ▷ L) := inferInstance
    exact (cancel_mono (eA.hom ▷ L)).1 (e.trans zero_comp.symm)
  have hτ0 : AbelianPetri.Tor.tw L σ S.X₂ ≫ T.g = 0 := by
    change AbelianPetri.Tor.tw L σ S.X₂ ≫ S.g ▷ L = 0
    rw [AbelianPetri.Tor.tw_naturality, h3, comp_zero]
  have := hT.mono_f
  let τ : S.X₂ ⟶ S.X₁ ⊗ L := hT.exact.lift (AbelianPetri.Tor.tw L σ S.X₂) hτ0
  have hτ : τ ≫ S.f ▷ L = AbelianPetri.Tor.tw L σ S.X₂ := hT.exact.lift_f _ _
  let φ : S ⟶ T :=
    { τ₁ := AbelianPetri.Tor.tw L σ S.X₁
      τ₂ := AbelianPetri.Tor.tw L σ S.X₂
      τ₃ := AbelianPetri.Tor.tw L σ S.X₃
      comm₁₂ := AbelianPetri.Tor.tw_naturality L σ S.f
      comm₂₃ := AbelianPetri.Tor.tw_naturality L σ S.g }
  have : Mono φ.τ₂ := hm
  have hℓ := Snake.epi_lift_kernel_cokernelMap hS hT φ h3 τ hτ
  obtain ⟨e₁, he₁⟩ := AbelianPetri.Tor.exists_cokernelIso_tw L σ S.X₁
  obtain ⟨e₂, he₂⟩ := AbelianPetri.Tor.exists_cokernelIso_tw L σ S.X₂
  let g := P.map (S.f ▷ L)
  have w : cokernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂ ≫ e₂.hom = e₁.hom ≫ Q.map g := by
    rw [← cancel_epi (cokernel.π φ.τ₁), cokernel.π_desc_assoc, Category.assoc, he₂,
      reassoc_of% he₁]
    exact adj.unit.naturality (S.f ▷ L)
  let km := kernel.mapIso (cokernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂) (Q.map g) e₁ e₂ w
  let pk := PreservesKernel.iso Q g
  have hγ₁ : P.map τ ≫ g = 0 := by
    rw [← P.map_comp, hτ]; exact pullback_tw L σ S.X₂
  let γ₁ := kernel.lift g (P.map τ) hγ₁
  have hfac : kernel.lift _ (τ ≫ cokernel.π φ.τ₁) (Snake.lift_comp_cokernelMap φ τ hτ) ≫
      km.hom ≫ pk.inv = adj.unit.app S.X₂ ≫ Q.map γ₁ := by
    rw [← cancel_mono (Q.map (kernel.ι g))]
    simp only [Category.assoc]
    rw [PreservesKernel.iso_inv_ι, ← Q.map_comp, kernel.lift_ι]
    change _ ≫ kernel.map _ _ e₁.hom e₂.hom w ≫ kernel.ι _ = _
    rw [kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc, he₁]
    exact adj.unit.naturality τ
  have hγ₁e : Epi γ₁ := by
    have h1 : Epi (adj.unit.app S.X₂ ≫ Q.map γ₁) := by rw [← hfac]; infer_instance
    have h2 : Epi (Q.map γ₁) := epi_of_epi (adj.unit.app S.X₂) _
    exact Q.epi_of_epi_map h2
  let N := P.obj L
  let r := P.map S.f
  have hnat := pbTensor_naturality (AbelianPetri.Tor.iz L σ) S.f L
  let km2 := kernel.mapIso g (r ▷ N) (pbTensor (AbelianPetri.Tor.iz L σ) S.X₁ L)
    (pbTensor (AbelianPetri.Tor.iz L σ) S.X₂ L) hnat
  have := AbelianPetri.Tor.isEquivalence_tensorRight (Y := (AlgebraicGeometry.zeroScheme Y L
    (σ.eval (op ⊤))).subscheme) N
  let pk2 := PreservesKernel.iso (tensorRight N) r
  let κ2 : kernel g ≅ kernel r ⊗ N := km2 ≪≫ pk2.symm
  let γ : P.obj S.X₂ ⟶ kernel r ⊗ N := γ₁ ≫ κ2.hom
  have hγ : γ ≫ kernel.ι r ▷ N = P.map τ ≫ (pbTensor (AbelianPetri.Tor.iz L σ) S.X₁ L).hom := by
    change γ₁ ≫ km2.hom ≫ pk2.inv ≫ (tensorRight N).map (kernel.ι r) = _
    rw [PreservesKernel.iso_inv_ι]
    change γ₁ ≫ kernel.map _ _ _ _ hnat ≫ kernel.ι _ = _
    rw [kernel.lift_ι, kernel.lift_ι_assoc]
  have hz : S.f ≫ τ ≫ adj.unit.app (S.X₁ ⊗ L) = 0 := by
    have hfτ : S.f ≫ τ = AbelianPetri.Tor.tw L σ S.X₁ := by
      have : Mono (S.f ▷ L) := hT.mono_f
      rw [← cancel_mono (S.f ▷ L), Category.assoc, hτ]
      exact (AbelianPetri.Tor.tw_naturality L σ S.f).symm
    rw [← Category.assoc, hfτ, tw_comp_unit]
  obtain ⟨δ0, hδ0'⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel _ hz
  have hδ0 : S.g ≫ δ0 = τ ≫ adj.unit.app (S.X₁ ⊗ L) := hδ0'
  let κ₁ : A ⟶ P.obj (S.X₁ ⊗ L) := Q.preimage (eA.inv ≫ δ0)
  have hev : (adj.homEquiv _ _).symm (S.g ≫ eA.hom) ≫ κ₁ = P.map τ := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Functor.map_preimage,
      Adjunction.homEquiv_unit]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact hδ0.trans (adj.unit.naturality τ)
  have hκ0 : κ₁ ≫ g = 0 := by
    apply Q.map_injective
    rw [Q.map_comp, Functor.map_preimage, Q.map_zero]
    have := hS.epi_g
    rw [← cancel_epi (S.g ≫ eA.hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_zero]
    rw [reassoc_of% hδ0]
    have hn : adj.unit.app (S.X₁ ⊗ L) ≫ Q.map g = S.f ▷ L ≫ adj.unit.app (S.X₂ ⊗ L) :=
      (adj.unit.naturality (S.f ▷ L)).symm
    rw [hn, ← Category.assoc, hτ]
    exact tw_comp_unit L σ S.X₂
  have := hγ₁e
  let κ : A ⟶ N ⊗ P.obj S.X₁ :=
    κ₁ ≫ (pbTensor (AbelianPetri.Tor.iz L σ) S.X₁ L).hom ≫ (β_ (P.obj S.X₁) N).hom
  refine ⟨τ, γ, κ, hτ, ?_, hγ, ?_, ?_⟩
  · exact epi_comp γ₁ κ2.hom
  · change _ ≫ κ₁ ≫ (pbTensor (AbelianPetri.Tor.iz L σ) S.X₁ L).hom ≫
      (β_ (P.obj S.X₁) N).hom = γ ≫ kernel.ι r ▷ N ≫ (β_ (P.obj S.X₁) N).hom
    rw [← Category.assoc, hev, ← Category.assoc γ, hγ, Category.assoc]
  · change (κ₁ ≫ (pbTensor (AbelianPetri.Tor.iz L σ) S.X₁ L).hom ≫
      (β_ (P.obj S.X₁) N).hom) ≫ N ◁ r = 0
    simp only [Category.assoc]
    rw [← BraidedCategory.braiding_naturality_left, ← reassoc_of% hnat, reassoc_of% hκ0,
      zero_comp]

/-- `β_{N,N} = 𝟙` for an invertible `N` (Stacks). -/
theorem braiding_self {W : Scheme.{0}} (N : W.Modules)
    [SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property N] :
    (β_ N N).hom = 𝟙 _ :=
  congrArg Iso.hom
    (Stacks.SheafOfModules.Invertible.tensorProductBraiding_self W.sheaf.obj
      W.ringCatSheaf.property N)

/-- **The split from `ρ`.** If some `ρ : i^*P' → A` has `i^*τ ≫ c ≫ ρ ▷ N = ev ≫ u·` (the
deformation equation), the pushout along `u` splits. -/
theorem split_of_rho (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (A : (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.Modules)
    (eA : S.X₃ ≅ (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A)
        (hm : Mono (AbelianPetri.Tor.tw L σ S.X₂))
    (u : 𝟙_ _ ⟶ (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L)
    (hρ : ∀ τ : S.X₂ ⟶ S.X₁ ⊗ L, τ ≫ S.f ▷ L = AbelianPetri.Tor.tw L σ S.X₂ →
      ∃ ρ : (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj S.X₁ ⟶ A,
        (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map τ ≫
            (pbTensor (AbelianPetri.Tor.iz L σ) S.X₁ L).hom ≫
            ρ ▷ _ =
          ((Scheme.Modules.pullbackPushforwardAdjunction
              (AbelianPetri.Tor.iz L σ)).homEquiv _ _).symm
            (S.g ≫ eA.hom) ≫ (ρ_ A).inv ≫ A ◁ u) :
    ∃ (T : (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.Modules)
      (ρ : (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj S.X₁ ⟶ T)
      (κ : T ⟶ (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L ⊗
        (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj S.X₁),
      κ ≫ _ ◁ Abelian.factorThruImage
          ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) = 0 ∧
      kernel.ι ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) ≫ ρ ≫ κ =
        ((λ_ _).inv ≫ u ▷ _) ≫ _ ◁ kernel.ι
            ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) := by
  obtain ⟨τ, γ, κ, hτ, hγe, hγ, h2, hκ⟩ := torData L σ S hS A eA hm
  obtain ⟨ρ, hρ'⟩ := hρ τ hτ
  let N := (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L
  let r := (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f
  have := AbelianPetri.Tor.isEquivalence_tensorRight (Y := (AlgebraicGeometry.zeroScheme Y L
    (σ.eval (op ⊤))).subscheme) N
  have := isEquivalence_tensorLeft _ N
  refine ⟨A, ρ, κ, ?_, ?_⟩
  · have hm' : Mono (N ◁ Abelian.image.ι r) :=
      (tensorLeft N).map_mono (Abelian.image.ι r)
    rw [← cancel_mono (N ◁ Abelian.image.ι r), Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Abelian.image.fac, zero_comp]
    exact hκ
  · have := hγe
    rw [Category.assoc]
    refine Core.split_identity (𝒞 := (AlgebraicGeometry.zeroScheme Y L
      (σ.eval (op ⊤))).subscheme.Modules) (kernel.ι r) u ρ κ γ _ (braiding_self N) ?_ h2
    rw [comp_whiskerRight, ← Category.assoc, hγ, Category.assoc]
    exact hρ'

end Generic

end TorPart
end AbelianPetri
