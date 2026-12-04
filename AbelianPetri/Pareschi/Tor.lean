/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Snake
import AbelianPetri.KLReduced

/-!
# `ker i^*(f ⊗ L) ≅ A` for `0 → P' →f P → i_*A → 0`: Lemma 1.6 without stalks

`i : Z(s) → Y` the zero scheme of a section `s` of an invertible `L`, `tw M = M →(s·) M ⊗ L`.

* (B1) `exists_cokernelIso_tw`: `coker(tw M) ≅ i_*i^*(M ⊗ L)` through the unit (Stacks
  `exists_cokernelIso_unit_zeroScheme_twist'`, any `M`).
* (B2) `tw_pushforward_eq_zero`: `s` kills `i_*A` (`tw (i_*A) = 0`): `tw ≫ unit = 0` and the unit is
  an
  isomorphism at `i_*A ⊗ L ≅ i_*(A ⊗ i^*L)`.
* (B3) `projectionFormula`: `i_*A ⊗ M ≅ i_*(A ⊗ i^*M)` (Stacks
  `closedImmersionProjectionFormulaIso`).
* `nonempty_kernel_pullback_iso`: for `S` short exact with `S.X₃ ≅ i_*A` and `tw S.X₂` mono,
  `ker i^*(S.f ▷ L) ≅ A` (snake lemma on `tw : S ⟶ S ⊗ L`, then `i_*` preserves kernels and is
  fully faithful, Stacks 08KS).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance torModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance torModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace Tor

theorem tw_comm {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {L A B : 𝒞} (σ : 𝟙_ 𝒞 ⟶ L)
    (f : A ⟶ B) : ((ρ_ A).inv ≫ A ◁ σ) ≫ f ▷ L = f ≫ (ρ_ B).inv ≫ B ◁ σ := by
  rw [Category.assoc, whisker_exchange, ← rightUnitor_inv_naturality_assoc]

variable {Y : Scheme.{0}} (L : Y.Modules)
  [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] (s : L.sections)

/-- The closed immersion of the zero scheme. -/
noncomputable abbrev iz : (AlgebraicGeometry.zeroScheme Y L (s.eval (op ⊤))).subscheme ⟶ Y :=
  (AlgebraicGeometry.zeroScheme Y L (s.eval (op ⊤))).subschemeι

/-- Multiplication by `s`, `M → M ⊗ L`. -/
noncomputable abbrev tw (M : Y.Modules) : M ⟶ M ⊗ L :=
  (ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s

omit [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] in
theorem tw_naturality {A B : Y.Modules} (f : A ⟶ B) :
    tw L s A ≫ f ▷ L = f ≫ tw L s B :=
  tw_comm (𝒞 := Y.Modules) (L.unitHomEquiv.symm s) f

/-- **(B1)** `coker(tw M) ≅ i_*i^*(M ⊗ L)`, through the unit. -/
theorem exists_cokernelIso_tw (M : Y.Modules) :
    ∃ e : cokernel (tw L s M) ≅
        (Scheme.Modules.pushforward (iz L s)).obj ((Scheme.Modules.pullback (iz L s)).obj (M ⊗ L)),
      cokernel.π (tw L s M) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction (iz L s)).unit.app (M ⊗ L) :=
  exists_cokernelIso_unit_zeroScheme_twist' Y L s M

/-- **(B3) The projection formula** for the closed immersion: `i_*A ⊗ M ≅ i_*(A ⊗ i^*M)`. -/
noncomputable def projectionFormula
    (A : (AlgebraicGeometry.zeroScheme Y L (s.eval (op ⊤))).subscheme.Modules)
    (M : Y.Modules) :
    (Scheme.Modules.pushforward (iz L s)).obj A ⊗ M ≅
      (Scheme.Modules.pushforward (iz L s)).obj (A ⊗ (Scheme.Modules.pullback (iz L s)).obj M) :=
  Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso (iz L s) A M

/-- **(B2) `s` kills `i_*A`.** -/
theorem tw_pushforward_eq_zero
    (A : (AlgebraicGeometry.zeroScheme Y L (s.eval (op ⊤))).subscheme.Modules) :
    tw L s ((Scheme.Modules.pushforward (iz L s)).obj A) = 0 := by
  have h0 := tensorSection_comp_unit_zeroScheme_eq_zero' Y L s
    ((Scheme.Modules.pushforward (iz L s)).obj A)
  have := Stacks.ClosedImmersion.full_pushforward (iz L s)
  have := Stacks.ClosedImmersion.faithful_pushforward (iz L s)
  have hiso : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (iz L s)).unit.app
      ((Scheme.Modules.pushforward (iz L s)).obj A ⊗ L)) :=
    (Adjunction.isIso_unit_app_iff_mem_essImage _).mpr
      ⟨_, ⟨(projectionFormula L s A L).symm⟩⟩
  have hm := @IsIso.mono_of_iso _ _ _ _ _ hiso
  exact (@cancel_mono _ _ _ _ _ _ hm _ _).1 (h0.trans zero_comp.symm)

theorem isEquivalence_tensorRight :
    (tensorRight L).IsEquivalence := by
  have := isEquivalence_tensorLeft Y L
  exact Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight L)

/-- **`ker i^*(S.f ⊗ L) ≅ A`** for `0 → S.X₁ → S.X₂ → S.X₃ ≅ i_*A → 0` with `s·` injective on
`S.X₂`: `Tor₁(i_*A, 𝒪_Z) ⊗ L = A`. -/
theorem nonempty_kernel_pullback_iso (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (A : (AlgebraicGeometry.zeroScheme Y L (s.eval (op ⊤))).subscheme.Modules)
    (eA : S.X₃ ≅ (Scheme.Modules.pushforward (iz L s)).obj A) (hm : Mono (tw L s S.X₂)) :
    Nonempty (kernel ((Scheme.Modules.pullback (iz L s)).map (S.f ▷ L)) ≅ A) := by
  have := isEquivalence_tensorRight L
  let T := S.map (tensorRight L)
  have hT : T.ShortExact := hS.map_of_exact (tensorRight L)
  let φ : S ⟶ T :=
    { τ₁ := tw L s S.X₁
      τ₂ := tw L s S.X₂
      τ₃ := tw L s S.X₃
      comm₁₂ := tw_naturality L s S.f
      comm₂₃ := tw_naturality L s S.g }
  have h3 : φ.τ₃ = 0 := by
    have e := tw_naturality L s eA.hom
    rw [tw_pushforward_eq_zero, comp_zero] at e
    have : IsIso (eA.hom ▷ L) := inferInstance
    exact (cancel_mono (eA.hom ▷ L)).1 (e.trans zero_comp.symm)
  have : Mono φ.τ₂ := hm
  obtain ⟨k⟩ := Snake.nonempty_kernel_cokernelMap_iso hS hT φ h3
  obtain ⟨e₁, he₁⟩ := exists_cokernelIso_tw L s S.X₁
  obtain ⟨e₂, he₂⟩ := exists_cokernelIso_tw L s S.X₂
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (iz L s)
  let g := (Scheme.Modules.pullback (iz L s)).map (S.f ▷ L)
  have w : cokernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂ ≫ e₂.hom =
      e₁.hom ≫ (Scheme.Modules.pushforward (iz L s)).map g := by
    rw [← cancel_epi (cokernel.π φ.τ₁), cokernel.π_desc_assoc, Category.assoc, he₂,
      reassoc_of% he₁]
    exact adj.unit.naturality (S.f ▷ L)
  let km := kernel.mapIso (cokernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂)
    ((Scheme.Modules.pushforward (iz L s)).map g) e₁ e₂ w
  have := Stacks.ClosedImmersion.full_pushforward (iz L s)
  have := Stacks.ClosedImmersion.faithful_pushforward (iz L s)
  let pk := PreservesKernel.iso (Scheme.Modules.pushforward (iz L s)) g
  exact ⟨(Scheme.Modules.pushforward (iz L s)).preimageIso (pk ≪≫ km.symm ≪≫ k ≪≫ eA)⟩

/-- **`ker h^*(g ⊗ N) ≅ ker h^*g ⊗ h^*N`** for `h^*N` invertible: the comparison
`h^*(- ⊗ N) ≅ h^*(-) ⊗ h^*N` (Stacks 01CD) is natural, and `- ⊗ h^*N` is an equivalence. -/
theorem nonempty_kernel_pullback_whiskerRight {Z W : Scheme.{0}} (h : Z ⟶ W) {A B : W.Modules}
    (g : A ⟶ B) (N : W.Modules)
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property
      ((Scheme.Modules.pullback h).obj N)] :
    Nonempty (kernel ((Scheme.Modules.pullback h).map (g ▷ N)) ≅
      kernel ((Scheme.Modules.pullback h).map g) ⊗ (Scheme.Modules.pullback h).obj N) := by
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
  have hnat : (Scheme.Modules.pullback h).map (g ▷ N) ≫
        c.app ((B, N) : W.Modules × W.Modules) =
      c.app ((A, N) : W.Modules × W.Modules) ≫
        ((Scheme.Modules.pullback h).map g ▷ (Scheme.Modules.pullback h).obj N) := by
    have hn := c.naturality (X := ((A, N) : W.Modules × W.Modules))
      (Y := ((B, N) : W.Modules × W.Modules)) (g, 𝟙 N)
    have hid : (((Scheme.Modules.pullback h).map g, (Scheme.Modules.pullback h).map (𝟙 N)) :
          ((Scheme.Modules.pullback h).obj A, (Scheme.Modules.pullback h).obj N) ⟶
            ((Scheme.Modules.pullback h).obj B, (Scheme.Modules.pullback h).obj N)) =
        ((Scheme.Modules.pullback h).map g, 𝟙 ((Scheme.Modules.pullback h).obj N)) :=
      Prod.ext rfl ((Scheme.Modules.pullback h).map_id N)
    exact (congrArg (fun k => (Scheme.Modules.pullback h).map k ≫
        c.app ((B, N) : W.Modules × W.Modules)) hwhisker.symm).trans
      (hn.trans ((congrArg (fun k => c.app ((A, N) : W.Modules × W.Modules) ≫
        ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩))).map k) hid).trans
        (congrArg (c.app ((A, N) : W.Modules × W.Modules) ≫ ·) hwhisker')))
  have hA : IsIso (c.app ((A, N) : W.Modules × W.Modules)) :=
    Stacks.RingedSpace.comparisonNatTrans_app_isIso _ _
  have hB : IsIso (c.app ((B, N) : W.Modules × W.Modules)) :=
    Stacks.RingedSpace.comparisonNatTrans_app_isIso _ _
  let km := kernel.mapIso ((Scheme.Modules.pullback h).map (g ▷ N))
    ((Scheme.Modules.pullback h).map g ▷ (Scheme.Modules.pullback h).obj N)
    (@asIso _ _ _ _ _ hA) (@asIso _ _ _ _ _ hB) hnat
  have := isEquivalence_tensorRight ((Scheme.Modules.pullback h).obj N)
  exact ⟨km ≪≫ (PreservesKernel.iso (tensorRight ((Scheme.Modules.pullback h).obj N))
    ((Scheme.Modules.pullback h).map g)).symm⟩

end Tor
end AbelianPetri
