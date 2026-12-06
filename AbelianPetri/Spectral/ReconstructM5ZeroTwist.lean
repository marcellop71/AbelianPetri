/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5ZeroPlan

/-!
# `M5ZeroAt`, input `PullTwist`

One of the inputs of `ReconstructM5ZeroPlan.m5ZeroAt_of_inputs`.

## Proved here

* `pullTwIso`: for an additive functor `F` preserving binary biproducts and the cokernel of
  `twMat N Y`, and linear over the scalars of `N`,
  `F (coker (twMat N Y)) ≅ coker (twMat N (F Y))` (`PreservesCokernel.iso`, then `map_twMat`
  through `F.mapBiprod`); it intertwines `F (twEnd N Y)` and `twEnd N (F Y)`.
* `glue2_pull`: `glue2` of `pullConfig P C` is the pull-back of `glue2 C` (tested on the two
  projections, `map_biprod_hom_ext`).
* `Config.Iso.pullTwist C hA c`: for a `PostMap` with `P.ψ ≫ famA X = famA X`,
  `pullConfig P (twistConfig C c) ≅ twistConfig (pullConfig P C) c`; the gluing square is
  `pullTw_glue` (cancel the epimorphism `l^* ψ^* π`, then `glue2_pull`).
* `PostMap.ψ_famA`: every `PostMap` satisfies `P.ψ ≫ famA X = famA X`. `X × 𝔾_m` is
  scheme-theoretically dense in `X × 𝔸¹` (`𝔾_m ⊆ 𝔸¹` is, and `famA` is flat:
  `IsSchemeTheoreticallyDominant.of_isPullback`), so maps of `X × 𝔸¹` to an affine scheme are
  determined on `X × 𝔾_m` (`chart_one_cancel`), and `PostMap.zero`, `PostMap.gmA` give the
  agreement there.
* **`pullTwist : PullTwist X`.**

## Not proved here

* The other inputs of the plan: `PtPull`, `PencilConst`, `MatTwist` (`PullFold` and `PullComp`
  are in `ReconstructM5ZeroPull`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

/-! ### A functor commuting with `twMat`: the cokernels -/

section GenericPull

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒞] [Preadditive 𝒟]
  [HasBinaryBiproducts 𝒞] [HasBinaryBiproducts 𝒟] {A : Type*} [CommRing A] [Linear A 𝒞]
  [Linear A 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Additive] [PreservesBinaryBiproducts F]
  (hF : ∀ (a : A) {M N : 𝒞} (u : M ⟶ N), F.map (a • u) = a • F.map u)
  (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G)

include hF in
theorem map_twMat_mapBiprod :
    F.map (twMat N Y) ≫ (F.mapBiprod G G).hom = (F.mapBiprod G G).hom ≫ twMat N (F.map Y) :=
  map_twMat F (RingHom.id A) (fun a _ _ u => hF a u) N Y

/-- **The pull-back of the cokernel of `twMat N Y` is the cokernel of `twMat N (F Y)`.** -/
def pullTwIso [HasCokernel (twMat N Y)] [HasCokernel (F.map (twMat N Y))]
    [HasCokernel (twMat N (F.map Y))] [PreservesColimit (parallelPair (twMat N Y) 0) F] :
    F.obj (cokernel (twMat N Y)) ≅ cokernel (twMat N (F.map Y)) :=
  PreservesCokernel.iso F (twMat N Y) ≪≫
    cokernel.mapIso _ _ (F.mapBiprod G G) (F.mapBiprod G G) (map_twMat_mapBiprod F hF N Y)

variable [HasCokernel (twMat N Y)] [HasCokernel (F.map (twMat N Y))]
  [HasCokernel (twMat N (F.map Y))] [PreservesColimit (parallelPair (twMat N Y) 0) F]

@[reassoc]
theorem map_π_pullTwIso :
    F.map (cokernel.π (twMat N Y)) ≫ (pullTwIso F hF N Y).hom =
      (F.mapBiprod G G).hom ≫ cokernel.π (twMat N (F.map Y)) := by
  rw [pullTwIso, Iso.trans_hom, map_π_preservesCokernel_iso_assoc, π_cokernel_mapIso_hom]

theorem pullTwIso_twEnd [Epi (F.map (cokernel.π (twMat N Y)))] :
    F.map (twEnd N Y) ≫ (pullTwIso F hF N Y).hom =
      (pullTwIso F hF N Y).hom ≫ twEnd N (F.map Y) := by
  rw [← cancel_epi (F.map (cokernel.π (twMat N Y))), ← F.map_comp_assoc, π_twEnd, F.map_comp,
    Category.assoc, map_π_pullTwIso, map_π_pullTwIso_assoc, π_twEnd,
    map_biprod_map_mapBiprod_assoc]

end GenericPull

/-- Maps into `F (B ⊞ B)` are determined by their compositions with `F fst` and `F snd`. -/
theorem map_biprod_hom_ext {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒞]
    [Preadditive 𝒟] [HasBinaryBiproducts 𝒞] [HasBinaryBiproducts 𝒟] (F : 𝒞 ⥤ 𝒟)
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] {Z : 𝒟} {B B' : 𝒞}
    {f g : Z ⟶ F.obj (B ⊞ B')} (h₁ : f ≫ F.map biprod.fst = g ≫ F.map biprod.fst)
    (h₂ : f ≫ F.map biprod.snd = g ≫ F.map biprod.snd) : f = g := by
  rw [← cancel_mono (F.mapBiprod B B').hom]
  apply biprod.hom_ext
  · rw [Category.assoc, Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst, h₁]
  · rw [Category.assoc, Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd, h₂]

/-! ### The twist of a pull-back -/

section PullTwist

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial FibreLine

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {X : Over (Spec (.of ℂ))}

/-- `glue2` followed by the first projection is the first projection followed by `glue`. -/
theorem glue2_hom_fst (C : Config X) :
    (glue2 C).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map biprod.fst =
      (Scheme.Modules.pullback (chart X (T 1))).map biprod.fst ≫ C.glue.hom := by
  have h : ((Scheme.Modules.pullback (chart X (T (-1)))).mapBiprod C.G₁ C.G₁).inv ≫
      (Scheme.Modules.pullback (chart X (T (-1)))).map biprod.fst = biprod.fst := by
    rw [Iso.inv_comp_eq, Functor.mapBiprod_hom, biprod.lift_fst]
  simp only [glue2, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Category.assoc, h,
    biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc]

/-- `glue2` followed by the second projection is the second projection followed by `glue`. -/
theorem glue2_hom_snd (C : Config X) :
    (glue2 C).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map biprod.snd =
      (Scheme.Modules.pullback (chart X (T 1))).map biprod.snd ≫ C.glue.hom := by
  have h : ((Scheme.Modules.pullback (chart X (T (-1)))).mapBiprod C.G₁ C.G₁).inv ≫
      (Scheme.Modules.pullback (chart X (T (-1)))).map biprod.snd = biprod.snd := by
    rw [Iso.inv_comp_eq, Functor.mapBiprod_hom, biprod.lift_snd]
  simp only [glue2, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Category.assoc, h,
    biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc]

variable (P : PostMap X) (C : Config X)

theorem pullConfig_glue_hom :
    (pullConfig P C).glue.hom = (squareIso P.zero C.G₀).hom ≫
      (Scheme.Modules.pullback P.ψg).map C.glue.hom ≫ (squareIso P.inf C.G₁).inv := by
  simp only [pullConfig, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]

/-- `ψ^* (G₀ ⊞ G₀) ≅ ψ^* G₀ ⊞ ψ^* G₀`, typed by the charts of `pullConfig P C`. -/
def pB₀ : (Scheme.Modules.pullback P.ψ).obj (C.G₀ ⊞ C.G₀) ≅
    (pullConfig P C).G₀ ⊞ (pullConfig P C).G₀ :=
  (Scheme.Modules.pullback P.ψ).mapBiprod C.G₀ C.G₀

/-- `ψ^* (G₁ ⊞ G₁) ≅ ψ^* G₁ ⊞ ψ^* G₁`, typed by the charts of `pullConfig P C`. -/
def pB₁ : (Scheme.Modules.pullback P.ψ).obj (C.G₁ ⊞ C.G₁) ≅
    (pullConfig P C).G₁ ⊞ (pullConfig P C).G₁ :=
  (Scheme.Modules.pullback P.ψ).mapBiprod C.G₁ C.G₁

@[reassoc]
theorem pB₁_fst :
    (pB₁ P C).hom ≫ biprod.fst = (Scheme.Modules.pullback P.ψ).map (biprod.fst (X := C.G₁)) := by
  rw [pB₁, Functor.mapBiprod_hom]
  exact biprod.lift_fst _ _

@[reassoc]
theorem pB₁_snd :
    (pB₁ P C).hom ≫ biprod.snd = (Scheme.Modules.pullback P.ψ).map (biprod.snd (X := C.G₁)) := by
  rw [pB₁, Functor.mapBiprod_hom]
  exact biprod.lift_snd _ _

@[reassoc]
theorem pB₀_fst :
    (pB₀ P C).hom ≫ biprod.fst = (Scheme.Modules.pullback P.ψ).map (biprod.fst (X := C.G₀)) := by
  rw [pB₀, Functor.mapBiprod_hom]
  exact biprod.lift_fst _ _

@[reassoc]
theorem pB₀_snd :
    (pB₀ P C).hom ≫ biprod.snd = (Scheme.Modules.pullback P.ψ).map (biprod.snd (X := C.G₀)) := by
  rw [pB₀, Functor.mapBiprod_hom]
  exact biprod.lift_snd _ _

theorem glue2_pull_fst :
    (squareIso P.zero (C.G₀ ⊞ C.G₀)).hom ≫ (Scheme.Modules.pullback P.ψg).map (glue2 C).hom ≫
        (squareIso P.inf (C.G₁ ⊞ C.G₁)).inv ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          ((Scheme.Modules.pullback P.ψ).map (biprod.fst (X := C.G₁) (Y := C.G₁))) =
      (Scheme.Modules.pullback (chart X (T 1))).map
          ((Scheme.Modules.pullback P.ψ).map (biprod.fst (X := C.G₀) (Y := C.G₀))) ≫
        (squareIso P.zero C.G₀).hom ≫ (Scheme.Modules.pullback P.ψg).map C.glue.hom ≫
          (squareIso P.inf C.G₁).inv := by
  rw [squareIso_inv_naturality P.inf (biprod.fst (X := C.G₁) (Y := C.G₁)),
    ← Functor.map_comp_assoc, glue2_hom_fst, Functor.map_comp_assoc,
    ← reassoc_of% (squareIso_hom_naturality P.zero (biprod.fst (X := C.G₀) (Y := C.G₀)))]

theorem glue2_pull_snd :
    (squareIso P.zero (C.G₀ ⊞ C.G₀)).hom ≫ (Scheme.Modules.pullback P.ψg).map (glue2 C).hom ≫
        (squareIso P.inf (C.G₁ ⊞ C.G₁)).inv ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          ((Scheme.Modules.pullback P.ψ).map (biprod.snd (X := C.G₁) (Y := C.G₁))) =
      (Scheme.Modules.pullback (chart X (T 1))).map
          ((Scheme.Modules.pullback P.ψ).map (biprod.snd (X := C.G₀) (Y := C.G₀))) ≫
        (squareIso P.zero C.G₀).hom ≫ (Scheme.Modules.pullback P.ψg).map C.glue.hom ≫
          (squareIso P.inf C.G₁).inv := by
  rw [squareIso_inv_naturality P.inf (biprod.snd (X := C.G₁) (Y := C.G₁)),
    ← Functor.map_comp_assoc, glue2_hom_snd, Functor.map_comp_assoc,
    ← reassoc_of% (squareIso_hom_naturality P.zero (biprod.snd (X := C.G₀) (Y := C.G₀)))]

/-- **`glue2` commutes with the pull-back.** -/
theorem glue2_pull :
    (squareIso P.zero (C.G₀ ⊞ C.G₀)).hom ≫ (Scheme.Modules.pullback P.ψg).map (glue2 C).hom ≫
        (squareIso P.inf (C.G₁ ⊞ C.G₁)).inv ≫
          (Scheme.Modules.pullback (chart X (T (-1)))).map (pB₁ P C).hom =
      (Scheme.Modules.pullback (chart X (T 1))).map (pB₀ P C).hom ≫
        (glue2 (pullConfig P C)).hom := by
  apply map_biprod_hom_ext (Scheme.Modules.pullback (chart X (T (-1))))
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, glue2_hom_fst,
      ← Functor.map_comp, pB₁_fst, ← Functor.map_comp_assoc, pB₀_fst, pullConfig_glue_hom]
    exact glue2_pull_fst P C
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, glue2_hom_snd,
      ← Functor.map_comp, pB₁_snd, ← Functor.map_comp_assoc, pB₀_snd, pullConfig_glue_hom]
    exact glue2_pull_snd P C

variable {P} (hA : P.ψ ≫ famA X = famA X)

include hA in
/-- Over `famA`, the pull-back along `ψ` is `ℂ[T]`-linear. -/
theorem pullback_ψ_smul (a : Polynomial ℂ) {M N : (fam X).Modules} (u : M ⟶ N) :
    (Scheme.Modules.pullback P.ψ).map (a • u) = a • (Scheme.Modules.pullback P.ψ).map u := by
  have := PencilEndFibre.pullback_map_smul (famA X) (famA X) P.ψ (RingHom.id _)
    (by rw [hA, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]) a u
  rwa [RingHom.id_apply] at this

variable (c : Fin (dim C.m) → ℂ)

/-- The chart `l` of the pull-back of the twist. -/
def pullTw₀ : (Scheme.Modules.pullback P.ψ).obj (cokernel (tw₀ C c)) ≅
    cokernel (tw₀ (pullConfig P C) c) :=
  pullTwIso (Scheme.Modules.pullback P.ψ) (pullback_ψ_smul hA) (mat C.m c) C.Y₀

/-- The chart `l'` of the pull-back of the twist. -/
def pullTw₁ : (Scheme.Modules.pullback P.ψ).obj (cokernel (tw₁ C c)) ≅
    cokernel (tw₁ (pullConfig P C) c) :=
  pullTwIso (Scheme.Modules.pullback P.ψ) (pullback_ψ_smul hA) (matInf C.m c) C.Y₁

@[reassoc]
theorem map_π_pullTw₀ :
    (Scheme.Modules.pullback P.ψ).map (cokernel.π (tw₀ C c)) ≫ (pullTw₀ C hA c).hom =
      (pB₀ P C).hom ≫ cokernel.π (tw₀ (pullConfig P C) c) :=
  map_π_pullTwIso _ _ _ _

@[reassoc]
theorem map_π_pullTw₁ :
    (Scheme.Modules.pullback P.ψ).map (cokernel.π (tw₁ C c)) ≫ (pullTw₁ C hA c).hom =
      (pB₁ P C).hom ≫ cokernel.π (tw₁ (pullConfig P C) c) :=
  map_π_pullTwIso _ _ _ _

theorem pullTw_glue :
    ((squareIso P.zero (cokernel (tw₀ C c))).hom ≫
        (Scheme.Modules.pullback P.ψg).map (twGlue C c).hom ≫
          (squareIso P.inf (cokernel (tw₁ C c))).inv) ≫
        (Scheme.Modules.pullback (chart X (T (-1)))).map (pullTw₁ C hA c).hom =
      (Scheme.Modules.pullback (chart X (T 1))).map (pullTw₀ C hA c).hom ≫
        (twGlue (pullConfig P C) c).hom := by
  rw [← cancel_epi ((Scheme.Modules.pullback (chart X (T 1))).map
      ((Scheme.Modules.pullback P.ψ).map (cokernel.π (tw₀ C c)))),
    Category.assoc, Category.assoc,
    reassoc_of% (squareIso_hom_naturality P.zero (cokernel.π (tw₀ C c))),
    ← Functor.map_comp_assoc, map_π_twGlue_hom, Functor.map_comp_assoc,
    ← reassoc_of% (squareIso_inv_naturality P.inf (cokernel.π (tw₁ C c))),
    ← Functor.map_comp (Scheme.Modules.pullback (chart X (T (-1)))), map_π_pullTw₁,
    ← Functor.map_comp_assoc, map_π_pullTw₀, Functor.map_comp_assoc,
    map_π_twGlue_hom (pullConfig P C) c, Functor.map_comp, reassoc_of% (glue2_pull P C)]

/-- **The pull-back of the twist is the twist of the pull-back**, for a `PostMap` over the
coordinate of `𝔸¹`. -/
def Config.Iso.pullTwist :
    Config.Iso (pullConfig P (twistConfig C c)) (twistConfig (pullConfig P C) c) where
  e₀ := pullTw₀ C hA c
  e₁ := pullTw₁ C hA c
  hY₀ := pullTwIso_twEnd (Scheme.Modules.pullback P.ψ) (pullback_ψ_smul hA) (mat C.m c) C.Y₀
  hY₁ := pullTwIso_twEnd (Scheme.Modules.pullback P.ψ) (pullback_ψ_smul hA) (matInf C.m c) C.Y₁
  hglue := by
    rw [pullConfig_glue_hom]
    exact pullTw_glue C hA c

end PullTwist

/-! ### Every `PostMap` is over the coordinate of `𝔸¹` -/

section OverCoord

open SpecLocus PencilFamily PencilChart LaurentPolynomial

variable {X : Over (Spec (.of ℂ))}

instance isDominant_gmTo_T_one : IsDominant (gmTo (T 1)) where
  denseRange := (gmTo (T 1)).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)

instance isSchemeTheoreticallyDominant_gmTo_T_one : IsSchemeTheoreticallyDominant (gmTo (T 1)) :=
  .of_isDominant _

instance isSchemeTheoreticallyDominant_chart_T_one :
    IsSchemeTheoreticallyDominant (chart X (T 1)) :=
  .of_isPullback (isPullback_chart (T 1)).flip

instance quasiCompact_chart_T_one : QuasiCompact (chart X (T 1)) :=
  MorphismProperty.of_isPullback (isPullback_chart (T 1)).flip inferInstance

/-- Two maps of `X × 𝔸¹` to an affine scheme that agree on `X × 𝔾_m` are equal. -/
theorem chart_one_cancel {Y : Scheme.{0}} [IsAffine Y] {f g : fam X ⟶ Y}
    (h : chart X (T 1) ≫ f = chart X (T 1) ≫ g) : f = g := by
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun x =>
    (chart X (T 1)).app_injective ⊤ ?_))
  have := congrArg (fun k => k.appTop.hom x) h
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at this
  exact this

/-- **Every `PostMap` is over the coordinate of `𝔸¹`**: `ψ` and `𝟙` agree on `X × 𝔾_m`, which is
scheme-theoretically dense in `X × 𝔸¹` (flat base change of `𝔾_m ⊆ 𝔸¹`). -/
theorem PostMap.ψ_famA (P : PostMap X) : P.ψ ≫ famA X = famA X := by
  apply chart_one_cancel
  rw [← Category.assoc, ← P.zero, Category.assoc, chart_famA, ← Category.assoc, P.gmA]

variable (X) in
/-- **(Z2) `PullTwist X`**: pull-back along a `PostMap` commutes with the twist. -/
theorem pullTwist : PullTwist X := fun P C c => ⟨Config.Iso.pullTwist C P.ψ_famA c⟩

end OverCoord

end AbelianPetri.Spectral.Reconstruct
