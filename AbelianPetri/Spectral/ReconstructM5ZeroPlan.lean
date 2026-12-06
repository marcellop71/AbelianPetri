/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Norm

/-!
# `M5ZeroAt`: the plan

`ReconstructM5Norm.M5ZeroAt X L n x` asks, for every M5 pair, for chart isomorphisms `ν₀`, `ν₁`
of the eigen-quotients restricted to `{0} × Spec B_i` that commute with `configZeroGlue`
(`Config.ZeroNormalisation`). It is true as stated, with no sign condition: along `{0} × Σ` the
translated pencil is `P_{N_a}`, and the twisted reference is
`P_{N_a} ⊗ (P_{-N₀} ⊗ P_{N₀}) ⊗ π^* 𝒪(-m) ≅ P_{N_a}` (referee 2026-12-06, §2 second bullet and
§4.2; the fibre hypotheses of `HM5Pair` are not used on the zero section).

The plan replaces "restriction to `{a} × ℙ¹`" by the **constant configuration** at `a`,
`constConfig a C = (a ∘ toUnit × 𝟙)^* C` on `X × ℙ¹`, so that every step is an isomorphism of
configurations over the same `X`, except the comparison along a section (`PtPull`):

* `PtIso C x C' x' f m`: chart isomorphisms of the restrictions of the eigen-quotients to the
  slices `{x} × Spec B_i` and `{x'} × Spec B_i`, commuting with the gluings `ptGlue` (the gluing
  `configZeroGlue` at an arbitrary point); an equivalence relation (`PtIso.refl`, `symm`, `trans`,
  `cast`); `PtIso C η C' η f C.m` is `Config.ZeroNormalisation C C' f`
  (`PtIso.toZeroNormalisation`).
* `nonempty_ptIso_of_configIso`: an isomorphism of configurations gives a `PtIso` at every point
  (proved here: `zeroGlue_hom_naturality`).
* `gPost g`: the `PostMap` `g × 𝟙` for `g : X ⟶ X` over `ℂ` (`transPost a = gPost (translate X a)`
  by `rfl`); `constConfig a C := pullConfig (gPost (toUnit X ≫ a)) C`.
* `matConfig X m c`: the constant configuration `(𝒪², N)` on the chart `l`, `(𝒪², N^∞)` on the
  chart `l'` (`N = mat m c`, `N^∞ = matInf m c`), glued by the identity of `𝒪²`.

## The inputs (each a `Prop`, to be proved in its own file)

* `PtPull X`: `PtIso (pullConfig (gPost g) C) x C (x ≫ g) f m` (pull-back along `g × 𝟙` moves
  the slice; as `ReconstructM5Translate.chartQuotTransIso`, plus the gluing).
* `PullTwist X`, `PullFold X`, `PullComp X`: `pullConfig` commutes with `twistConfig`,
  `foldConfig`, and composes along `gPost` (isomorphisms of configurations).
* `PencilConst X`: for a pencil and a `ℂ`-point `x` off the curve,
  `constConfig x (Config.ofPencil …) ≅ matConfig X m (coeffs m N_x)`, `N_x` the line matrix
  (the identification of the pencil on `{x} × ℙ¹` with `(ℂ[l]², N_x)`, `FibreMatrixLM`).
* `MatTwist X`: for line matrices `N₀`, `N` of type `(f, m)`,
  `twist_N (fold_m (twist_{-N₀} (matConfig N₀))) ≅ matConfig N` — pure algebra:
  `P_{-N₀} ⊗_B P_{N₀} ≅ π^* 𝒪(m)` through `β(v, w) = det(N₀ v, w) + y det(v, w)` (Bezout for the
  entries of `N₀`, which have no common zero), then `P_N ⊗_B 𝒪_Σ ≅ P_N`, on both charts.

## Proved here

* `m5ZeroAt_of_inputs`: `M5ZeroAt X L n x` from the six inputs, and
  `petri_pencils_degree_gMinusOne_of_m5ZeroInputs`: Petri for pencils in degree `g - 1` from
  them; the chain itself is `nonempty_zeroNormalisation_of_inputs`.
* The tools above: `zeroGlue_hom_naturality`, `PtIso` and its equivalence lemmas,
  `nonempty_ptIso_of_configIso`, `gPost`, `matConfig` (with `famO2Glue_rel`), and the
  `rMatHom` lemmas.

## Not proved here

* The six inputs `PtPull`, `PullTwist`, `PullFold`, `PullComp`, `PencilConst`, `MatTwist`.
  `PullFold` and `PullComp` are proved in `ReconstructM5ZeroPull`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial EigenQuotient
open PencilEndRestrict ProductSigma DoubleCover NormaliseOverlap

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

/-! ### Naturality of `zeroGlue` -/

section GenericNat

variable {W M V V₀ V₁ S S₀ S₁ : Scheme.{0}} {c₀ c₁ : M ⟶ W} {p : V ⟶ M} {q₀ : V₀ ⟶ W}
  {q₁ : V₁ ⟶ W} (y₀ : Γ(V₀, ⊤)) (y₁ : Γ(V₁, ⊤)) {o₀ : V ⟶ V₀} {o₁ : V ⟶ V₁}
  (h₀ : p ≫ c₀ = o₀ ≫ q₀) (h₁ : p ≫ c₁ = o₁ ≫ q₁) {z : S ⟶ V} {s₀ : S₀ ⟶ V₀} {s₁ : S₁ ⟶ V₁}
  {a₀ : S ⟶ S₀} {a₁ : S ⟶ S₁} (hz₀ : z ≫ o₀ = a₀ ≫ s₀) (hz₁ : z ≫ o₁ = a₁ ≫ s₁)
  {u u' : Γ(V, ⊤)} (hu : u * u' = 1) (hy : o₀.appTop.hom y₀ = u * o₁.appTop.hom y₁)

/-- **`zeroGlue` is natural** in morphisms of glued pairs. -/
theorem zeroGlue_hom_naturality {G₀ G₁ G₀' G₁' : W.Modules} {Y₀ : G₀ ⟶ G₀}
    {Y₁ : G₁ ⟶ G₁} {Y₀' : G₀' ⟶ G₀'} {Y₁' : G₁' ⟶ G₁'}
    (glue : (Scheme.Modules.pullback c₀).obj G₀ ≅ (Scheme.Modules.pullback c₁).obj G₁)
    (glue' : (Scheme.Modules.pullback c₀).obj G₀' ≅ (Scheme.Modules.pullback c₁).obj G₁')
    {Z : (Scheme.Modules.pullback c₁).obj G₁ ⟶ (Scheme.Modules.pullback c₁).obj G₁}
    {Z' : (Scheme.Modules.pullback c₁).obj G₁' ⟶ (Scheme.Modules.pullback c₁).obj G₁'}
    (hg : (Scheme.Modules.pullback c₀).map Y₀ ≫ glue.hom = glue.hom ≫ Z)
    (hg' : (Scheme.Modules.pullback c₀).map Y₀' ≫ glue'.hom = glue'.hom ≫ Z')
    (hZ : (Scheme.Modules.pullback p).map Z = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y₁) ≫ (globalSmulCenter V u).app _)
    (hZ' : (Scheme.Modules.pullback p).map Z' = (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullback c₁).map Y₁') ≫ (globalSmulCenter V u).app _)
    (e₀ : G₀ ⟶ G₀') (he₀ : Y₀ ≫ e₀ = e₀ ≫ Y₀') (e₁ : G₁ ⟶ G₁') (he₁ : Y₁ ≫ e₁ = e₁ ≫ Y₁')
    (hZe : Z ≫ (Scheme.Modules.pullback c₁).map e₁ = (Scheme.Modules.pullback c₁).map e₁ ≫ Z')
    (H : glue.hom ≫ (Scheme.Modules.pullback c₁).map e₁ =
      (Scheme.Modules.pullback c₀).map e₀ ≫ glue'.hom) :
    (zeroGlue y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy Y₀ Y₁ glue Z hg hZ).hom ≫
        (Scheme.Modules.pullback a₁).map ((Scheme.Modules.pullback s₁).map (map q₁ y₁ e₁ he₁)) =
      (Scheme.Modules.pullback a₀).map ((Scheme.Modules.pullback s₀).map (map q₀ y₀ e₀ he₀)) ≫
        (zeroGlue y₀ y₁ h₀ h₁ hz₀ hz₁ hu hy Y₀' Y₁' glue' Z' hg' hZ').hom := by
  have n₀ := zIso₀_hom_naturality y₀ h₀ hz₀ e₀ he₀
  have hm : map p (o₀.appTop.hom y₀) glue.hom hg ≫
      map p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₁).map e₁) hZe =
    map p (o₀.appTop.hom y₀) ((Scheme.Modules.pullback c₀).map e₀)
        (by rw [← Functor.map_comp, he₀, Functor.map_comp]) ≫
      map p (o₀.appTop.hom y₀) glue'.hom hg' := by
    rw [map_comp, map_comp]
    simp only [H]
  simp only [zeroGlue, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, mapIso, Category.assoc]
  rw [← zIso₁_hom_naturality y₀ y₁ h₁ hz₁ hu hy e₁ he₁ hZ hZ' hZe, ← Functor.map_comp_assoc, hm,
    Functor.map_comp_assoc, ← Category.assoc, ← Category.assoc,
    ← inv_naturality_of_hom _ _ _ _ n₀, Category.assoc, Category.assoc]

end GenericNat

/-! ### The gluing along a slice `{x} × Σ`, and isomorphisms there -/

section Point

variable {X : Over (Spec (.of ℂ))}

/-- The slice `t ↦ (x, t)` of `X × Spec B ⟶ Spec B`. For `x = η` it is `zeroSec`. -/
abbrev ptSec (f : Polynomial ℂ) (x : unitOver ⟶ X) :
    (chartBase f).left ⟶ (X ⊗ chartBase f).left :=
  (lift (toUnit (chartBase f) ≫ x) (𝟙 (chartBase f))).left

/-- The slice `{x} × Spec B₀₁ ⟶ X × Spec B₀₁`. -/
abbrev ptOv (f : Polynomial ℂ) (x : unitOver ⟶ X) :
    (overlapBase f).left ⟶ (X ⊗ overlapBase f).left :=
  (lift (toUnit (overlapBase f) ≫ x) (𝟙 (overlapBase f))).left

theorem ptOv_overlapTo₀ (f : Polynomial ℂ) (x : unitOver ⟶ X) :
    ptOv f x ≫ overlapTo₀ X (f := f) = (ov₀ f).left ≫ ptSec f x :=
  lift_origin_left_comp_baseMap X (ov₀ f) x

theorem ptOv_overlapTo₁ (f : Polynomial ℂ) (m : ℕ) (hf : f.natDegree ≤ 2 * m)
    (x : unitOver ⟶ X) :
    ptOv f x ≫ overlapTo₁ X m hf = (ov₁ m hf).left ≫ ptSec (f.reflect (2 * m)) x :=
  lift_origin_left_comp_baseMap X (ov₁ m hf) x

/-- **The gluing of a configuration along the slice `{x} × Spec B₀₁`** (`configZeroGlue` at an
arbitrary point). -/
def ptGlue (C : Config X) (m : ℕ) (hC : C.m = m) (f : Polynomial ℂ) (hf : f.natDegree ≤ 2 * m)
    (x : unitOver ⟶ X) :
    (Scheme.Modules.pullback (ov₀ f).left).obj
        ((Scheme.Modules.pullback (ptSec f x)).obj (chartQuot X f C.G₀ C.Y₀)) ≅
      (Scheme.Modules.pullback (ov₁ m hf).left).obj
        ((Scheme.Modules.pullback (ptSec (f.reflect (2 * m)) x)).obj
          (chartQuot X (f.reflect (2 * m)) C.G₁ C.Y₁)) :=
  zeroGlue (chartY X f) (chartY X (f.reflect (2 * m))) (overlapTo₀_toFam₀ X).symm
    (overlapTo₁_toFam₁ X m hf).symm (ptOv_overlapTo₀ f x) (ptOv_overlapTo₁ f m hf x)
    (gmUnit_mul_neg f m) (overlap_chartY_eq f m hf) C.Y₀ C.Y₁ C.glue (ovY C) (map_Y₀_glue C)
    (pullback_ovY f C m hC)

theorem configZeroGlue_eq_ptGlue [GrpObj X] (C : Config X) (m : ℕ) (hC : C.m = m)
    (f : Polynomial ℂ) (hf : f.natDegree ≤ 2 * m) :
    configZeroGlue C m hC f hf = ptGlue C m hC f hf η[X] := rfl

/-- **An isomorphism along two slices**: chart isomorphisms of the restrictions of the
eigen-quotients of `C` to `{x} × Spec B_i` and of `C'` to `{x'} × Spec B_i`, commuting with the
two gluings `ptGlue` (the charts of one isomorphism on `Σ`). -/
structure PtIso (C : Config X) (x : unitOver ⟶ X) (C' : Config X) (x' : unitOver ⟶ X)
    (f : Polynomial ℂ) (m : ℕ) where
  /-- The order of `C`. -/
  hC : C.m = m
  /-- The order of `C'`. -/
  hC' : C'.m = m
  /-- The degree bound of the overlap. -/
  hf : f.natDegree ≤ 2 * m
  /-- The chart `l`. -/
  ν₀ : (Scheme.Modules.pullback (ptSec f x)).obj (chartQuot X f C.G₀ C.Y₀) ≅
    (Scheme.Modules.pullback (ptSec f x')).obj (chartQuot X f C'.G₀ C'.Y₀)
  /-- The chart `l'`. -/
  ν₁ : (Scheme.Modules.pullback (ptSec (f.reflect (2 * m)) x)).obj
      (chartQuot X (f.reflect (2 * m)) C.G₁ C.Y₁) ≅
    (Scheme.Modules.pullback (ptSec (f.reflect (2 * m)) x')).obj
      (chartQuot X (f.reflect (2 * m)) C'.G₁ C'.Y₁)
  /-- `ν₀`, `ν₁` commute with the gluings. -/
  compat : (ptGlue C m hC f hf x).hom ≫ (Scheme.Modules.pullback (ov₁ m hf).left).map ν₁.hom =
    (Scheme.Modules.pullback (ov₀ f).left).map ν₀.hom ≫ (ptGlue C' m hC' f hf x').hom

namespace PtIso

variable {f : Polynomial ℂ} {m : ℕ}

/-- Reflexivity. -/
def refl (C : Config X) (x : unitOver ⟶ X) (hC : C.m = m) (hf : f.natDegree ≤ 2 * m) :
    PtIso C x C x f m where
  hC := hC
  hC' := hC
  hf := hf
  ν₀ := Iso.refl _
  ν₁ := Iso.refl _
  compat := by
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- Symmetry. -/
def symm {C C' : Config X} {x x' : unitOver ⟶ X} (e : PtIso C x C' x' f m) :
    PtIso C' x' C x f m where
  hC := e.hC'
  hC' := e.hC
  hf := e.hf
  ν₀ := e.ν₀.symm
  ν₁ := e.ν₁.symm
  compat := by
    have := inv_naturality_of_hom ((Scheme.Modules.pullback (ov₀ f).left).mapIso e.ν₀)
      ((Scheme.Modules.pullback (ov₁ m e.hf).left).mapIso e.ν₁) _ _ e.compat
    simpa only [Functor.mapIso_inv, Iso.symm_hom] using this

/-- Transitivity. -/
def trans {C C' C'' : Config X} {x x' x'' : unitOver ⟶ X} (e : PtIso C x C' x' f m)
    (e' : PtIso C' x' C'' x'' f m) : PtIso C x C'' x'' f m where
  hC := e.hC
  hC' := e'.hC'
  hf := e.hf
  ν₀ := e.ν₀ ≪≫ e'.ν₀
  ν₁ := e.ν₁ ≪≫ e'.ν₁
  compat := by
    rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Functor.map_comp, reassoc_of% e.compat,
      e'.compat, Category.assoc]

/-- Transport along an equality of the second point. -/
def cast {C C' : Config X} {x x' x'' : unitOver ⟶ X} (h : x' = x'') (e : PtIso C x C' x' f m) :
    PtIso C x C' x'' f m :=
  h ▸ e

/-- **At the origin, `PtIso` is `Config.ZeroNormalisation`.** -/
def toZeroNormalisation [GrpObj X] {C C' : Config X} (e : PtIso C η[X] C' η[X] f C.m) :
    Config.ZeroNormalisation C C' f where
  hm := e.hC'.symm
  hf := e.hf
  ν₀ := e.ν₀
  ν₁ := e.ν₁
  compat := e.compat

theorem nonempty_zeroNormalisation [GrpObj X] {C C' : Config X} (e : PtIso C η[X] C' η[X] f m) :
    Nonempty (Config.ZeroNormalisation C C' f) := by
  obtain ⟨hC, hC', hf, ν₀, ν₁, compat⟩ := e
  subst hC
  exact ⟨toZeroNormalisation ⟨rfl, hC', hf, ν₀, ν₁, compat⟩⟩

end PtIso

/-- **An isomorphism of configurations gives isomorphisms along every slice.** -/
theorem nonempty_ptIso_of_configIso {C C' : Config X} (e : Config.Iso C C') (x : unitOver ⟶ X)
    (f : Polynomial ℂ) (m : ℕ) (hC : C.m = m) (hC' : C'.m = m) (hf : f.natDegree ≤ 2 * m) :
    Nonempty (PtIso C x C' x f m) := by
  have hm : C.m = C'.m := hC.trans hC'.symm
  refine ⟨{ hC := hC, hC' := hC', hf := hf
            ν₀ := (Scheme.Modules.pullback (ptSec f x)).mapIso
              (mapIso (toFam₀ X (f := f)) (chartY X f) e.e₀ e.hY₀)
            ν₁ := (Scheme.Modules.pullback (ptSec (f.reflect (2 * m)) x)).mapIso
              (mapIso (toFam₀ X (f := f.reflect (2 * m))) (chartY X (f.reflect (2 * m))) e.e₁
                e.hY₁)
            compat := ?_ }⟩
  exact zeroGlue_hom_naturality (chartY X f) (chartY X (f.reflect (2 * m)))
    (overlapTo₀_toFam₀ X).symm (overlapTo₁_toFam₁ X m hf).symm (ptOv_overlapTo₀ f x)
    (ptOv_overlapTo₁ f m hf x) (gmUnit_mul_neg f m) (overlap_chartY_eq f m hf) C.glue C'.glue
    (map_Y₀_glue C) (map_Y₀_glue C') (pullback_ovY f C m hC) (pullback_ovY f C' m hC')
    e.e₀.hom e.hY₀ e.e₁.hom e.hY₁ (ovY_comm hm e.e₁.hom e.hY₁) e.hglue

end Point

/-! ### Pull-back along `g × 𝟙`, constant configurations -/

section Post

variable {X : Over (Spec (.of ℂ))}

/-- `g × 𝟙` on `X × 𝔸¹` and on `X × 𝔾_m`, for `g : X ⟶ X` over `ℂ`. -/
def gPost (g : X ⟶ X) : PostMap X where
  ψ := pullback.lift (famX X ≫ g.left) (famA X)
    (by rw [Category.assoc, Over.w g, pullback.condition])
  ψg := pullback.lift (famGmX X ≫ g.left) (famGmA X)
    (by rw [Category.assoc, Over.w g, pullback.condition])
  zero := by
    apply pullback.hom_ext
    · simp only [Category.assoc, chart_famX, pullback.lift_fst, chart_famX_assoc]
    · simp only [Category.assoc, chart_famA, pullback.lift_snd, pullback.lift_snd_assoc]
  inf := by
    apply pullback.hom_ext
    · simp only [Category.assoc, chart_famX, pullback.lift_fst, chart_famX_assoc]
    · simp only [Category.assoc, chart_famA, pullback.lift_snd, pullback.lift_snd_assoc]
  gmA := pullback.lift_snd _ _ _

theorem transPost_eq_gPost [GrpObj X] (a : unitOver ⟶ X) :
    transPost a = gPost (translate X a) := rfl

/-- **The constant configuration at `a`**: `C` restricted to `{a} × ℙ¹`, pulled back to
`X × ℙ¹` along the projection. -/
abbrev constConfig (a : unitOver ⟶ X) (C : Config X) : Config X :=
  pullConfig (gPost (toUnit X ≫ a)) C

theorem eta_comp_translate [GrpObj X] (a : unitOver ⟶ X) : η[X] ≫ translate X a = a := by
  rw [KL.comp_translate]
  have h : (1 : unitOver ⟶ X) = η[X] := by
    rw [Hom.one_def, toUnit_unique (toUnit unitOver) (𝟙 _), Category.id_comp]
  rw [← h, one_mul]

theorem comp_toUnit_comp (x a : unitOver ⟶ X) : x ≫ toUnit X ≫ a = a := by
  rw [← Category.assoc, toUnit_unique (x ≫ toUnit X) (𝟙 _), Category.id_comp]

end Post

/-! ### The constant matrix configuration -/

section Mat

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {K : Type*} [CommRing K] [Linear K 𝒞]

theorem rMatHom_eq_twMat (M : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    rMatHom M G = twMat M (0 : G ⟶ G) := by
  simp only [rMatHom, twMat, sub_zero]

theorem rMatHom_smul (u : K) (M : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    rMatHom (u • M) G = u • rMatHom M G := by
  rw [rMatHom_eq_twMat, rMatHom_eq_twMat, ← twMat_smul, smul_zero]

theorem rMatHom_naturality (M : Matrix (Fin 2) (Fin 2) K) {G G' : 𝒞} (e : G ⟶ G') :
    rMatHom M G ≫ biprod.map e e = biprod.map e e ≫ rMatHom M G' := by
  rw [rMatHom_eq_twMat, rMatHom_eq_twMat]
  exact twMat_naturality M e (by rw [zero_comp, comp_zero])

variable {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [HasBinaryBiproducts 𝒟]
  {B : Type*} [CommRing B] [Linear B 𝒟]

theorem map_rMatHom (F : 𝒞 ⥤ 𝒟) [F.Additive] (χ : K →+* B)
    (hF : ∀ (a : K) {M N : 𝒞} (u : M ⟶ N), F.map (a • u) = χ a • F.map u)
    (M : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    F.map (rMatHom M G) ≫ F.biprodComparison G G =
      F.biprodComparison G G ≫ rMatHom (M.map χ) (F.obj G) := by
  rw [rMatHom_eq_twMat, rMatHom_eq_twMat, map_twMat F χ hF, F.map_zero]

end Mat

section MatConfig

variable (X : Over (Spec (.of ℂ)))

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- `𝒪` on `X × 𝔸¹`, pulled back from `X`. -/
abbrev famO : (fam X).Modules :=
  (Scheme.Modules.pullback (famX X)).obj (SheafOfModules.unit X.left.ringCatSheaf)

theorem chart_famX_eq : chart X (T 1) ≫ famX X = chart X (T (-1)) ≫ famX X := by
  rw [chart_famX, chart_famX]

/-- The two pull-backs of `famO` to `X × 𝔾_m` agree (both are pulled back from `X`). -/
def famOGlue : (Scheme.Modules.pullback (chart X (T 1))).obj (famO X) ≅
    (Scheme.Modules.pullback (chart X (T (-1)))).obj (famO X) :=
  (Scheme.Modules.pullbackComp (chart X (T 1)) (famX X)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (chart_famX_eq X)).app _ ≪≫
      ((Scheme.Modules.pullbackComp (chart X (T (-1))) (famX X)).app _).symm

/-- The identity gluing of `𝒪²`. -/
def famO2Glue : (Scheme.Modules.pullback (chart X (T 1))).obj (famO X ⊞ famO X) ≅
    (Scheme.Modules.pullback (chart X (T (-1)))).obj (famO X ⊞ famO X) :=
  (Scheme.Modules.pullback (chart X (T 1))).mapBiprod _ _ ≪≫
    biprod.mapIso (famOGlue X) (famOGlue X) ≪≫
      ((Scheme.Modules.pullback (chart X (T (-1)))).mapBiprod _ _).symm

instance : (famO X ⊞ famO X).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod _ _
    (Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _)
    (Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _)

theorem famO2Glue_rel (m : ℕ) (c : Fin (dim m) → ℂ) :
    (famO2Glue X).hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
        (rMatHom (matInf m c) (famO X)) ≫ (famO2Glue X).inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) •
        (Scheme.Modules.pullback (chart X (T 1))).map (rMatHom (mat m c) (famO X)) := by
  have h1 := map_rMatHom (Scheme.Modules.pullback (chart X (T 1))) (chartZero ℂ)
    (fun a _ _ u => pullback_chart_one_smul a u) (mat m c) (famO X)
  have h2 := map_rMatHom (Scheme.Modules.pullback (chart X (T (-1)))) (chartInf ℂ)
    (fun a _ _ u => pullback_chart_neg_one_smul a u) (matInf m c) (famO X)
  rw [mat_map_chartZero] at h1
  rw [matInf_map_chartInf, rMatHom_smul] at h2
  have e1 : (Scheme.Modules.pullback (chart X (T 1))).biprodComparison (famO X) (famO X) =
      ((Scheme.Modules.pullback (chart X (T 1))).mapBiprod (famO X) (famO X)).hom := rfl
  have e2 : (Scheme.Modules.pullback (chart X (T (-1)))).biprodComparison (famO X) (famO X) =
      ((Scheme.Modules.pullback (chart X (T (-1)))).mapBiprod (famO X) (famO X)).hom := rfl
  rw [e1, ← Iso.eq_comp_inv, Category.assoc] at h1
  rw [e2, ← Iso.eq_comp_inv, Category.assoc] at h2
  have hn := rMatHom_naturality (matGm m c) (famOGlue X).hom
  simp only [famO2Glue, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    biprod.mapIso_hom, biprod.mapIso_inv, Category.assoc]
  rw [h2, h1]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% hn, biprod_map_comp_map_assoc]
  have hid : biprod.map ((famOGlue X).hom ≫ (famOGlue X).inv)
      ((famOGlue X).hom ≫ (famOGlue X).inv) = 𝟙 _ := by
    apply biprod.hom_ext <;> simp
  rw [hid, Category.id_comp]

/-- **The constant matrix configuration** `(𝒪², N)`, `N = mat m c` on the chart `l` and
`N^∞ = matInf m c` on the chart `l'`, glued by the identity of `𝒪²`. On `X × ℙ¹` it is the
pull-back of `π_* P_N` from `ℙ¹`, `P_N = coker(N - y)` on `Σ : y² = f` when `N² = f`. -/
def matConfig (m : ℕ) (c : Fin (dim m) → ℂ) : Config X where
  G₀ := famO X ⊞ famO X
  G₁ := famO X ⊞ famO X
  Y₀ := rMatHom (mat m c) (famO X)
  Y₁ := rMatHom (matInf m c) (famO X)
  glue := famO2Glue X
  m := m
  rel := famO2Glue_rel X m c
  qc₀ := inferInstance
  qc₁ := inferInstance
  ft₀ :=
    have : (famO X).IsFiniteType := Stacks.Modules.isFiniteType_pullback _ _ inferInstance
    finiteType_biprod _ _

end MatConfig

/-! ### The inputs -/

section Inputs

variable (X : Over (Spec (.of ℂ)))

/-- **(Z1) Pull-back along `g × 𝟙` moves the slice**: the eigen-quotients of `(g × 𝟙)^* C`
along `{x} × Σ` are those of `C` along `{g x} × Σ`, compatibly with the gluings. -/
def PtPull : Prop :=
  ∀ (g : X ⟶ X) (x : unitOver ⟶ X) (C : Config X) (f : Polynomial ℂ) (m : ℕ) (_hC : C.m = m)
    (_hf : f.natDegree ≤ 2 * m), Nonempty (PtIso (pullConfig (gPost g) C) x C (x ≫ g) f m)

/-- **(Z2) Pull-back commutes with the `N`-twist.** -/
def PullTwist : Prop :=
  ∀ (P : PostMap X) (C : Config X) (c : Fin (dim C.m) → ℂ),
    Nonempty (Config.Iso (pullConfig P (twistConfig C c)) (twistConfig (pullConfig P C) c))

/-- **(Z2) Pull-back commutes with the fold.** -/
def PullFold : Prop :=
  ∀ (P : PostMap X) (C : Config X) (k : ℤ),
    Nonempty (Config.Iso (pullConfig P (foldConfig C k)) (foldConfig (pullConfig P C) k))

/-- **(Z2) Pull-backs along `g × 𝟙` compose.** -/
def PullComp : Prop :=
  ∀ (g g' : X ⟶ X) (C : Config X),
    Nonempty (Config.Iso (pullConfig (gPost g') (pullConfig (gPost g) C))
      (pullConfig (gPost (g' ≫ g)) C))

/-- **(Z1) The pencil on `{x} × ℙ¹`**: for `x` off the curve and a basis of `E(x)`, the constant
configuration of the pencil at `x` is the matrix configuration of its line matrix. -/
def PencilConst [LocallyOfFiniteType X.hom] : Prop :=
  ∀ {E Q : X.left.Modules} [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q)
    (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (m : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily φ q)).IsFiniteType)
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U) (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q))
    (b : Module.Basis (Fin 2) ℂ (FibreLine.fibreAt x E)),
    Nonempty (Config.Iso
      (constConfig (Over.homMk x hx) (Config.ofPencil φ q hQ h h' Y₀ Y₁ m rel hft))
      (matConfig X m (coeffs m (FibreMatrix.lineMatrix φ q x hx U hxU hU hQ h h' b Y₀))))

/-- **(Z3) The algebra on `Σ`**: for line matrices `N₀`, `N` of type `(f, m)`,
`twist_N (fold_m (twist_{-N₀} (𝒪², N₀))) ≅ (𝒪², N)` — on `Σ`,
`P_N ⊗ P_{-N₀} ⊗ P_{N₀} ⊗ π^* 𝒪(-m) ≅ P_N` through `β(v, w) = det(N₀ v, w) + y det(v, w)`. -/
def MatTwist : Prop :=
  ∀ (f : Polynomial ℂ) (m : ℕ) (N₀ N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)),
    FibreMatrix.IsLineMatrix f m N₀ → FibreMatrix.IsLineMatrix f m N →
    Nonempty (Config.Iso
      (twistConfig (foldConfig (twistConfig (matConfig X m (coeffs m N₀)) (coeffs m (-N₀))) m)
        (coeffs m N))
      (matConfig X m (coeffs m N)))

end Inputs

/-! ### Assembly -/

section Assembly

variable {X : Over (Spec (.of ℂ))} [GrpObj X]

/-- **The normalisation on `{0} × Σ` for configurations**: from the inputs and the two
identifications of the constant configurations at `a` and `a₀` with matrix configurations. -/
theorem nonempty_zeroNormalisation_of_inputs (hPt : PtPull X) (hTw : PullTwist X)
    (hFo : PullFold X) (hCo : PullComp X) (hMT : MatTwist X) (P' P₀ : Config X)
    (hm : P'.m = P₀.m) (a a₀ : unitOver ⟶ X) (f : Polynomial ℂ) (hf : f.natDegree ≤ 2 * P₀.m)
    (N₀ Na : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hN₀ : FibreMatrix.IsLineMatrix f P₀.m N₀)
    (hNa : FibreMatrix.IsLineMatrix f P₀.m Na)
    (a' : unitOver ⟶ X) (ha : a = a')
    (e : Config.Iso (constConfig a' P') (matConfig X P₀.m (coeffs P₀.m Na)))
    (e₀ : Config.Iso (constConfig a₀ P₀) (matConfig X P₀.m (coeffs P₀.m N₀))) :
    Nonempty (Config.ZeroNormalisation (translateConfig a P')
      (twistConfig (refConfig P₀ a₀ N₀) (coeffs P₀.m Na)) f) := by
  subst ha
  -- the translated pencil along `{0} × Σ` is the constant configuration at `a`
  obtain ⟨l1⟩ := hPt (translate X a) η[X] P' f P₀.m hm hf
  have l1' : PtIso (translateConfig a P') η[X] P' a f P₀.m := l1.cast (eta_comp_translate a)
  obtain ⟨l2⟩ := hPt (toUnit X ≫ a) η[X] P' f P₀.m hm hf
  have l2' : PtIso P' a (constConfig a P') η[X] f P₀.m :=
    (l2.cast (comp_toUnit_comp η[X] a)).symm
  obtain ⟨l3⟩ := nonempty_ptIso_of_configIso e η[X] f P₀.m hm rfl hf
  -- the algebra on `Σ`
  obtain ⟨eM⟩ := hMT f P₀.m N₀ Na hN₀ hNa
  obtain ⟨l4⟩ := nonempty_ptIso_of_configIso eM.symm η[X] f P₀.m rfl rfl hf
  -- the reference: its twists are the constant configuration of the twisted reference
  have hg : (toUnit X ≫ η[X]) ≫ translate X a₀ = toUnit X ≫ a₀ := by
    rw [Category.assoc, eta_comp_translate]
  obtain ⟨c1⟩ := hCo (translate X a₀) (toUnit X ≫ η[X]) P₀
  have c1' : Config.Iso (pullConfig (gPost (toUnit X ≫ η[X])) (translateConfig a₀ P₀))
      (pullConfig (gPost (toUnit X ≫ a₀)) P₀) := by
    rw [← hg]
    exact c1
  obtain ⟨t1⟩ := hTw (gPost (toUnit X ≫ η[X])) (translateConfig a₀ P₀) (coeffs P₀.m (-N₀))
  obtain ⟨f1⟩ := hFo (gPost (toUnit X ≫ η[X]))
    (twistConfig (translateConfig a₀ P₀) (coeffs P₀.m (-N₀))) P₀.m
  obtain ⟨t2⟩ := hTw (gPost (toUnit X ≫ η[X])) (refConfig P₀ a₀ N₀) (coeffs P₀.m Na)
  have E : Config.Iso
      (twistConfig (foldConfig (twistConfig (matConfig X P₀.m (coeffs P₀.m N₀))
        (coeffs P₀.m (-N₀))) P₀.m) (coeffs P₀.m Na))
      (pullConfig (gPost (toUnit X ≫ η[X]))
        (twistConfig (refConfig P₀ a₀ N₀) (coeffs P₀.m Na))) :=
    ((((((e₀.symm.trans c1'.symm).twist (coeffs P₀.m (-N₀)) (coeffs P₀.m (-N₀)) rfl rfl).trans
      t1.symm).fold P₀.m).trans f1.symm).twist (coeffs P₀.m Na) (coeffs P₀.m Na) rfl rfl).trans
      t2.symm
  obtain ⟨l5⟩ := nonempty_ptIso_of_configIso E η[X] f P₀.m rfl rfl hf
  obtain ⟨l6⟩ := hPt (toUnit X ≫ η[X]) η[X]
    (twistConfig (refConfig P₀ a₀ N₀) (coeffs P₀.m Na)) f P₀.m rfl hf
  exact (l1'.trans (l2'.trans (l3.trans (l4.trans (l5.trans
    (l6.cast (comp_toUnit_comp η[X] η[X]))))))).nonempty_zeroNormalisation

end Assembly


section Target

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open SpectralTypesAssembly FibreMatrix FibreLine

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- **`M5ZeroAt` from the six inputs.** -/
theorem m5ZeroAt_of_inputs (hPt : PtPull X) (hTw : PullTwist X) (hFo : PullFold X)
    (hCo : PullComp X) (hPC : PencilConst X) (hMT : MatTwist X) (x : X.left) :
    M5ZeroAt X L n x := by
  intro i P₀ hT₀ P hT f f₁ b₀ b₁ hNF hmon _ _ hft _ _ hft' x₀ hx₀ U₀ hxU₀ hU₀ β
    c₀ c₁ hc b₀' b₁' hb hfib₀ hfib₁ a U hxU hU b
  have hNa := lineMatrix_lmE hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2 P.j
    P.q P.w P.hS P.φ P.hq P.hφ P.hdeg P.hg P.hQ P.hepi P.hepi' b₀' f b₁' f₁ i.1 hb.1 hb.2.1
    hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.2.2.2 a.left (Over.w a) U hxU hU b
  have hN₀ := lineMatrix_lmE hdim hamp n hn hh0 hNS P₀.t P₀.D P₀.K P₀.hKc P₀.s P₀.hD P₀.hs P₀.h2
    P₀.j P₀.q P₀.w P₀.hS P₀.φ P₀.hq P₀.hφ P₀.hdeg P₀.hg P₀.hQ P₀.hepi P₀.hepi' c₀ f c₁ f₁ i.1
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.2.2.2 x₀ hx₀ U₀ hxU₀ (hU₀ _) β
  obtain ⟨e⟩ := hPC P.φ P.q P.hQ P.hepi P.hepi' (endLin (R := Polynomial ℂ) _ (b₀' 1))
    (endLin (R := Polynomial ℂ) _ (b₁' 1)) i.1 hb.2.2.2.2.2.2.2 hft' a.left (Over.w a) U hxU hU b
  obtain ⟨e₀⟩ := hPC P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi' (endLin (R := Polynomial ℂ) _ (c₀ 1))
    (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1 hc.2.2.2.2.2.2.2 hft x₀ hx₀ U₀ hxU₀ (hU₀ _) β
  have E1 : Nonempty (Config.ZeroNormalisation
      (translateConfig a (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi'
        (endLin (R := Polynomial ℂ) _ (b₀' 1)) (endLin (R := Polynomial ℂ) _ (b₁' 1)) i.1
        hb.2.2.2.2.2.2.2 hft'))
      (twistConfig (refConfig (Config.ofPencil P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi'
          (endLin (R := Polynomial ℂ) _ (c₀ 1)) (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1
          hc.2.2.2.2.2.2.2 hft) (Over.homMk x₀ hx₀)
          (lineMatrix P₀.φ P₀.q x₀ hx₀ U₀ hxU₀ (hU₀ _) P₀.hQ P₀.hepi P₀.hepi' β
            (endLin (R := Polynomial ℂ) _ (c₀ 1))))
        (coeffs i.1 (lineMatrix P.φ P.q a.left (Over.w a) U hxU hU P.hQ P.hepi P.hepi' b
          (endLin (R := Polynomial ℂ) _ (b₀' 1))))) f) :=
    nonempty_zeroNormalisation_of_inputs hPt hTw hFo hCo hMT
      (Config.ofPencil P.φ P.q P.hQ P.hepi P.hepi' (endLin (R := Polynomial ℂ) _ (b₀' 1))
        (endLin (R := Polynomial ℂ) _ (b₁' 1)) i.1 hb.2.2.2.2.2.2.2 hft')
      (Config.ofPencil P₀.φ P₀.q P₀.hQ P₀.hepi P₀.hepi' (endLin (R := Polynomial ℂ) _ (c₀ 1))
        (endLin (R := Polynomial ℂ) _ (c₁ 1)) i.1 hc.2.2.2.2.2.2.2 hft) rfl a (Over.homMk x₀ hx₀) f
      hb.2.2.2.2.2.1
      (lineMatrix P₀.φ P₀.q x₀ hx₀ U₀ hxU₀ (hU₀ _) P₀.hQ P₀.hepi P₀.hepi' β
        (endLin (R := Polynomial ℂ) _ (c₀ 1)))
      (lineMatrix P.φ P.q a.left (Over.w a) U hxU hU P.hQ P.hepi P.hepi' b
        (endLin (R := Polynomial ℂ) _ (b₀' 1))) hN₀ hNa _ (Over.homMk_eta a (Over.w a)).symm
      e e₀
  exact E1

/-- **Petri for pencils in degree `g - 1` from the six inputs.** -/
theorem petri_pencils_degree_gMinusOne_of_m5ZeroInputs (hPt : PtPull X) (hTw : PullTwist X)
    (hFo : PullFold X) (hCo : PullComp X) (hPC : PencilConst X) (hMT : MatTwist X) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_pencils_degree_gMinusOne_of_m5Zero hdim hamp hn hh0 hNS fun x _ =>
    m5ZeroAt_of_inputs hdim hamp hn hh0 hNS hPt hTw hFo hCo hPC hMT x

end Target

end AbelianPetri.Spectral.Reconstruct
