/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.TwoChartSheafSigma
import AbelianPetri.Spectral.PencilChart

/-!
# The product of a scheme over `ℂ` with the double cover `Σ`

For `X : Over (Spec (.of ℂ))` and the double cover `Sigma m hf` of the line
(`Spectral/DoubleCoverScheme.lean`), the scheme `X × Σ` with its two charts, and the charts as
double covers of `X × 𝔸¹ = PencilFamily.fam X`.

## Base change of a morphism (`AbelianPetri.Spectral.ProductSigma`)

* `baseMap x g s hc : pullback x c ⟶ pullback x s` for `g ≫ s = c` (that is `𝟙 × g`), with
  `isPullback_baseMap`, `baseMap_of` (a property stable under base change passes from `g` to
  `baseMap`), `range_baseMap`, `finrank_baseMap`, and the instance that it is an open immersion
  when `g` is.

## `X × Σ`

* `prodSigma X m hf`, `prodChart₀ X f`, `prodChart₁ X m f`, `prodOverlap X f`.
* `κ₀`, `κ₁`, `κ₀₁`: the two charts and the overlap in `X × Σ`, open immersions;
  `range_κ₀_union_range_κ₁` (they cover), `range_κ₀₁` (the overlap is the intersection),
  `overlapTo₀_κ₀`, `overlapTo₁_κ₁`.
* `toFam₀ : prodChart₀ X f ⟶ fam X`, `toFam₁ : prodChart₁ X m f ⟶ fam X`: finite and flat
  (instances), `finrank_toFam₀`, `finrank_toFam₁` (rank two at every point).
* `toFamGm : prodOverlap X f ⟶ famGm X`, with `overlapTo₀_toFam₀` and `overlapTo₁_toFam₁`:
  over the overlap the two charts lie over `chart X (T 1)` and `chart X (T (-1))`.
* `isProper_prodSigma`: `X × Σ` is proper over `ℂ` when `X` is.

## Not proved here

* No sheaf on `X × Σ` is constructed. The relative analogue of `TwoChart.Datum.glued` (from
  quasi-coherent `G₀`, `G₁` on `fam X` with endomorphisms `Y₀² = f`, `Y₁² = f.reflect (2m)` and
  an isomorphism over `famGm X` intertwining `Y₁` with `T⁻ᵐ Y₀`) needs quasi-coherent modules
  over the algebra `𝒪 ⊕ 𝒪 y` on `fam X` as sheaves on the relative spectrum; that equivalence
  was not found in the libraries and is not built here.
* `toFam₀`, `toFam₁` are not shown locally of finite presentation (true by the same base
  change), and `X × Σ → X × ℙ¹` is not introduced.
* The square `κ₀₁ = overlapTo₀ ≫ κ₀ = overlapTo₁ ≫ κ₁` is not stated as an `IsPullback`; the
  statement on points is `range_κ₀₁`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial LaurentPolynomial
open AbelianPetri.Spectral.DoubleCover AbelianPetri.Spectral.PencilChart
open AbelianPetri.PencilFamily

universe u

namespace AbelianPetri.Spectral.ProductSigma

section Base

variable {Xl T Z B : Scheme.{u}} (x : Xl ⟶ B) (g : T ⟶ Z) (s : Z ⟶ B) {c : T ⟶ B}
  (hc : g ≫ s = c)

/-- `𝟙 × g : Xl ×_B T ⟶ Xl ×_B Z`. -/
def baseMap : pullback x c ⟶ pullback x s :=
  pullback.lift (pullback.fst x c) (pullback.snd x c ≫ g) (by
    rw [Category.assoc, hc, pullback.condition])

@[reassoc (attr := simp)]
theorem baseMap_fst : baseMap x g s hc ≫ pullback.fst x s = pullback.fst x c :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseMap_snd : baseMap x g s hc ≫ pullback.snd x s = pullback.snd x c ≫ g :=
  pullback.lift_snd _ _ _

theorem isPullback_baseMap :
    IsPullback (baseMap x g s hc) (pullback.snd x c) (pullback.snd x s) g := by
  subst hc
  refine IsPullback.of_right ?_ (baseMap_snd x g s rfl) (IsPullback.of_hasPullback x s)
  rw [baseMap_fst]
  exact IsPullback.of_hasPullback _ _

theorem baseMap_of (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (h : P g) :
    P (baseMap x g s hc) :=
  P.of_isPullback (isPullback_baseMap x g s hc).flip h

instance [IsOpenImmersion g] : IsOpenImmersion (baseMap x g s hc) :=
  baseMap_of x g s hc @IsOpenImmersion inferInstance

theorem range_baseMap :
    Set.range (baseMap x g s hc) = (pullback.snd x s) ⁻¹' Set.range g := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨pullback.snd x c w, congrArg (fun q : pullback x c ⟶ Z => q w)
      (baseMap_snd x g s hc).symm⟩
  · rintro ⟨t, ht⟩
    have hpb := isPullback_baseMap x g s hc
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z t ht.symm
    refine ⟨hpb.isoPullback.inv w, ?_⟩
    rw [← hw, ← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst]

theorem finrank_baseMap [Flat g] [IsFinite g] (z : ↥(pullback x s)) :
    (baseMap x g s hc).finrank z = g.finrank (pullback.snd x s z) :=
  Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_baseMap x g s hc).flip z

end Base

variable (X : Over (Spec (.of ℂ))) (m : ℕ) {f : ℂ[X]} (hf : f.natDegree ≤ 2 * m)

/-- `X × Σ`. -/
abbrev prodSigma : Scheme.{0} := pullback X.hom (Sigma m hf ↘ Spec (.of ℂ))

/-- The projection `X × Σ → Σ`. -/
abbrev prodSigmaSnd : prodSigma X m hf ⟶ Sigma m hf := pullback.snd _ _

variable (f) in
/-- `X × Spec (Chart₀ f)`. -/
abbrev prodChart₀ : Scheme.{0} :=
  pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f))))

variable (f) in
/-- `X × Spec (Chart₁ m f)`. -/
abbrev prodChart₁ : Scheme.{0} :=
  pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₁ m f))))

variable (f) in
/-- `X × Spec (Overlap f)`. -/
abbrev prodOverlap : Scheme.{0} :=
  pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f))))

/-- The chart `X × Spec (Chart₀ f) ⟶ X × Σ`. -/
def κ₀ : prodChart₀ X f ⟶ prodSigma X m hf := baseMap X.hom (ι₀ m hf) _ (ι₀_over m hf)

/-- The chart `X × Spec (Chart₁ m f) ⟶ X × Σ`. -/
def κ₁ : prodChart₁ X m f ⟶ prodSigma X m hf := baseMap X.hom (ι₁ m hf) _ (ι₁_over m hf)

/-- The overlap `X × Spec (Overlap f) ⟶ X × Σ`. -/
def κ₀₁ : prodOverlap X f ⟶ prodSigma X m hf :=
  baseMap X.hom (overlapChart₀ f ≫ ι₀ m hf) _ (overlap_over m hf)

instance : IsOpenImmersion (κ₀ X m hf) := by unfold κ₀; infer_instance

instance : IsOpenImmersion (κ₁ X m hf) := by unfold κ₁; infer_instance

instance : IsOpenImmersion (κ₀₁ X m hf) := by unfold κ₀₁; infer_instance

theorem range_κ₀ : Set.range (κ₀ X m hf) = prodSigmaSnd X m hf ⁻¹' Set.range (ι₀ m hf) :=
  range_baseMap _ _ _ _

theorem range_κ₁ : Set.range (κ₁ X m hf) = prodSigmaSnd X m hf ⁻¹' Set.range (ι₁ m hf) :=
  range_baseMap _ _ _ _

theorem range_κ₀_union_range_κ₁ : Set.range (κ₀ X m hf) ∪ Set.range (κ₁ X m hf) = Set.univ := by
  rw [range_κ₀, range_κ₁, ← Set.preimage_union, range_ι₀_union_range_ι₁, Set.preimage_univ]

theorem range_κ₀₁ : Set.range (κ₀₁ X m hf) = Set.range (κ₀ X m hf) ∩ Set.range (κ₁ X m hf) := by
  have h : Set.range (overlapChart₀ f ≫ ι₀ m hf) = Set.range (ι₀ m hf) ∩ Set.range (ι₁ m hf) := by
    have h1 := (op01_chartCover m hf).symm.trans (op01_chartCover_eq_inf m hf)
    rw [Scheme.Hom.image_top_eq_opensRange] at h1
    exact congrArg (fun W : (Sigma m hf).Opens => (W : Set (Sigma m hf))) h1
  rw [range_κ₀, range_κ₁, ← Set.preimage_inter, ← h]
  exact range_baseMap _ _ _ _

/-! ### The charts over `X × 𝔸¹` -/

theorem chartMap₀_aff1Str : chartMap₀ f ≫ aff1Str =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f))) := by
  rw [← Spec.map_comp]
  rfl

theorem chartMap₁_aff1Str : chartMap₁ m f ≫ aff1Str =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₁ m f))) := by
  rw [← Spec.map_comp]
  rfl

theorem overlapMap_gmStr : overlapMap f ≫ gmStr =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f))) := by
  rw [← Spec.map_comp]
  rfl

/-- `X × Spec (Chart₀ f) ⟶ X × 𝔸¹`, the double cover over the chart at `0`. -/
def toFam₀ : prodChart₀ X f ⟶ fam X :=
  baseMap X.hom (chartMap₀ f) aff1Str chartMap₀_aff1Str

/-- `X × Spec (Chart₁ m f) ⟶ X × 𝔸¹`, the double cover over the chart at `∞`. -/
def toFam₁ : prodChart₁ X m f ⟶ fam X :=
  baseMap X.hom (chartMap₁ m f) aff1Str (chartMap₁_aff1Str m)

/-- `X × Spec (Overlap f) ⟶ X × 𝔾_m`. -/
def toFamGm : prodOverlap X f ⟶ famGm X :=
  baseMap X.hom (overlapMap f) gmStr overlapMap_gmStr

instance : IsFinite (chartMap₀ f) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

instance : Flat (chartMap₀ f) :=
  Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)

instance : IsFinite (chartMap₁ m f) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

instance : Flat (chartMap₁ m f) :=
  Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)

instance : IsFinite (toFam₀ X (f := f)) :=
  baseMap_of _ _ _ _ @IsFinite inferInstance

instance : Flat (toFam₀ X (f := f)) :=
  baseMap_of _ _ _ _ @Flat inferInstance

instance : IsFinite (toFam₁ X m (f := f)) :=
  baseMap_of _ _ _ _ @IsFinite inferInstance

instance : Flat (toFam₁ X m (f := f)) :=
  baseMap_of _ _ _ _ @Flat inferInstance

/-- `X × Spec (Chart₀ f) → X × 𝔸¹` has rank two at every point. -/
theorem finrank_toFam₀ (z : fam X) : (toFam₀ X (f := f)).finrank z = 2 :=
  (finrank_baseMap X.hom (chartMap₀ f) aff1Str chartMap₀_aff1Str z).trans
    (finrank_chartMap f _)

/-- `X × Spec (Chart₁ m f) → X × 𝔸¹` has rank two at every point. -/
theorem finrank_toFam₁ (z : fam X) : (toFam₁ X m (f := f)).finrank z = 2 :=
  (finrank_baseMap X.hom (chartMap₁ m f) aff1Str (chartMap₁_aff1Str m) z).trans
    (finrank_chartMap _ _)

theorem overlapChart₀_algebraMap : overlapChart₀ f ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) (RingHom.ext fun c =>
    QuadraticAlgebra.ext
      (show toLaurent (Polynomial.C c) = LaurentPolynomial.C c from Polynomial.toLaurent_C c)
      (show toLaurent (0 : ℂ[X]) = 0 from map_zero _))

theorem overlapChart₁_algebraMap : overlapChart₁ m hf ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₁ m f))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Overlap f))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) (RingHom.ext fun c =>
    QuadraticAlgebra.ext
      (show invert (toLaurent (Polynomial.C c)) = LaurentPolynomial.C c by
        rw [Polynomial.toLaurent_C, invert_C])
      (show T (-(m : ℤ)) * invert (toLaurent (0 : ℂ[X])) = 0 by
        rw [map_zero, map_zero, mul_zero]))

/-- `X × Spec (Overlap f) ⟶ X × Spec (Chart₀ f)`. -/
def overlapTo₀ : prodOverlap X f ⟶ prodChart₀ X f :=
  baseMap X.hom (overlapChart₀ f) _ overlapChart₀_algebraMap

/-- `X × Spec (Overlap f) ⟶ X × Spec (Chart₁ m f)`. -/
def overlapTo₁ : prodOverlap X f ⟶ prodChart₁ X m f :=
  baseMap X.hom (overlapChart₁ m hf) _ (overlapChart₁_algebraMap m hf)

theorem overlapTo₀_κ₀ : overlapTo₀ X ≫ κ₀ X m hf = κ₀₁ X m hf := by
  refine pullback.hom_ext ?_ ?_
  · simp [overlapTo₀, κ₀, κ₀₁]
  · simp [overlapTo₀, κ₀, κ₀₁]

theorem overlapTo₁_κ₁ : overlapTo₁ X m hf ≫ κ₁ X m hf = κ₀₁ X m hf := by
  refine pullback.hom_ext ?_ ?_
  · simp [overlapTo₁, κ₁, κ₀₁]
  · simp [overlapTo₁, κ₁, κ₀₁, (isPullback_charts m hf).w]

/-- Over the overlap, the chart at `0` of `X × Σ` lies over `chart X (T 1)`. -/
theorem overlapTo₀_toFam₀ : overlapTo₀ X ≫ toFam₀ X (f := f) = toFamGm X ≫ chart X (T 1) := by
  refine pullback.hom_ext ?_ ?_
  · simp [overlapTo₀, toFam₀, toFamGm]
  · simp only [overlapTo₀, toFam₀, toFamGm, Category.assoc, baseMap_snd, baseMap_snd_assoc,
      chart_famA]
    rw [gmTo_T_one, ← Spec.map_comp, ← Spec.map_comp]
    rfl

/-- Over the overlap, the chart at `∞` of `X × Σ` lies over `chart X (T (-1))`. -/
theorem overlapTo₁_toFam₁ :
    overlapTo₁ X m hf ≫ toFam₁ X m (f := f) = toFamGm X ≫ chart X (T (-1)) := by
  refine pullback.hom_ext ?_ ?_
  · simp [overlapTo₁, toFam₁, toFamGm]
  · simp only [overlapTo₁, toFam₁, toFamGm, Category.assoc, baseMap_snd, baseMap_snd_assoc,
      chart_famA]
    rw [gmTo_T_neg_one, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun q => _ ≫ Spec.map (CommRingCat.ofHom q)) (RingHom.ext fun p =>
      QuadraticAlgebra.ext rfl
        (show T (-(m : ℤ)) * invert (toLaurent (0 : ℂ[X])) = 0 by
          rw [map_zero, map_zero, mul_zero]))

/-- `X × Σ` is proper over `ℂ` when `X` is. -/
theorem isProper_prodSigma [IsProper X.hom] :
    IsProper (pullback.fst X.hom (Sigma m hf ↘ Spec (.of ℂ)) ≫ X.hom) :=
  have : IsProper (Sigma m hf ↘ Spec (.of ℂ)) := isProper_over m hf
  inferInstance

end AbelianPetri.Spectral.ProductSigma
