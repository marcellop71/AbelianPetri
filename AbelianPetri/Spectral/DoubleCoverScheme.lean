/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.DoubleCover
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-!
# The double cover `y² = f(l)` of the projective line, as a scheme

`Spectral/DoubleCover.lean` gives the curve `Σ = Σ_{m,f}` (`deg f ≤ 2m`) by its two chart rings
and the overlap ring. Here the three affine schemes are glued to one scheme, with its morphism to
the projective line of Stacks (`AlgebraicGeometry.projectiveLine`, glued from the same two charts
of the line by the same inversion).

Throughout `k` is a field, `m : ℕ`, `f : k[X]` and `hf : f.natDegree ≤ 2 * m`.

## The scheme

* `glueData m hf`, `Sigma m hf : Scheme`: `Spec (Chart₀ f)` and `Spec (Chart₁ m f)` glued along
  `Spec (Overlap f)` by `overlapChart₀ f`, `overlapChart₁ m hf` (the `Spec` of `toOverlap₀`,
  `toOverlap₁`; open immersions since the overlap ring is a localisation of each chart ring).
* `ι₀ m hf`, `ι₁ m hf`: the two charts, open immersions; `range_ι₀_union_range_ι₁` (they cover);
  `isPullback_charts` (their intersection is the overlap).
* `desc`, `ι₀_desc`, `ι₁_desc`, `hom_ext`: a morphism out of `Σ` is a pair of morphisms on the
  charts agreeing on the overlap.

## The morphism to the line

* `pi m hf : Sigma m hf ⟶ projectiveLine k`, with `ι₀_pi`, `ι₁_pi`.
* `pi_preimage_X`, `pi_preimage_Y`, `isPullback_chart₀`, `isPullback_chart₁`: over each chart of
  the line, `π` is `Spec (Chart) ⟶ Spec k[X]`.
* `pi_of_charts`: a property local on the target holds for `π` if it holds for the two chart
  maps. Hence `pi_isFinite`, `pi_flat`, `pi_locallyOfFinitePresentation`, and
  `finrank_pi : (pi m hf).finrank y = 2` for every `y` (Mathlib's rank of a finite flat
  morphism): `π` is finite locally free of rank two. `pi_surjective`.

## `Σ` over `k`

* The instance `(Sigma m hf).Over (Spec (.of k))` is `π` followed by the structure morphism of
  the line; `ι₀_over`, `ι₁_over`: on the charts it is the `Spec` of `k → Chart`.
* `isProper_over` (so `Σ` is separated, of finite type, universally closed over `k`),
  `isSeparated_over`, and the instances `IsLocallyNoetherian`, `CompactSpace`, `IsNoetherian`,
  `Scheme.IsSeparated` for `Sigma m hf`.
* `topologicalKrullDim_sigma : topologicalKrullDim (Sigma m hf) = 1`.
* `sigma_isReduced` (`2 ≠ 0`, `f ≠ 0`); `sigma_irreducibleSpace` (`f` not a square);
  `sigma_isIntegral_iff : IsIntegral (Sigma m hf) ↔ ¬ IsSquare f` (`2 ≠ 0`).

## The involution

* `tauHom m hf`, `tauIso m hf`: `y ↦ -y`, glued from `tau` on the charts; `tauHom_tauHom`,
  `tauHom_pi` (`τ` is an automorphism over the line), and `τ` is a morphism over `Spec k`.

## Not proved here

* `m ≥ 1` and `f ≠ 0` are not assumed where they are not needed: for `f = 0` the scheme is the
  non-reduced double line, and everything except `sigma_isReduced`, `sigma_isIntegral_iff` holds.
* "Finite locally free of rank two" is stated as `IsFinite`, `Flat`,
  `LocallyOfFinitePresentation` and `finrank = 2`; no statement that `π_* 𝒪_Σ` is a locally free
  `𝒪`-module of rank two, and no isomorphism `π_* 𝒪_Σ ≅ 𝒪 ⊕ 𝒪(-m)` of sheaves on the line.
* Not proved: `Σ ⧸ τ = ℙ¹` (that the invariants of `τ` in `π_* 𝒪_Σ` are `𝒪`; the chartwise
  statement is `tau_eq_self_iff` of `Spectral/DoubleCover.lean`), geometric integrality,
  smoothness when `f` is separable of degree `2m` or `2m - 1`, the arithmetic genus as a
  statement on the scheme (see `Spectral/DoubleCoverSchemeCohomology.lean` for cohomology).
* No quasi-coherent sheaf on `Sigma m hf` is constructed from a `LineGluing` with `SheafData`.
* One instance (`pi_isFinite`) is found with
  `set_option backward.isDefEq.respectTransparency.types false`, as Mathlib does for the same
  class `HasAffineProperty @IsFinite _`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial LaurentPolynomial QuadraticAlgebra

universe u

namespace AbelianPetri.Spectral.DoubleCover

variable {k : Type u} [Field k] (m : ℕ) {f : k[X]} (hf : f.natDegree ≤ 2 * m)

variable (f) in
/-- The overlap as an open subscheme of the chart at `0`. -/
abbrev overlapChart₀ : Spec (.of (Overlap f)) ⟶ Spec (.of (Chart₀ f)) :=
  Spec.map (CommRingCat.ofHom (toOverlap₀ f))

/-- The overlap as an open subscheme of the chart at `∞`. -/
abbrev overlapChart₁ : Spec (.of (Overlap f)) ⟶ Spec (.of (Chart₁ m f)) :=
  Spec.map (CommRingCat.ofHom (toOverlap₁ m hf))

instance : IsOpenImmersion (overlapChart₀ f) := by
  let _ := (toOverlap₀ f).toAlgebra
  have := isLocalization_away₀ f.natDegree (f := f) (by lia)
  exact IsOpenImmersion.of_isLocalization (algebraMap k[X] (Chart₀ f) Polynomial.X)

instance : IsOpenImmersion (overlapChart₁ m hf) := by
  let _ := (toOverlap₁ m hf).toAlgebra
  have := isLocalization_away₁ m hf
  exact IsOpenImmersion.of_isLocalization (algebraMap k[X] (Chart₁ m f) Polynomial.X)

/-- The two charts. -/
def chartScheme (m : ℕ) (f : k[X]) : ULift.{u} Bool → Scheme.{u}
  | ⟨false⟩ => Spec (.of (Chart₀ f))
  | ⟨true⟩ => Spec (.of (Chart₁ m f))

/-- The overlap in each chart. -/
def overlapChart : (i : ULift.{u} Bool) → (Spec (.of (Overlap f)) ⟶ chartScheme m f i)
  | ⟨false⟩ => overlapChart₀ f
  | ⟨true⟩ => overlapChart₁ m hf

instance (i : ULift.{u} Bool) : IsOpenImmersion (overlapChart m hf i) := by
  obtain ⟨i⟩ := i
  cases i
  · exact inferInstanceAs (IsOpenImmersion (overlapChart₀ f))
  · exact inferInstanceAs (IsOpenImmersion (overlapChart₁ m hf))

/-- The two-chart gluing datum, before the diagonal overlaps are adjoined. -/
def glueData' : CategoryTheory.GlueData' Scheme.{u} where
  J := ULift.{u} Bool
  U := chartScheme m f
  V _ _ _ := Spec (.of (Overlap f))
  f i _ _ := overlapChart m hf i
  t _ _ _ := 𝟙 _
  t' i j l hij hil hjl := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨l⟩ := l
    cases i <;> cases j <;> cases l
    all_goals first | exact (hij rfl).elim | exact (hil rfl).elim | exact (hjl rfl).elim
  t_fac i j l hij hil hjl := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨l⟩ := l
    cases i <;> cases j <;> cases l
    all_goals first | exact (hij rfl).elim | exact (hil rfl).elim | exact (hjl rfl).elim
  t_inv _ _ _ := Category.comp_id _
  cocycle i j l hij hil hjl := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨l⟩ := l
    cases i <;> cases j <;> cases l
    all_goals first | exact (hij rfl).elim | exact (hil rfl).elim | exact (hjl rfl).elim

/-- The gluing datum of the double cover. -/
def glueData : Scheme.GlueData.{u} where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (glueData' m hf)
  f_open := by
    intro (i : ULift.{u} Bool) (j : ULift.{u} Bool)
    dsimp [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f', glueData']
    split_ifs
    · infer_instance
    · infer_instance

/-- The double cover `y² = f(l)` of the projective line, as a scheme. -/
abbrev Sigma : Scheme.{u} := (glueData m hf).glued

/-- The chart at `0` of `Sigma`. -/
abbrev ι₀ : Spec (.of (Chart₀ f)) ⟶ Sigma m hf := (glueData m hf).ι ⟨false⟩

/-- The chart at `∞` of `Sigma`. -/
abbrev ι₁ : Spec (.of (Chart₁ m f)) ⟶ Sigma m hf := (glueData m hf).ι ⟨true⟩

instance : IsOpenImmersion (ι₀ m hf) := (glueData m hf).ι_isOpenImmersion ⟨false⟩

instance : IsOpenImmersion (ι₁ m hf) := (glueData m hf).ι_isOpenImmersion ⟨true⟩

theorem glueData_V_of_ne {i j : ULift.{u} Bool} (hij : i ≠ j) :
    (glueData m hf).V (i, j) = Spec (.of (Overlap f)) := by
  simp [glueData, CategoryTheory.GlueData.ofGlueData', glueData', hij]

private lemma eqToHom_eqToHom_comp_cancel {C : Type*} [Category C] {X Y Z : C}
    (hp : X = Y) (hq : Y = X) (h : X ⟶ Z) :
    eqToHom hp ≫ eqToHom hq ≫ h = h := by
  cases hp
  simp

theorem eqToHom_comp_glueData_f {i j : ULift.{u} Bool} (hij : i ≠ j) :
    eqToHom (glueData_V_of_ne m hf hij).symm ≫ (glueData m hf).f i j = overlapChart m hf i := by
  simp only [glueData, glueData', ne_eq, CategoryTheory.GlueData.ofGlueData', dite_eq_ite,
    CategoryTheory.GlueData'.f', hij, ↓reduceDIte]
  exact eqToHom_eqToHom_comp_cancel _ _ _

theorem eqToHom_comp_glueData_t_f {i j : ULift.{u} Bool} (hij : i ≠ j) :
    eqToHom (glueData_V_of_ne m hf hij).symm ≫ ((glueData m hf).t i j ≫ (glueData m hf).f j i) =
      overlapChart m hf j := by
  simp only [glueData, glueData', ne_eq, CategoryTheory.GlueData.ofGlueData', dite_eq_ite,
    CategoryTheory.GlueData'.f', hij, Ne.symm hij, ↓reduceDIte, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact eqToHom_eqToHom_comp_cancel _ _ _

theorem isPullback_charts_of_ne {i j : ULift.{u} Bool} (hij : i ≠ j) :
    IsPullback (overlapChart m hf i) (overlapChart m hf j)
      ((glueData m hf).ι i) ((glueData m hf).ι j) := by
  have hp : IsPullback ((glueData m hf).f i j) ((glueData m hf).t i j ≫ (glueData m hf).f j i)
      ((glueData m hf).ι i) ((glueData m hf).ι j) :=
    IsPullback.of_isLimit ((glueData m hf).vPullbackConeIsLimit i j)
  exact IsPullback.of_iso hp (eqToIso (glueData_V_of_ne m hf hij)) (Iso.refl _) (Iso.refl _)
    (Iso.refl _)
    ((Category.comp_id _).trans ((eqToHom_comp_iff _ _ _).mp (eqToHom_comp_glueData_f m hf hij)))
    ((Category.comp_id _).trans ((eqToHom_comp_iff _ _ _).mp (eqToHom_comp_glueData_t_f m hf hij)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The overlap is the intersection of the two charts. -/
theorem isPullback_charts :
    IsPullback (overlapChart₀ f) (overlapChart₁ m hf) (ι₀ m hf) (ι₁ m hf) :=
  isPullback_charts_of_ne m hf (i := ⟨false⟩) (j := ⟨true⟩) (by simp)

theorem isPullback_charts' :
    IsPullback (overlapChart₁ m hf) (overlapChart₀ f) (ι₁ m hf) (ι₀ m hf) :=
  (isPullback_charts m hf).flip

/-! ### Morphisms out of `Σ` -/

section Desc

variable {Z : Scheme.{u}} (g₀ : Spec (.of (Chart₀ f)) ⟶ Z) (g₁ : Spec (.of (Chart₁ m f)) ⟶ Z)

/-- A pair of morphisms on the charts, as a family. -/
def descChart : (i : ULift.{u} Bool) → (chartScheme m f i ⟶ Z)
  | ⟨false⟩ => g₀
  | ⟨true⟩ => g₁

variable (h : overlapChart₀ f ≫ g₀ = overlapChart₁ m hf ≫ g₁)

include h in
theorem overlapChart_descChart (i j : ULift.{u} Bool) :
    overlapChart m hf i ≫ descChart m g₀ g₁ i = overlapChart m hf j ≫ descChart m g₀ g₁ j := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  cases i <;> cases j
  · rfl
  · exact h
  · exact h.symm
  · rfl

include h in
theorem glueData_f_descChart (i j : ULift.{u} Bool) :
    (glueData m hf).f i j ≫ descChart m g₀ g₁ i =
      (glueData m hf).t i j ≫ (glueData m hf).f j i ≫ descChart m g₀ g₁ j := by
  by_cases hij : i = j
  · subst hij
    exact ((congrArg (· ≫ (glueData m hf).f i i ≫ descChart m g₀ g₁ i)
      ((glueData m hf).t_id i)).trans (Category.id_comp _)).symm
  · have a1 : (glueData m hf).f i j = eqToHom (glueData_V_of_ne m hf hij) ≫ overlapChart m hf i :=
      (eqToHom_comp_iff _ _ _).mp (eqToHom_comp_glueData_f m hf hij)
    have a2 : (glueData m hf).t i j ≫ (glueData m hf).f j i =
        eqToHom (glueData_V_of_ne m hf hij) ≫ overlapChart m hf j :=
      (eqToHom_comp_iff _ _ _).mp (eqToHom_comp_glueData_t_f m hf hij)
    calc (glueData m hf).f i j ≫ descChart m g₀ g₁ i
        = (eqToHom (glueData_V_of_ne m hf hij) ≫ overlapChart m hf i) ≫ descChart m g₀ g₁ i :=
          congrArg (· ≫ descChart m g₀ g₁ i) a1
      _ = eqToHom (glueData_V_of_ne m hf hij) ≫ overlapChart m hf j ≫ descChart m g₀ g₁ j :=
          (Category.assoc _ _ _).trans
            (congrArg (eqToHom (glueData_V_of_ne m hf hij) ≫ ·)
              (overlapChart_descChart m hf g₀ g₁ h i j))
      _ = ((glueData m hf).t i j ≫ (glueData m hf).f j i) ≫ descChart m g₀ g₁ j :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ descChart m g₀ g₁ j) a2.symm)
      _ = _ := Category.assoc _ _ _

/-- A morphism out of `Σ` is a pair of morphisms on the charts that agree on the overlap. -/
def desc : Sigma m hf ⟶ Z :=
  Limits.Multicoequalizer.desc (glueData m hf).toGlueData.diagram _ (descChart m g₀ g₁)
    (fun a => glueData_f_descChart m hf g₀ g₁ h a.1 a.2)

@[reassoc (attr := simp)]
theorem ι₀_desc : ι₀ m hf ≫ desc m hf g₀ g₁ h = g₀ :=
  Limits.Multicoequalizer.π_desc (I := (glueData m hf).toGlueData.diagram) _ _ _ ⟨false⟩

@[reassoc (attr := simp)]
theorem ι₁_desc : ι₁ m hf ≫ desc m hf g₀ g₁ h = g₁ :=
  Limits.Multicoequalizer.π_desc (I := (glueData m hf).toGlueData.diagram) _ _ _ ⟨true⟩

end Desc

/-- Two morphisms out of `Σ` that agree on the two charts are equal. -/
theorem hom_ext {Z : Scheme.{u}} {a b : Sigma m hf ⟶ Z} (h₀ : ι₀ m hf ≫ a = ι₀ m hf ≫ b)
    (h₁ : ι₁ m hf ≫ a = ι₁ m hf ≫ b) : a = b := by
  refine Limits.Multicoequalizer.hom_ext (glueData m hf).toGlueData.diagram _ _ fun i => ?_
  obtain ⟨i⟩ := i
  cases i
  · exact h₀
  · exact h₁

/-- The two charts cover `Σ`. -/
theorem range_ι₀_union_range_ι₁ :
    Set.range (ι₀ m hf) ∪ Set.range (ι₁ m hf) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x => ?_
  obtain ⟨⟨i⟩, y, rfl⟩ := (glueData m hf).ι_jointly_surjective x
  cases i
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-! ### The morphism to the projective line -/

variable (f) in
/-- The chart at `0` over the affine line. -/
abbrev chartMap₀ : Spec (.of (Chart₀ f)) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (Chart₀ f)))

variable (f) in
/-- The chart at `∞` over the affine line. -/
abbrev chartMap₁ : Spec (.of (Chart₁ m f)) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (Chart₁ m f)))

variable (f) in
/-- The overlap over the punctured line. -/
abbrev overlapMap : Spec (.of (Overlap f)) ⟶ Spec (.of k[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[T;T⁻¹] (Overlap f)))

theorem overlapChart₀_chartMap₀ :
    overlapChart₀ f ≫ chartMap₀ f = overlapMap f ≫ projectiveLinePuncturedChart k := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem overlapChart₁_chartMap₁ :
    overlapChart₁ m hf ≫ chartMap₁ m f = overlapMap f ≫
      Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate k).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · exact QuadraticAlgebra.ext (by simp [projectiveLineOverlapInverseCoordinate])
      (by simp [projectiveLineOverlapInverseCoordinate])
  · exact QuadraticAlgebra.ext (by simp [projectiveLineOverlapInverseCoordinate])
      (by simp [projectiveLineOverlapInverseCoordinate])

/-- The double cover `π : Σ ⟶ ℙ¹`. -/
def pi : Sigma m hf ⟶ projectiveLine k :=
  desc m hf (chartMap₀ f ≫ projectiveLineXChart k) (chartMap₁ m f ≫ projectiveLineYChart k) (by
    rw [← Category.assoc, ← Category.assoc, overlapChart₀_chartMap₀, overlapChart₁_chartMap₁,
      Category.assoc, Category.assoc, (isPullback_projectiveLineCharts k).w])

@[reassoc]
theorem ι₀_pi : ι₀ m hf ≫ pi m hf = chartMap₀ f ≫ projectiveLineXChart k := ι₀_desc ..

@[reassoc]
theorem ι₁_pi : ι₁ m hf ≫ pi m hf = chartMap₁ m f ≫ projectiveLineYChart k := ι₁_desc ..

/-! ### The preimages of the charts of the line -/

theorem mem_range_overlapChart₀ (p : Spec (.of (Chart₀ f)))
    (hp : algebraMap k[X] (Chart₀ f) Polynomial.X ∉ p.asIdeal) :
    p ∈ Set.range (overlapChart₀ f) := by
  let _ := (toOverlap₀ f).toAlgebra
  have := isLocalization_away₀ f.natDegree (f := f) (by lia)
  have h := PrimeSpectrum.localization_away_comap_range (Overlap f)
    (algebraMap k[X] (Chart₀ f) Polynomial.X)
  exact h.symm ▸ (show p ∈ (PrimeSpectrum.basicOpen
    (algebraMap k[X] (Chart₀ f) Polynomial.X) : Set (PrimeSpectrum (Chart₀ f))) from hp)

theorem mem_range_overlapChart₁ (p : Spec (.of (Chart₁ m f)))
    (hp : algebraMap k[X] (Chart₁ m f) Polynomial.X ∉ p.asIdeal) :
    p ∈ Set.range (overlapChart₁ m hf) := by
  let _ := (toOverlap₁ m hf).toAlgebra
  have := isLocalization_away₁ m hf
  have h := PrimeSpectrum.localization_away_comap_range (Overlap f)
    (algebraMap k[X] (Chart₁ m f) Polynomial.X)
  exact h.symm ▸ (show p ∈ (PrimeSpectrum.basicOpen
    (algebraMap k[X] (Chart₁ m f) Polynomial.X) : Set (PrimeSpectrum (Chart₁ m f))) from hp)

theorem X_notMem_of_laurent (φ : k[X] →+* k[T;T⁻¹]) (hφ : IsUnit (φ Polynomial.X))
    (w : Spec (.of k[T;T⁻¹])) :
    Polynomial.X ∉ ((Spec.map (CommRingCat.ofHom φ)) w).asIdeal := fun h =>
  w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (show φ Polynomial.X ∈ w.asIdeal from h) hφ)

theorem pi_preimage_X :
    pi m hf ⁻¹ᵁ (projectiveLineXChart k).opensRange = (ι₀ m hf).opensRange := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, p, rfl⟩ := (glueData m hf).ι_jointly_surjective x
    obtain ⟨i⟩ := i
    cases i
    · exact ⟨p, rfl⟩
    · obtain ⟨q, hq⟩ := hx
      have h1 : (pi m hf) ((ι₁ m hf) p) = (projectiveLineYChart k) ((chartMap₁ m f) p) :=
        congrArg (fun φ : Spec (.of (Chart₁ m f)) ⟶ projectiveLine k => φ p) (ι₁_pi m hf)
      obtain ⟨w, -, hw⟩ := (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff k q
        ((chartMap₁ m f) p)).1 (hq.trans h1)
      have h2 : algebraMap k[X] (Chart₁ m f) Polynomial.X ∉ p.asIdeal := by
        have h3 := X_notMem_of_laurent (projectiveLineOverlapInverseCoordinate k).toRingHom
          (by simpa [projectiveLineOverlapInverseCoordinate] using isUnit_T (R := k) (-1)) w
        rw [hw] at h3
        exact h3
      obtain ⟨w', rfl⟩ := mem_range_overlapChart₁ m hf p h2
      exact ⟨(overlapChart₀ f) w', congrArg
        (fun φ : Spec (.of (Overlap f)) ⟶ Sigma m hf => φ w') (isPullback_charts m hf).w⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(chartMap₀ f) p, (congrArg
      (fun φ : Spec (.of (Chart₀ f)) ⟶ projectiveLine k => φ p) (ι₀_pi m hf)).symm⟩

theorem pi_preimage_Y :
    pi m hf ⁻¹ᵁ (projectiveLineYChart k).opensRange = (ι₁ m hf).opensRange := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, p, rfl⟩ := (glueData m hf).ι_jointly_surjective x
    obtain ⟨i⟩ := i
    cases i
    · obtain ⟨q, hq⟩ := hx
      have h1 : (pi m hf) ((ι₀ m hf) p) = (projectiveLineXChart k) ((chartMap₀ f) p) :=
        congrArg (fun φ : Spec (.of (Chart₀ f)) ⟶ projectiveLine k => φ p) (ι₀_pi m hf)
      obtain ⟨w, hw, -⟩ := (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff k
        ((chartMap₀ f) p) q).1 (h1.symm.trans hq.symm)
      have h2 : algebraMap k[X] (Chart₀ f) Polynomial.X ∉ p.asIdeal := by
        have h3 := X_notMem_of_laurent Polynomial.toLaurent (by simpa using isUnit_T (R := k) 1) w
        rw [hw] at h3
        exact h3
      obtain ⟨w', rfl⟩ := mem_range_overlapChart₀ p h2
      exact ⟨(overlapChart₁ m hf) w', congrArg
        (fun φ : Spec (.of (Overlap f)) ⟶ Sigma m hf => φ w') (isPullback_charts m hf).w.symm⟩
    · exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(chartMap₁ m f) p, (congrArg
      (fun φ : Spec (.of (Chart₁ m f)) ⟶ projectiveLine k => φ p) (ι₁_pi m hf)).symm⟩

/-- Over the chart at `0` of the line, `Σ` is the chart at `0`. -/
theorem isPullback_chart₀ :
    IsPullback (chartMap₀ f) (ι₀ m hf) (projectiveLineXChart k) (pi m hf) :=
  IsOpenImmersion.isPullback _ _ _ _ (ι₀_pi m hf) (pi_preimage_X m hf)

/-- Over the chart at `∞` of the line, `Σ` is the chart at `∞`. -/
theorem isPullback_chart₁ :
    IsPullback (chartMap₁ m f) (ι₁ m hf) (projectiveLineYChart k) (pi m hf) :=
  IsOpenImmersion.isPullback _ _ _ _ (ι₁_pi m hf) (pi_preimage_Y m hf)

/-! ### Properties of `π` -/

/-- A property of morphisms that is local on the target holds for `π` when it holds for the two
chart maps `Spec (Chart₀ f) ⟶ Spec k[l]`, `Spec (Chart₁ m f) ⟶ Spec k[l']`. -/
theorem pi_of_charts (P : MorphismProperty Scheme.{u}) (hP : IsZariskiLocalAtTarget P)
    (h₀ : P (chartMap₀ f)) (h₁ : P (chartMap₁ m f)) : P (pi m hf) := by
  refine IsZariskiLocalAtTarget.of_openCover (projectiveLineGluingData k).openCover ?_
  rintro ⟨i⟩
  cases i
  · have hpb := (isPullback_chart₀ m hf).flip
    refine (MorphismProperty.cancel_left_of_respectsIso P hpb.isoPullback.hom _).mp ?_
    exact (congrArg (fun g => P g) hpb.isoPullback_hom_snd).mpr h₀
  · have hpb := (isPullback_chart₁ m hf).flip
    refine (MorphismProperty.cancel_left_of_respectsIso P hpb.isoPullback.hom _).mp ?_
    exact (congrArg (fun g => P g) hpb.isoPullback_hom_snd).mpr h₁

instance {R : Type*} [CommRing R] (a b : R) : Module.Finite R (QuadraticAlgebra R a b) :=
  Module.Finite.of_basis (QuadraticAlgebra.basis a b)

instance {R : Type*} [CommRing R] (a b : R) : Module.Free R (QuadraticAlgebra R a b) :=
  Module.Free.of_basis (QuadraticAlgebra.basis a b)

set_option backward.isDefEq.respectTransparency.types false in
instance pi_isFinite : IsFinite (pi m hf) :=
  pi_of_charts m hf @IsFinite inferInstance
    ((IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance))
    ((IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance))

instance pi_flat : Flat (pi m hf) :=
  pi_of_charts m hf @Flat (HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{u}))
    (Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance))
    (Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance))

instance pi_locallyOfFinitePresentation : LocallyOfFinitePresentation (pi m hf) :=
  pi_of_charts m hf @LocallyOfFinitePresentation
    (HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation.{u}))
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.FinitePresentation.of_finiteType.1 (RingHom.finiteType_algebraMap.2 inferInstance)))
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.FinitePresentation.of_finiteType.1 (RingHom.finiteType_algebraMap.2 inferInstance)))

theorem finrank_chartMap (a : k[X]) (x : Spec (.of k[X])) :
    (Spec.map (CommRingCat.ofHom (algebraMap k[X] (QuadraticAlgebra k[X] a 0)))).finrank x = 2 := by
  refine (Scheme.Hom.finrank_SpecMap_algebraMap k[X] (QuadraticAlgebra k[X] a 0) x).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free, QuadraticAlgebra.finrank_eq_two]
  rfl

/-- `π` has rank two at every point of the line. -/
theorem finrank_pi (y : projectiveLine k) : (pi m hf).finrank y = 2 := by
  obtain ⟨⟨i⟩, x, rfl⟩ := (projectiveLineGluingData k).ι_jointly_surjective y
  cases i
  · exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_chart₀ m hf).flip x).symm.trans
      (finrank_chartMap f x)
  · exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_chart₁ m hf).flip x).symm.trans
      (finrank_chartMap _ x)

theorem pi_surjective : Surjective (pi m hf) := by
  rw [← Scheme.Hom.one_le_finrank_iff_surjective]
  intro y
  rw [finrank_pi]
  exact one_le_two

/-! ### `Σ` over the base field -/

/-- `Σ` over `Spec k`, through the line. -/
instance : (Sigma m hf).Over (Spec (.of k)) where
  hom := pi m hf ≫ (projectiveLine k ↘ Spec (.of k))

theorem over_eq : (Sigma m hf ↘ Spec (.of k)) = pi m hf ≫ (projectiveLine k ↘ Spec (.of k)) := rfl

instance : (pi m hf).IsOver (Spec (.of k)) := ⟨rfl⟩

@[reassoc]
theorem ι₀_over : ι₀ m hf ≫ (Sigma m hf ↘ Spec (.of k)) =
    Spec.map (CommRingCat.ofHom (algebraMap k (Chart₀ f))) := by
  rw [over_eq, ι₀_pi_assoc, projectiveLineXChart_comp_structureMorphism, ← Spec.map_comp]
  rfl

@[reassoc]
theorem ι₁_over : ι₁ m hf ≫ (Sigma m hf ↘ Spec (.of k)) =
    Spec.map (CommRingCat.ofHom (algebraMap k (Chart₁ m f))) := by
  rw [over_eq, ι₁_pi_assoc, projectiveLineYChart_comp_structureMorphism, ← Spec.map_comp]
  rfl

instance isProper_over : IsProper (Sigma m hf ↘ Spec (.of k)) :=
  inferInstanceAs (IsProper (pi m hf ≫ (projectiveLine k ↘ Spec (.of k))))

instance isSeparated_over : IsSeparated (Sigma m hf ↘ Spec (.of k)) := inferInstance

instance : IsLocallyNoetherian (Sigma m hf) :=
  LocallyOfFiniteType.isLocallyNoetherian (Sigma m hf ↘ Spec (.of k))

instance : CompactSpace (Sigma m hf) :=
  QuasiCompact.compactSpace_of_compactSpace (Sigma m hf ↘ Spec (.of k))

instance : IsNoetherian (Sigma m hf) where

instance : (Sigma m hf).IsSeparated :=
  ⟨by
    rw [← Limits.terminal.comp_from (Sigma m hf ↘ Spec (.of k))]
    infer_instance⟩

/-! ### Dimension, reducedness, integrality -/

/-- `Σ` has Krull dimension one. -/
theorem topologicalKrullDim_sigma : topologicalKrullDim (Sigma m hf) = 1 := by
  have := pi_surjective m hf
  exact (topologicalKrullDim_eq_of_isIntegralHom_of_surjective (pi m hf)).trans
    (topologicalKrullDim_projectiveLine k)

/-- `Σ` is reduced when `f ≠ 0` (and `2 ≠ 0` in `k`). -/
theorem sigma_isReduced (h2 : (2 : k) ≠ 0) (hf0 : f ≠ 0) :
    AlgebraicGeometry.IsReduced (Sigma m hf) := by
  have h₀ := isReduced_chart₀ h2 hf0
  have h₁ := isReduced_chart₁ m h2 hf0
  have hred : ∀ i, AlgebraicGeometry.IsReduced ((glueData m hf).openCover.X i) := by
    rintro ⟨i⟩
    cases i
    · exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Chart₀ f))))
    · exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Chart₁ m f))))
  exact IsReduced.of_openCover (X := Sigma m hf) (glueData m hf).openCover

theorem denseRange_ι₀ (h₁ : IsDomain (Chart₁ m f)) : Dense (Set.range (ι₀ m hf)) := by
  have hdense : Dense (Set.range (overlapChart₁ m hf)) :=
    ((overlapChart₁ m hf).isOpenEmbedding.isOpen_range).dense (Set.range_nonempty _)
  have hsub : (ι₁ m hf) '' (Set.range (overlapChart₁ m hf)) ⊆ Set.range (ι₀ m hf) := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨(overlapChart₀ f) z, congrArg
      (fun φ : Spec (.of (Overlap f)) ⟶ Sigma m hf => φ z) (isPullback_charts m hf).w⟩
  have hY : Set.range (ι₁ m hf) ⊆ closure ((ι₁ m hf) '' Set.range (overlapChart₁ m hf)) := by
    rintro _ ⟨y, rfl⟩
    have h := (ι₁ m hf).isOpenEmbedding.isEmbedding
      |>.closure_eq_preimage_closure_image (Set.range (overlapChart₁ m hf))
    rw [hdense.closure_eq] at h
    exact h.subset (Set.mem_univ y)
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨⟨i⟩, y, rfl⟩ := (glueData m hf).ι_jointly_surjective x
  cases i
  · exact subset_closure ⟨y, rfl⟩
  · exact closure_mono hsub (hY ⟨y, rfl⟩)

theorem sigma_irreducibleSpace (hsq : ¬ IsSquare f) : IrreducibleSpace (Sigma m hf) := by
  have h₀ : IsDomain (Chart₀ f) := isDomain_chart₀_iff.2 hsq
  have h₁ : IsDomain (Chart₁ m f) := (isDomain_chart₁_iff m hf).2 hsq
  have hpre : IsPreirreducible (Set.range (ι₀ m hf)) := by
    rw [← Set.image_univ]
    exact (PreirreducibleSpace.isPreirreducible_univ
      (X := Spec (.of (Chart₀ f)))).image _ (by fun_prop)
  have h1 : PreirreducibleSpace (Sigma m hf) := by
    refine ⟨?_⟩
    rw [← (denseRange_ι₀ m hf h₁).closure_eq]
    exact hpre.closure
  exact { toNonempty := ⟨(ι₀ m hf) (Classical.arbitrary _)⟩ }

/-- `Σ` is integral if and only if `f` is not a square (`2 ≠ 0` in `k`). -/
theorem sigma_isIntegral_iff (h2 : (2 : k) ≠ 0) :
    AlgebraicGeometry.IsIntegral (Sigma m hf) ↔ ¬ IsSquare f := by
  constructor
  · intro h
    have : AlgebraicGeometry.IsIntegral (Spec (.of (Chart₀ f))) :=
      isIntegral_of_isOpenImmersion (ι₀ m hf)
    exact isDomain_chart₀_iff.1 ((affine_isIntegral_iff _).1 this)
  · intro hsq
    have hf0 : f ≠ 0 := fun h => hsq (h ▸ ⟨0, by simp⟩)
    have := sigma_irreducibleSpace m hf hsq
    have := sigma_isReduced m hf h2 hf0
    exact isIntegral_of_irreducibleSpace_of_isReduced _

/-! ### The involution -/

variable (f) in
/-- The involution on the chart at `0`. -/
abbrev tauChart₀ : Spec (.of (Chart₀ f)) ⟶ Spec (.of (Chart₀ f)) :=
  Spec.map (CommRingCat.ofHom (tau : Chart₀ f ≃ₐ[k[X]] Chart₀ f).toRingEquiv.toRingHom)

variable (f) in
/-- The involution on the chart at `∞`. -/
abbrev tauChart₁ : Spec (.of (Chart₁ m f)) ⟶ Spec (.of (Chart₁ m f)) :=
  Spec.map (CommRingCat.ofHom (tau : Chart₁ m f ≃ₐ[k[X]] Chart₁ m f).toRingEquiv.toRingHom)

variable (f) in
/-- The involution on the overlap. -/
abbrev tauOverlap : Spec (.of (Overlap f)) ⟶ Spec (.of (Overlap f)) :=
  Spec.map (CommRingCat.ofHom (tau : Overlap f ≃ₐ[k[T;T⁻¹]] Overlap f).toRingEquiv.toRingHom)

theorem overlapChart₀_tauChart₀ :
    overlapChart₀ f ≫ tauChart₀ f = tauOverlap f ≫ overlapChart₀ f := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun z => toOverlap₀_tau z

theorem overlapChart₁_tauChart₁ :
    overlapChart₁ m hf ≫ tauChart₁ m f = tauOverlap f ≫ overlapChart₁ m hf := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun z => toOverlap₁_tau m hf z

/-- The involution `τ : Σ ⟶ Σ`, `y ↦ -y`. -/
def tauHom : Sigma m hf ⟶ Sigma m hf :=
  desc m hf (tauChart₀ f ≫ ι₀ m hf) (tauChart₁ m f ≫ ι₁ m hf) (by
    rw [← Category.assoc, ← Category.assoc, overlapChart₀_tauChart₀, overlapChart₁_tauChart₁,
      Category.assoc, Category.assoc, (isPullback_charts m hf).w])

@[reassoc (attr := simp)]
theorem ι₀_tauHom : ι₀ m hf ≫ tauHom m hf = tauChart₀ f ≫ ι₀ m hf := ι₀_desc ..

@[reassoc (attr := simp)]
theorem ι₁_tauHom : ι₁ m hf ≫ tauHom m hf = tauChart₁ m f ≫ ι₁ m hf := ι₁_desc ..

theorem tauChart₀_tauChart₀ : tauChart₀ f ≫ tauChart₀ f = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
  congr 2
  exact RingHom.ext fun z => tau_tau z

theorem tauChart₁_tauChart₁ : tauChart₁ m f ≫ tauChart₁ m f = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
  congr 2
  exact RingHom.ext fun z => tau_tau z

@[reassoc (attr := simp)]
theorem tauHom_tauHom : tauHom m hf ≫ tauHom m hf = 𝟙 _ := by
  refine hom_ext m hf ?_ ?_
  · rw [ι₀_tauHom_assoc, ι₀_tauHom, ← Category.assoc, tauChart₀_tauChart₀, Category.id_comp,
      Category.comp_id]
  · rw [ι₁_tauHom_assoc, ι₁_tauHom, ← Category.assoc, tauChart₁_tauChart₁, Category.id_comp,
      Category.comp_id]

theorem tauChart₀_chartMap₀ : tauChart₀ f ≫ chartMap₀ f = chartMap₀ f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun z => (tau : Chart₀ f ≃ₐ[k[X]] Chart₀ f).commutes z

theorem tauChart₁_chartMap₁ : tauChart₁ m f ≫ chartMap₁ m f = chartMap₁ m f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun z => (tau : Chart₁ m f ≃ₐ[k[X]] Chart₁ m f).commutes z

/-- The involution is over the line: `π ∘ τ = π`. -/
@[reassoc (attr := simp)]
theorem tauHom_pi : tauHom m hf ≫ pi m hf = pi m hf := by
  refine hom_ext m hf ?_ ?_
  · rw [ι₀_tauHom_assoc, ι₀_pi, ← Category.assoc, tauChart₀_chartMap₀]
  · rw [ι₁_tauHom_assoc, ι₁_pi, ← Category.assoc, tauChart₁_chartMap₁]

/-- The involution, as an automorphism of `Σ`. -/
@[simps]
def tauIso : Sigma m hf ≅ Sigma m hf where
  hom := tauHom m hf
  inv := tauHom m hf

instance : (tauHom m hf).IsOver (Spec (.of k)) := ⟨tauHom_pi_assoc m hf _⟩

end AbelianPetri.Spectral.DoubleCover
