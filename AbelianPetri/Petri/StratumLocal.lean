/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder

/-! # Chart data near every point gives chart data on every affine open.

A predicate on `ℂ`-points described near every point of `W` as a finite union of
`V(I) ∩ D(g)` (on a "good" locus) is so described on every affine open `Spec A' ⟶ W`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace InfBN
namespace StratumLocal

/-- The chart form: on the chart `U`, among `ℂ`-points with `Good`, `Pr` is a finite union of
`V(I k) ∩ D(g k)`. -/
def ChartForm {W : Scheme.{0}} {A : Type} [CommRing A] (U : Spec (.of A) ⟶ W)
    (Good Pr : (Spec (.of ℂ) ⟶ W) → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A) (g : κ → A),
    ∀ φ : A →+* ℂ, Good (Spec.map (CommRingCat.ofHom φ) ≫ U) →
      (Pr (Spec.map (CommRingCat.ofHom φ) ≫ U) ↔ ∃ k, (∀ y ∈ I k, φ y = 0) ∧ φ (g k) ≠ 0)

/-- Local chart data: every point lies on an affine open chart carrying the chart form. -/
def LocalChartForm (W : Scheme.{0}) (Good Pr : (Spec (.of ℂ) ⟶ W) → Prop) : Prop :=
  ∀ x : W, ∃ (A : Type) (_ : CommRing A) (U : Spec (.of A) ⟶ W) (_ : IsOpenImmersion U),
    x ∈ Set.range U.base ∧ ChartForm U Good Pr

/-- Transfer of chart data along `D(h) ⊆ U⁻¹(U'')`. -/
theorem transfer {W : Scheme.{0}} {A A'' : Type} [CommRing A] [CommRing A'']
    (U : Spec (.of A) ⟶ W) (U'' : Spec (.of A'') ⟶ W) [IsOpenImmersion U''] (h : A)
    (hsub : ∀ p : PrimeSpectrum A, p ∈ PrimeSpectrum.basicOpen h → U.base p ∈ Set.range U''.base)
    (Good Pr : (Spec (.of ℂ) ⟶ W) → Prop) (hU'' : ChartForm U'' Good Pr) :
    ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A) (g : κ → A),
      (∀ k (φ : A →+* ℂ), φ (g k) ≠ 0 → φ h ≠ 0) ∧
      ∀ φ : A →+* ℂ, φ h ≠ 0 → Good (Spec.map (CommRingCat.ofHom φ) ≫ U) →
        (Pr (Spec.map (CommRingCat.ofHom φ) ≫ U) ↔ ∃ k, (∀ y ∈ I k, φ y = 0) ∧ φ (g k) ≠ 0) := by
  classical
  obtain ⟨κ, _, I'', g'', hiff⟩ := hU''
  let Ah := Localization.Away h
  let α : CommRingCat.of A ⟶ CommRingCat.of Ah := CommRingCat.ofHom (algebraMap A Ah)
  have hr : Set.range (Spec.map α ≫ U).base ⊆ Set.range U''.base := by
    rintro _ ⟨z, rfl⟩
    refine hsub _ ?_
    have : (Spec.map α).base z ∈ Set.range (PrimeSpectrum.comap (algebraMap A Ah)) := ⟨z, rfl⟩
    rw [PrimeSpectrum.localization_away_comap_range Ah h] at this
    exact this
  let θ : CommRingCat.of A'' ⟶ CommRingCat.of Ah :=
    Spec.preimage (IsOpenImmersion.lift U'' (Spec.map α ≫ U) hr)
  have hθ : Spec.map θ ≫ U'' = Spec.map α ≫ U := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  choose n a ha using fun k => IsLocalization.Away.surj h (θ.hom (g'' k))
  refine ⟨κ, inferInstance, fun k => Ideal.comap (algebraMap A Ah) (Ideal.map θ.hom (I'' k)),
    fun k => a k * h, fun k φ hφ hh => hφ (by rw [map_mul, hh, mul_zero]), ?_⟩
  intro φ hφh hG
  let φh : Ah →+* ℂ := IsLocalization.Away.lift h (Ne.isUnit hφh)
  have hφh_alg : ∀ y, φh (algebraMap A Ah y) = φ y := fun y => IsLocalization.Away.lift_eq h _ y
  let ψ : A'' →+* ℂ := φh.comp θ.hom
  have hψ : Spec.map (CommRingCat.ofHom ψ) ≫ U'' = Spec.map (CommRingCat.ofHom φ) ≫ U := by
    have e1 : CommRingCat.ofHom ψ = θ ≫ CommRingCat.ofHom φh := rfl
    have e2 : CommRingCat.ofHom φ = α ≫ CommRingCat.ofHom φh := by
      ext y; exact (hφh_alg y).symm
    rw [e1, e2, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hθ]
  rw [← hψ] at hG ⊢
  rw [hiff ψ hG]
  refine exists_congr fun k => and_congr ⟨fun H y hy => ?_, fun H y hy => ?_⟩ ?_
  · have hle : Ideal.map θ.hom (I'' k) ≤ RingHom.ker φh := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      exact H z hz
    rw [← hφh_alg]
    exact hle (Ideal.mem_comap.1 hy)
  · obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj h (θ.hom y)
    have hmem : b ∈ Ideal.comap (algebraMap A Ah) (Ideal.map θ.hom (I'' k)) := by
      rw [Ideal.mem_comap, ← hb]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hy)
    have h0 := congrArg φh hb
    rw [map_mul, map_pow, hφh_alg, hφh_alg, H _ hmem] at h0
    exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ hφh)
  · have h0 := congrArg φh (ha k)
    rw [map_mul, map_pow, hφh_alg, hφh_alg] at h0
    change φh (θ.hom (g'' k)) ≠ 0 ↔ φ (a k * h) ≠ 0
    rw [map_mul, ← h0]
    simp [hφh]

/-- **Item 1.** Chart data near every point gives chart data on every affine chart. -/
theorem chartForm_of_local {W : Scheme.{0}} {Good Pr : (Spec (.of ℂ) ⟶ W) → Prop}
    (hloc : LocalChartForm W Good Pr) {A : Type} [CommRing A] (U : Spec (.of A) ⟶ W) :
    ChartForm U Good Pr := by
  classical
  have key : ∀ y : PrimeSpectrum A, ∃ h : A, y ∈ PrimeSpectrum.basicOpen h ∧
      ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A) (g : κ → A),
        (∀ k (φ : A →+* ℂ), φ (g k) ≠ 0 → φ h ≠ 0) ∧
        ∀ φ : A →+* ℂ, φ h ≠ 0 → Good (Spec.map (CommRingCat.ofHom φ) ≫ U) →
          (Pr (Spec.map (CommRingCat.ofHom φ) ≫ U) ↔
            ∃ k, (∀ y ∈ I k, φ y = 0) ∧ φ (g k) ≠ 0) := by
    intro y
    obtain ⟨A'', _, U'', _, hx, hc⟩ := hloc (U.base y)
    have hO : IsOpen (U.base ⁻¹' Set.range U''.base : Set (PrimeSpectrum A)) :=
      U.continuous.isOpen_preimage _ U''.isOpenEmbedding.isOpen_range
    obtain ⟨_, ⟨h, rfl⟩, hyv, hv⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show y ∈ (U.base ⁻¹' Set.range U''.base : Set (PrimeSpectrum A)) from hx) hO
    exact ⟨h, hyv, transfer U U'' h (fun p hp => hv hp) Good Pr hc⟩
  choose h hy κ instκ I g hg hiff using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y => (PrimeSpectrum.basicOpen (h y) : Set (PrimeSpectrum A)))
    (fun y => (PrimeSpectrum.basicOpen (h y)).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hy y⟩)
  refine ⟨Σ y : t, κ y, inferInstance, fun i => I i.1 i.2, fun i => g i.1 i.2, ?_⟩
  intro φ hG
  constructor
  · intro hP
    have hmem := ht (Set.mem_univ (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A))
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hyt, hyφ⟩ := hmem
    have hφ : φ (h y) ≠ 0 := fun h0 => (PrimeSpectrum.mem_basicOpen _ _).1 hyφ h0
    obtain ⟨k, hk⟩ := (hiff y φ hφ hG).1 hP
    exact ⟨⟨⟨y, hyt⟩, k⟩, hk⟩
  · rintro ⟨⟨⟨y, hyt⟩, k⟩, hk⟩
    exact (hiff y φ (hg y k φ hk.2) hG).2 ⟨k, hk⟩

end StratumLocal

namespace StratumLocal
open Sard Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- The local form of `OnStratumCharts`: near every point of `A.W` there is an affine open chart
carrying the `V(I) ∩ D(g)` data. -/
def OnStratumChartsLocal {b : Fin n → Γ(L, ⊤)} {d : ℕ} (A : PicardAtlas X L n b d) (r : ℕ)
    (P : (Fin n → ℂ) → (Spec (.of ℂ) ⟶ A.W) → Prop) : Prop :=
  LocalChartForm A.W
    (fun w => w ≫ A.s = 𝟙 _ ∧
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd (univQ b) A.p) w)
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p) w)).obj A.𝒜) 0) =
        r + 1)
    (fun w => ∃ c, w ≫ A.p = evalPt c ∧ P c w)

/-- **`OnStratumChartsOfLocal`**: local chart data gives `OnStratumCharts`. -/
theorem onStratumCharts_of_local {b : Fin n → Γ(L, ⊤)} {d : ℕ} {A : PicardAtlas X L n b d}
    {r : ℕ} {P : (Fin n → ℂ) → (Spec (.of ℂ) ⟶ A.W) → Prop}
    (h : OnStratumChartsLocal A r P) : OnStratumCharts A r P := by
  intro A' _ U _
  obtain ⟨κ, hκ, I, g, hiff⟩ := chartForm_of_local h U
  refine ⟨κ, hκ, I, g, fun φ h1 h2 => hiff φ ⟨by rw [Category.assoc]; exact h1, h2⟩⟩

end StratumLocal
end InfBN
end AbelianPetri
