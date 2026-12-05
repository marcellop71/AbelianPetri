/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.TwoChartSheaf

/-!
# The quasi-coherent sheaf on the double cover of a sheaf given by charts

`Spectral/DoubleCover.lean` describes a sheaf on `Σ` by a `LineGluing G` with a
`SheafData m f G` (the endomorphism `Y`, `Y² = f`, in the two charts). Here that datum is turned
into a quasi-coherent sheaf on the scheme `Sigma m hf`, by `TwoChart.Datum.glued` of
`Spectral/TwoChartSheaf.lean`, and its cohomology is that of the gluing.

* `TwoChart.isLocalizedModule_of_semilinear`: a criterion for a semilinear map to be a
  localisation at one element.
* `sigmaDatum m hf E : TwoChart.Datum (Sigma m hf)`: the chart modules, as modules over the
  chart rings through `moduleOfEnd`; `isLocalizedModule_ρ₀`, `isLocalizedModule_ρ₁`: for a
  localising gluing the restrictions are the localisations at `l` and at `l'`.
* `range_overlapChart₀`, `range_overlapChart₁`, `ι₀_preimage_range_ι₁`, `ι₁_preimage_range_ι₀`:
  the overlap is the basic open of `l` (of `l'`) in each chart.
* `sigmaDatum_isGluing`: the hypotheses `TwoChart.Datum.IsGluing` for the two charts of `Σ`.
* `sigmaSheaf m hf E : (Sigma m hf).Modules`, quasi-coherent (instance).
* `sigmaModel m hf E hG : TwoChart.Model … (sigmaSheaf m hf E) (sigmaCech m hf E)`, where
  `sigmaCech` is `G.cech`.
* `cohomologyZeroSheafEquiv : H⁰(Σ, sigmaSheaf) ≃ₗ[k] G.sections` and
  `cohomologyOneSheafEquiv : H¹(Σ, sigmaSheaf) ≃ₗ[k] G.H1`, for `G.IsLocalizing`; with
  `isZero_cohomology_of_two_le` these are all the cohomology groups.

The twist by the pullback of `𝒪(d)` is available as `sigmaSheaf m hf (E.twist d)` (the sheaf of
the twisted gluing `G.twist d`); its cohomology is given by the same two equivalences.

## Not proved here

* `sigmaSheaf m hf (E.twist d)` is not compared with a tensor product
  `sigmaSheaf m hf E ⊗ π^* 𝒪(d)`: no `𝒪(d)` is used on the scheme.
* `sigmaSheaf` of `structureSheafData hf` is not identified with the structure sheaf (their
  cohomology groups are, by `cohomologyZeroUnitEquiv` and `cohomologyZeroSheafEquiv`).
* No invertibility criterion (chart modules free of rank one ⇒ `sigmaSheaf` invertible) and no
  functoriality in `LineGluing.Hom`: both need the restriction of `glued` to a chart as a
  sheaf, which `Spectral/TwoChartSheaf.lean` does not compute.
* The universe of the chart modules is that of `k`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial LaurentPolynomial QuadraticAlgebra Opposite

universe u

namespace AbelianPetri.Spectral.TwoChart

/-- A semilinear map along `φ` is the localisation at `g` if `φ g` is a unit, every element of
the target is a restriction up to a power of `g`, and a restriction vanishes only if a power of
`g` kills the element. -/
theorem isLocalizedModule_of_semilinear {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
    (g : R) (hg : IsUnit (φ g)) {M : ModuleCat.{u} R} {M' : ModuleCat.{u} R'}
    (ρ : M ⟶ (ModuleCat.restrictScalars φ).obj M') (r : M → M') (hr : ∀ a, ρ a = r a)
    (hsurj : ∀ z : M', ∃ (n : ℕ) (a : M), r a = φ (g ^ n) • z)
    (hker : ∀ a : M, r a = 0 → ∃ n : ℕ, g ^ n • a = 0) :
    IsLocalizedModule (.powers g) ρ.hom where
  map_units s := by
    obtain ⟨s, n, rfl⟩ := s
    have hu : IsUnit (φ (g ^ n)) := by rw [map_pow]; exact hg.pow n
    refine (Module.End.isUnit_iff _).2 ⟨fun x y hxy => ?_, fun y => ?_⟩
    · exact hu.smul_left_cancel.1 (show φ (g ^ n) • (x : M') = φ (g ^ n) • (y : M') from hxy)
    · obtain ⟨u, hu'⟩ := hu
      refine ⟨(show M' from (↑u⁻¹ : R') • (y : M')), ?_⟩
      change φ (g ^ n) • ((↑u⁻¹ : R') • (y : M')) = y
      rw [← hu', smul_smul, Units.mul_inv, one_smul]
  surj y := by
    obtain ⟨n, a, h⟩ := hsurj y
    exact ⟨(a, ⟨g ^ n, n, rfl⟩), h.symm.trans (hr a).symm⟩
  exists_of_eq {a b} h := by
    have h0 : r (a - b) = 0 :=
      (hr _).symm.trans ((map_sub ρ.hom a b).trans (sub_eq_zero.2 h))
    obtain ⟨n, hn⟩ := hker _ h0
    exact ⟨⟨g ^ n, n, rfl⟩, sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hn)⟩

end AbelianPetri.Spectral.TwoChart

namespace AbelianPetri.Spectral.DoubleCover

variable {k : Type u} [Field k] (m : ℕ) {f : k[X]} (hf : f.natDegree ≤ 2 * m)
  {M₀ M₁ M₀₁ : Type u} [AddCommGroup M₀] [Module k[X] M₀] [AddCommGroup M₁] [Module k[X] M₁]
  [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁] {G : LineGluing k M₀ M₁ M₀₁} (E : SheafData m f G)

/-- The chart modules of a `SheafData`, as a two-chart datum on `Σ`. -/
def sigmaDatum : TwoChart.Datum (Sigma m hf) :=
  letI := moduleOfEnd E.Y₀ E.sq₀
  letI := moduleOfEnd E.Y₁ E.sq₁
  letI := moduleOfEnd E.Y₀₁ E.sq₀₁
  { R₀ := .of (Chart₀ f)
    R₁ := .of (Chart₁ m f)
    R₀₁ := .of (Overlap f)
    j₀ := ι₀ m hf
    j₁ := ι₁ m hf
    j₀₁ := overlapChart₀ f ≫ ι₀ m hf
    φ₀ := CommRingCat.ofHom (toOverlap₀ f)
    φ₁ := CommRingCat.ofHom (toOverlap₁ m hf)
    h₀ := rfl
    h₁ := (isPullback_charts m hf).w.symm
    M₀ := ModuleCat.of (Chart₀ f) M₀
    M₁ := ModuleCat.of (Chart₁ m f) M₁
    M₀₁ := ModuleCat.of (Overlap f) M₀₁
    ρ₀ := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (toOverlap₀ f)).obj
        (ModuleCat.of (Overlap f) M₀₁))
      { toFun := G.res₀
        map_add' := map_add _
        map_smul' := fun z a => E.res₀_smul z a }
    ρ₁ := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (toOverlap₁ m hf)).obj
        (ModuleCat.of (Overlap f) M₀₁))
      { toFun := G.res₁
        map_add' := map_add _
        map_smul' := fun z b => E.res₁_smul hf z b } }

theorem sigmaDatum_r₀ (a : M₀) : (sigmaDatum m hf E).r₀ a = G.res₀ a := rfl

theorem sigmaDatum_r₁ (b : M₁) : (sigmaDatum m hf E).r₁ b = G.res₁ b := rfl

theorem moduleOfEnd_algebraMap_smul {R : Type*} [CommRing R] {a : R} {M : Type*}
    [AddCommGroup M] [Module R M] (Y : M →ₗ[R] M) (hY : Y ∘ₗ Y = a • LinearMap.id) (r : R)
    (x : M) :
    letI := moduleOfEnd Y hY
    algebraMap R (QuadraticAlgebra R a 0) r • x = r • x := by
  let _ := moduleOfEnd Y hY
  rw [moduleOfEnd_smul, algebraMap_re, algebraMap_im, zero_smul, add_zero]

theorem isLocalizedModule_ρ₀ (hG : G.IsLocalizing) :
    IsLocalizedModule (.powers (show (sigmaDatum m hf E).R₀ from
      algebraMap k[X] (Chart₀ f) Polynomial.X)) (sigmaDatum m hf E).ρ₀.hom := by
  let _ := moduleOfEnd E.Y₀ E.sq₀
  let _ := moduleOfEnd E.Y₀₁ E.sq₀₁
  refine TwoChart.isLocalizedModule_of_semilinear (toOverlap₀ f) _ ?_ _ G.res₀ (fun _ => rfl)
    (fun (z : M₀₁) => ?_) (fun (a : M₀) ha => ?_)
  · have h := toOverlap₀_X_pow (f := f) 1
    rw [pow_one] at h
    exact h ▸ (isUnit_T (R := k) _).map _
  · obtain ⟨n, a, h⟩ := hG.exists_res₀ z
    exact ⟨n, a, h.trans ((congrArg (· • z) (toOverlap₀_X_pow n)).trans
      (moduleOfEnd_algebraMap_smul E.Y₀₁ E.sq₀₁ _ z)).symm⟩
  · obtain ⟨n, hn⟩ := hG.eq_zero₀ a ha
    exact ⟨n, ((congrArg (· • a) (map_pow (algebraMap k[X] (Chart₀ f)) Polynomial.X n).symm).trans
      (moduleOfEnd_algebraMap_smul E.Y₀ E.sq₀ _ a)).trans hn⟩

theorem isLocalizedModule_ρ₁ (hG : G.IsLocalizing) :
    IsLocalizedModule (.powers (show (sigmaDatum m hf E).R₁ from
      algebraMap k[X] (Chart₁ m f) Polynomial.X)) (sigmaDatum m hf E).ρ₁.hom := by
  let _ := moduleOfEnd E.Y₁ E.sq₁
  let _ := moduleOfEnd E.Y₀₁ E.sq₀₁
  refine TwoChart.isLocalizedModule_of_semilinear (toOverlap₁ m hf) _ ?_ _ G.res₁
    (fun _ => rfl) (fun (z : M₀₁) => ?_) (fun (a : M₁) ha => ?_)
  · have h := toOverlap₁_X_pow m hf 1
    rw [pow_one] at h
    exact h ▸ (isUnit_T (R := k) _).map _
  · obtain ⟨n, a, h⟩ := hG.exists_res₁ z
    exact ⟨n, a, h.trans ((congrArg (· • z) (toOverlap₁_X_pow m hf n)).trans
      (moduleOfEnd_algebraMap_smul E.Y₀₁ E.sq₀₁ _ z)).symm⟩
  · obtain ⟨n, hn⟩ := hG.eq_zero₁ a ha
    exact ⟨n, ((congrArg (· • a)
      (map_pow (algebraMap k[X] (Chart₁ m f)) Polynomial.X n).symm).trans
      (moduleOfEnd_algebraMap_smul E.Y₁ E.sq₁ _ a)).trans hn⟩

/-! ### The overlap in each chart -/

theorem range_overlapChart₀ : Set.range (overlapChart₀ f) =
    (PrimeSpectrum.basicOpen (algebraMap k[X] (Chart₀ f) Polynomial.X) :
      Set (PrimeSpectrum (Chart₀ f))) := by
  let _ := (toOverlap₀ f).toAlgebra
  have := isLocalization_away₀ f.natDegree (f := f) (by lia)
  exact PrimeSpectrum.localization_away_comap_range (Overlap f)
    (algebraMap k[X] (Chart₀ f) Polynomial.X)

theorem range_overlapChart₁ : Set.range (overlapChart₁ m hf) =
    (PrimeSpectrum.basicOpen (algebraMap k[X] (Chart₁ m f) Polynomial.X) :
      Set (PrimeSpectrum (Chart₁ m f))) := by
  let _ := (toOverlap₁ m hf).toAlgebra
  have := isLocalization_away₁ m hf
  exact PrimeSpectrum.localization_away_comap_range (Overlap f)
    (algebraMap k[X] (Chart₁ m f) Polynomial.X)

theorem ι₀_preimage_range_ι₁ : ι₀ m hf ⁻¹ᵁ (ι₁ m hf).opensRange =
    PrimeSpectrum.basicOpen (algebraMap k[X] (Chart₀ f) Polynomial.X) := by
  refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
  have hpb := isPullback_charts m hf
  change (ι₀ m hf) x ∈ Set.range (ι₁ m hf) ↔ x ∈ (PrimeSpectrum.basicOpen
    (algebraMap k[X] (Chart₀ f) Polynomial.X) : Set (PrimeSpectrum (Chart₀ f)))
  rw [← range_overlapChart₀]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    refine ⟨hpb.isoPullback.inv z, ?_⟩
    rw [← hz, ← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst]
  · rintro ⟨z, rfl⟩
    exact ⟨overlapChart₁ m hf z, (congrArg (fun q : Spec (.of (Overlap f)) ⟶ Sigma m hf => q z)
      hpb.w).symm⟩

theorem ι₁_preimage_range_ι₀ : ι₁ m hf ⁻¹ᵁ (ι₀ m hf).opensRange =
    PrimeSpectrum.basicOpen (algebraMap k[X] (Chart₁ m f) Polynomial.X) := by
  refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
  have hpb := isPullback_charts m hf
  change (ι₁ m hf) x ∈ Set.range (ι₀ m hf) ↔ x ∈ (PrimeSpectrum.basicOpen
    (algebraMap k[X] (Chart₁ m f) Polynomial.X) : Set (PrimeSpectrum (Chart₁ m f)))
  rw [← range_overlapChart₁ m hf]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    refine ⟨hpb.isoPullback.inv z, ?_⟩
    rw [← hz, ← Scheme.Hom.comp_apply, hpb.isoPullback_inv_snd]
  · rintro ⟨z, rfl⟩
    exact ⟨overlapChart₀ f z, congrArg (fun q : Spec (.of (Overlap f)) ⟶ Sigma m hf => q z)
      hpb.w⟩

theorem preimage_range_ι₀ : ι₀ m hf ⁻¹ᵁ (ι₀ m hf).opensRange = ⊤ :=
  TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => Set.mem_range_self x)

theorem preimage_range_ι₁ : ι₁ m hf ⁻¹ᵁ (ι₁ m hf).opensRange = ⊤ :=
  TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x => Set.mem_range_self x)

theorem op01_chartCover_eq_inf : TwoChart.op01 (chartCover m hf) =
    (ι₀ m hf).opensRange ⊓ (ι₁ m hf).opensRange :=
  le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
    (le_iInf fun j => by fin_cases j; exacts [inf_le_left, inf_le_right])

theorem overlap_over : (overlapChart₀ f ≫ ι₀ m hf) ≫ (Sigma m hf ↘ Spec (.of k)) =
    Spec.map (CommRingCat.ofHom (algebraMap k (Overlap f))) := by
  rw [Category.assoc, ι₀_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) (RingHom.ext fun c =>
    QuadraticAlgebra.ext
      (show toLaurent (Polynomial.C c) = LaurentPolynomial.C c from Polynomial.toLaurent_C c)
      (show toLaurent (0 : k[X]) = 0 from map_zero _))

/-! ### The sheaf and its cohomology -/

theorem isScalarTower_moduleOfEnd_of_tower {R : Type*} [CommRing R] {a : R} {M : Type*}
    [AddCommGroup M] [Module R M] (K : Type*) [CommRing K] [Algebra K R] [Module K M]
    [IsScalarTower K R M] (Y : M →ₗ[R] M) (hY : Y ∘ₗ Y = a • LinearMap.id) :
    letI := moduleOfEnd Y hY
    IsScalarTower K (QuadraticAlgebra R a 0) M := by
  let _ := moduleOfEnd Y hY
  refine IsScalarTower.of_algebraMap_smul fun c x => ?_
  rw [IsScalarTower.algebraMap_apply K R (QuadraticAlgebra R a 0),
    moduleOfEnd_algebraMap_smul Y hY, algebraMap_smul]

variable [Module k M₀] [IsScalarTower k k[X] M₀] [Module k M₁] [IsScalarTower k k[X] M₁]
  [Module k M₀₁] [IsScalarTower k k[T;T⁻¹] M₀₁]

instance : Algebra k (sigmaDatum m hf E).R₀ := inferInstanceAs (Algebra k (Chart₀ f))

instance : Algebra k (sigmaDatum m hf E).R₁ := inferInstanceAs (Algebra k (Chart₁ m f))

instance : Algebra k (sigmaDatum m hf E).R₀₁ := inferInstanceAs (Algebra k (Overlap f))

instance : Module k (sigmaDatum m hf E).M₀ := inferInstanceAs (Module k M₀)

instance : Module k (sigmaDatum m hf E).M₁ := inferInstanceAs (Module k M₁)

instance : Module k (sigmaDatum m hf E).M₀₁ := inferInstanceAs (Module k M₀₁)

instance : IsScalarTower k (sigmaDatum m hf E).R₀ (sigmaDatum m hf E).M₀ :=
  isScalarTower_moduleOfEnd_of_tower k E.Y₀ E.sq₀

instance : IsScalarTower k (sigmaDatum m hf E).R₁ (sigmaDatum m hf E).M₁ :=
  isScalarTower_moduleOfEnd_of_tower k E.Y₁ E.sq₁

instance : IsScalarTower k (sigmaDatum m hf E).R₀₁ (sigmaDatum m hf E).M₀₁ :=
  isScalarTower_moduleOfEnd_of_tower k E.Y₀₁ E.sq₀₁

omit [Module k M₀] [IsScalarTower k k[X] M₀] [Module k M₁] [IsScalarTower k k[X] M₁]
  [Module k M₀₁] [IsScalarTower k k[T;T⁻¹] M₀₁] in
theorem sigmaDatum_isGluing (hG : G.IsLocalizing) :
    (sigmaDatum m hf E).IsGluing (Sigma m hf ↘ Spec (.of k)) (chartCover m hf) where
  hj₀ := ι₀_over m hf
  hj₁ := ι₁_over m hf
  hj₀₁ := overlap_over m hf
  exists_g := ⟨_, _, isLocalizedModule_ρ₀ m hf E hG, isLocalizedModule_ρ₁ m hf E hG,
    (by rw [op1_chartCover, Scheme.Hom.image_top_eq_opensRange]
        exact ι₀_preimage_range_ι₁ m hf),
    (by rw [op01_chartCover_eq_inf]
        exact (congrArg (ι₀ m hf ⁻¹ᵁ (ι₀ m hf).opensRange ⊓ ·)
          (ι₀_preimage_range_ι₁ m hf)).trans (inf_eq_right.2 (le_top.trans
            (preimage_range_ι₀ m hf).ge))),
    (by rw [op0_chartCover, Scheme.Hom.image_top_eq_opensRange]
        exact ι₁_preimage_range_ι₀ m hf),
    (by rw [op01_chartCover_eq_inf]
        exact (congrArg (· ⊓ ι₁ m hf ⁻¹ᵁ (ι₁ m hf).opensRange)
          (ι₁_preimage_range_ι₀ m hf)).trans (inf_eq_left.2 (le_top.trans
            (preimage_range_ι₁ m hf).ge)))⟩
  top₀ := by rw [op0_chartCover]; exact (ι₀ m hf).preimage_image_eq ⊤
  top₁ := by rw [op1_chartCover]; exact (ι₁ m hf).preimage_image_eq ⊤
  top₀₁ := by rw [op01_chartCover]; exact (overlapChart₀ f ≫ ι₀ m hf).preimage_image_eq ⊤

/-- The quasi-coherent sheaf on `Σ` of a sheaf given by charts. -/
def sigmaSheaf : (Sigma m hf).Modules := (sigmaDatum m hf E).glued

instance : (sigmaSheaf m hf E).IsQuasicoherent := by
  have : QuasiCompact (sigmaDatum m hf E).j₀ := inferInstanceAs (QuasiCompact (ι₀ m hf))
  have : QuasiCompact (sigmaDatum m hf E).j₁ := inferInstanceAs (QuasiCompact (ι₁ m hf))
  have : QuasiCompact (sigmaDatum m hf E).j₀₁ :=
    inferInstanceAs (QuasiCompact (overlapChart₀ f ≫ ι₀ m hf))
  have : QuasiSeparated (sigmaDatum m hf E).j₀ := inferInstanceAs (QuasiSeparated (ι₀ m hf))
  have : QuasiSeparated (sigmaDatum m hf E).j₁ := inferInstanceAs (QuasiSeparated (ι₁ m hf))
  have : QuasiSeparated (sigmaDatum m hf E).j₀₁ :=
    QuasiSeparated.of_quasiSeparatedSpace (overlapChart₀ f ≫ ι₀ m hf)
  exact (sigmaDatum m hf E).isQuasicoherent_glued

/-- The Čech differential of the gluing, on the modules of `sigmaDatum`. -/
def sigmaCech : ((sigmaDatum m hf E).M₀ × (sigmaDatum m hf E).M₁) →ₗ[k] (sigmaDatum m hf E).M₀₁ :=
  G.cech

/-- **The sheaf of a `LineGluing` with `SheafData` is modelled by its charts.** -/
def sigmaModel (hG : G.IsLocalizing) :
    TwoChart.Model (Sigma m hf ↘ Spec (.of k)) (chartCover m hf) (sigmaSheaf m hf E)
      (sigmaCech m hf E) :=
  (sigmaDatum_isGluing m hf E hG).model _ (fun _ => rfl)

/-- `H⁰(Σ, F) ≃ G.sections`. -/
def cohomologyZeroSheafEquiv (hG : G.IsLocalizing) :
    cohomologyOverField k (Sigma m hf ↘ Spec (.of k)) (sigmaSheaf m hf E) 0 ≃ₗ[k] G.sections :=
  (cohomologyZeroEquiv m hf _).trans (sigmaModel m hf E hG).kerEquiv

/-- `H¹(Σ, F) ≃ G.H1`. -/
def cohomologyOneSheafEquiv (hG : G.IsLocalizing) :
    cohomologyOverField k (Sigma m hf ↘ Spec (.of k)) (sigmaSheaf m hf E) 1 ≃ₗ[k] G.H1 :=
  (cohomologyOneEquiv m hf _).trans (sigmaModel m hf E hG).cokerEquiv

end AbelianPetri.Spectral.DoubleCover
