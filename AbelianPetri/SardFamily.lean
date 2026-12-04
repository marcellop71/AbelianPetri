/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLLeray
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.Cokernel
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.GradedSplitting
import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.AdicQuotientDerivedLimit
import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.IdealPowerQuasicoherent
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsComplete
import StacksFrontier.AlgebraicGeometry.FormalGeometry.FormalPullback
import StacksFrontier.AlgebraicGeometry.CohomologyGlobalSectionScalar.Basic
import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.ShortExact
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.Denominators
import Mathlib.RingTheory.Flat.Localization

/-! # The universal curve along a tangent vector, `0 → A → A_ε → A → 0`, and the Brill–Noether
strata -/

/-!
# `UniversalCurveBaseChange`

`h = (pr₁, dualPt c u) : X[ε] → X × 𝔸ⁿ` makes `X[ε] = (X × 𝔸ⁿ) ×_{𝔸ⁿ} Spec ℂ[ε]`
(`isPullback_hMap`). Zero schemes of an invertible module commute with pullback
(`GoodNeighbourhood.zeroScheme_pullback_eq_comap`), and `h^* Σ xᵢ bᵢ = Σ (cᵢ + uᵢ ε) bᵢ = t + ε u`
through `h^* pr^* L ≅ pr^* L` (`linZ_eq_comap`). Pasting the cartesian squares gives the iso.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

theorem pullbackGlobal_eq_pgs {W Z : Scheme.{0}} (h : W ⟶ Z) (F : Z.Modules) (a : Γ(F, ⊤)) :
    pullbackGlobal h F a = pullbackGlobalSections h F a := by
  rw [SectionsEqualizer.pullbackGlobalSections_unit]
  rfl

variable (X) in
/-- `h = (pr₁, dualPt c u) : X[ε] → X × 𝔸ⁿ`. -/
noncomputable def hMap (c u : Fin n → ℂ) :
    pullback X.hom dualStructure ⟶ pullback X.hom (affStr n) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ dualPt c u)
    (by rw [pullback.condition, Category.assoc, dualPt_affStr])

@[reassoc (attr := simp)]
theorem hMap_fst (c u : Fin n → ℂ) :
    hMap X c u ≫ pullback.fst X.hom (affStr n) = pullback.fst X.hom dualStructure :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem hMap_snd (c u : Fin n → ℂ) :
    hMap X c u ≫ pullback.snd X.hom (affStr n) = pullback.snd X.hom dualStructure ≫ dualPt c u :=
  pullback.lift_snd _ _ _

variable (X) in
/-- `X[ε] = (X × 𝔸ⁿ) ×_{𝔸ⁿ} Spec ℂ[ε]`. -/
theorem isPullback_hMap (c u : Fin n → ℂ) :
    IsPullback (hMap X c u) (pullback.snd X.hom dualStructure) (pullback.snd X.hom (affStr n))
      (dualPt c u) := by
  refine IsPullback.of_right ?_ (hMap_snd c u) (IsPullback.of_hasPullback X.hom (affStr n))
  rw [hMap_fst, dualPt_affStr]
  exact IsPullback.of_hasPullback X.hom dualStructure

variable (X) in
/-- `ℂ[ε] → Γ(X[ε], 𝒪)`. -/
noncomputable abbrev Ψ : DualNumber ℂ →+* Γ(pullback X.hom dualStructure, ⊤) :=
  ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv ≫ (pullback.snd X.hom dualStructure).appTop).hom

theorem spec_appTop_ΓSpecIso_inv {R S : CommRingCat.{0}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) :=
  (congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso_inv_naturality f)).symm

/-- `h^* xᵢ = cᵢ + uᵢ ε`. -/
theorem hMap_coordA (c u : Fin n → ℂ) (i : Fin n) :
    (hMap X c u).appTop (coordA X i) =
      Ψ X (algebraMap ℂ (DualNumber ℂ) (c i) + u i • DualNumber.eps) := by
  have h1 : (hMap X c u).appTop (coordA X i) =
      (pullback.snd X.hom dualStructure ≫ dualPt c u).appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv.hom (MvPolynomial.X i)) := by
    rw [← hMap_snd]; rfl
  rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, dualPt, spec_appTop_ΓSpecIso_inv]
  simp only [CommRingCat.hom_ofHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  rfl

/-- `pr^* (scalars z) = z`. -/
theorem fst_scalars (z : ℂ) :
    (pullback.fst X.hom dualStructure).appTop (scalars X z) =
      Ψ X (algebraMap ℂ (DualNumber ℂ) z) := by
  have h1 : (pullback.fst X.hom dualStructure).appTop (scalars X z) =
      (pullback.fst X.hom dualStructure ≫ X.hom).appTop
        ((Scheme.ΓSpecIso (.of ℂ)).inv.hom z) := rfl
  rw [h1, pullback.condition, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    spec_appTop_ΓSpecIso_inv]
  rfl

theorem epsFn_eq : epsFn X = Ψ X DualNumber.eps := rfl

theorem pullbackGlobal_comb (k : Fin n → ℂ) (b : Fin n → Γ(L, ⊤)) :
    pullbackGlobal (pullback.fst X.hom dualStructure) L (comb X L b k) =
      ∑ i, Ψ X (algebraMap ℂ (DualNumber ℂ) (k i)) •
        pullbackGlobalSections (pullback.fst X.hom dualStructure) L (b i) := by
  rw [pullbackGlobal_eq_pullSec, pullSec, comb, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SectionsEqualizer.pullbackGlobalSections_smul, fst_scalars]

/-- `t + ε u = Σ (cᵢ + uᵢ ε) bᵢ`. -/
theorem sectionEps_eq_sum (b : Fin n → Γ(L, ⊤)) (c u : Fin n → ℂ) :
    sectionEps X L b c u =
      ∑ i, Ψ X (algebraMap ℂ (DualNumber ℂ) (c i) + u i • DualNumber.eps) •
        pullbackGlobalSections (pullback.fst X.hom dualStructure) L (b i) := by
  rw [sectionEps, pullbackGlobal_comb, pullbackGlobal_comb, epsFn_eq, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : algebraMap ℂ (DualNumber ℂ) (c i) + u i • DualNumber.eps =
      algebraMap ℂ (DualNumber ℂ) (c i) + DualNumber.eps * algebraMap ℂ (DualNumber ℂ) (u i) := by
    rw [mul_comm, ← Algebra.smul_def]
  rw [hd, map_add, map_mul, add_smul, mul_smul]

/-- Replacing `h ≫ pr₁` by `pr₁` (equal morphisms). -/
theorem zeroScheme_congr_fst (k : pullback X.hom dualStructure ⟶ X.left)
    (hk : k = pullback.fst X.hom dualStructure) (r : Fin n → Γ(pullback X.hom dualStructure, ⊤))
    (b : Fin n → Γ(L, ⊤)) :
    Stacks.RegularSectionSequence.zeroScheme _ ((Scheme.Modules.pullback k).obj L)
        (∑ i, r i • pullbackGlobalSections k L (b i)) =
      Stacks.RegularSectionSequence.zeroScheme _ (epsBundle X L)
        (∑ i, r i • pullbackGlobalSections (pullback.fst X.hom dualStructure) L (b i)) := by
  subst hk; rfl

/-- **`V(t + ε u) = h^{-1} 𝒞`.** -/
theorem linZ_eq_comap [Stacks.Ample.IsInvertibleModule X.left L] (b : Fin n → Γ(L, ⊤))
    (c u : Fin n → ℂ) : linZ b c u = (univCurve b).comap (hMap X c u) := by
  have hL : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ L)
  have i1 : SheafOfModules.IsInvertible (pullback X.hom (affStr n)).sheaf.obj
      (pullback X.hom (affStr n)).ringCatSheaf.property
      ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) :=
    isInvertible_pullbackObj _ L
  have i2 : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property
      ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n)) ⋙
        Scheme.Modules.pullback (hMap X c u)).obj L) :=
    isInvertible_pullbackObj (hMap X c u) _
  have i3 : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property
      ((Scheme.Modules.pullback (hMap X c u ≫ pullback.fst X.hom (affStr n))).obj L) :=
    isInvertible_pullbackObj _ L
  have e1 := GoodNeighbourhood.zeroScheme_pullback_eq_comap (hMap X c u)
    ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) (univSection b)
  have hsec : Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackComp (hMap X c u) (pullback.fst X.hom (affStr n))).app L).hom ⊤
      (pullbackGlobalSections (hMap X c u)
        ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L) (univSection b)) =
      ∑ i, Ψ X (algebraMap ℂ (DualNumber ℂ) (c i) + u i • DualNumber.eps) •
        pullbackGlobalSections (hMap X c u ≫ pullback.fst X.hom (affStr n)) L (b i) := by
    rw [univSection, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SectionsEqualizer.pullbackGlobalSections_smul, Scheme.Modules.Hom.app_smul,
      pullbackGlobal_eq_pgs, hMap_coordA,
      ← SectionsEqualizer.pullbackGlobalSections_comp (hMap X c u) _ L (b i)]
    rfl
  have e2 := zeroScheme_eq_of_iso
    ((Scheme.Modules.pullbackComp (hMap X c u) (pullback.fst X.hom (affStr n))).app L) hsec
  have e3 := zeroScheme_congr_fst (hMap X c u ≫ pullback.fst X.hom (affStr n)) (hMap_fst c u)
    (fun i => Ψ X (algebraMap ℂ (DualNumber ℂ) (c i) + u i • DualNumber.eps)) b
  rw [linZ, sectionEps_eq_sum, ← e3]
  exact e2.symm.trans e1

/-- `𝒞 ×_{𝔸ⁿ} Spec ℂ[ε]` is `𝒞 ×_{X × 𝔸ⁿ} X[ε]`. -/
theorem isPullback_univToXeps (b : Fin n → Γ(L, ⊤)) (c u : Fin n → ℂ) :
    IsPullback (pullback.fst (univQ b) (dualPt c u)) (univToXeps b (dualPt c u) (dualPt_affStr c u))
      (univCurve b).subschemeι (hMap X c u) := by
  have hsnd : univToXeps b (dualPt c u) (dualPt_affStr c u) ≫ pullback.snd X.hom dualStructure =
      pullback.snd (univQ b) (dualPt c u) := pullback.lift_snd _ _ _
  have hfst : univToXeps b (dualPt c u) (dualPt_affStr c u) ≫ pullback.fst X.hom dualStructure =
      pullback.fst (univQ b) (dualPt c u) ≫ (univCurve b).subschemeι ≫
        pullback.fst X.hom (affStr n) := pullback.lift_fst _ _ _
  refine IsPullback.of_bot (h₃₁ := dualPt c u) (v₂₁ := pullback.snd X.hom dualStructure)
    (v₂₂ := pullback.snd X.hom (affStr n)) ?_ ?_ (isPullback_hMap X c u)
  · rw [hsnd]
    exact IsPullback.of_hasPullback (univQ b) (dualPt c u)
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hMap_fst, hfst]
    · rw [Category.assoc, Category.assoc, hMap_snd, reassoc_of% hsnd, ← pullback.condition]

/-- **`UniversalCurveBaseChange`.** -/
theorem universalCurveBaseChange [Stacks.Ample.IsInvertibleModule X.left L] :
    UniversalCurveBaseChange X L n := by
  intro b c u
  have hC := (GoodNeighbourhood.isPullback_comap_subschemeι (univCurve b) (hMap X c u)).flip
  have hP := isPullback_univToXeps b c u
  rw [linZ_eq_comap]
  exact ⟨hP.isoIsPullback _ _ hC, IsPullback.isoIsPullback_hom_snd _ _ hP hC⟩

end Sard
end AbelianPetri

/-!
# `EpsSequence`

`Z` is flat over `R = ℂ[ε]` (`v.flat`) and `A_ε` is invertible, so over every affine open
`Γ(A_ε, U)` is flat over `R`; hence `ker(ε ·) = ε Γ(A_ε, U)` (`ker_eps_smul`). Let
`π : A_ε → A_ε / ε A_ε`. Multiplication by `ε` induces `A_ε / ε A_ε ≅ ker π` (`isIso_mulK`, checked
on affine sections), so `0 → ker π → A_ε → A_ε / ε A_ε → 0` is the sequence, and
`A_ε / ε A_ε = j_* j^* A_ε` because `j : C_t → Z` is cut out by `ε` (`v.isPullback`,
`ker_j`, `idealQuotientPushforwardIso`).

The three general lemmas `flat_baseSectionHom'`, `flat_sections_of_isInvertible'`,
`ker_eq_baseIdealSheaf'` are the proofs of `Stacks.CubeOpenAtUnit.flat_baseSectionHom`,
`…flat_sections_of_isInvertible` and `…ker_eq_baseIdealSheaf_of_isPullback`, whose modules are not
built in this environment.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Algebraization
open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)
open Stacks.Coherent (baseSectionHom baseIdealSheaf_ideal_eq_map)

namespace AbelianPetri
namespace Sard
namespace EpsSeq

/-! ### General lemmas (copied proofs, see the module docstring) -/

theorem flat_baseSectionHom' {R : Type} [CommRing R] {X : Scheme.{0}}
    (g : X ⟶ Spec (.of R)) [Flat g] (U : X.affineOpens) :
    (baseSectionHom R g U.1).Flat := by
  have hle : U.1 ≤ g ⁻¹ᵁ ⊤ := le_top
  have heq : baseSectionHom R g U.1 =
      (g.appLE ⊤ U.1 hle).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom := by
    simp only [baseSectionHom, Scheme.Hom.appLE, CommRingCat.hom_comp]
    rfl
  rw [heq]
  exact RingHom.Flat.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    (HasRingHomProperty.appLE @Flat g ‹Flat g› ⟨⊤, isAffineOpen_top _⟩ U hle)

theorem flat_stalk' {X : Scheme.{0}} (N : X.Modules)
    [hfree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
      (J := Opens.grothendieckTopology X) N 1]
    {U : X.Opens} (hU : IsAffineOpen U) (y : U) :
    letI := Stacks.ModuleStalkSpecialization.sectionsStalkModule N y.2
    Module.Flat Γ(X, U) (N.presheaf.stalk y.1) := by
  let := Stacks.ModuleStalkSpecialization.stalkModule N y.1
  let := Stacks.ModuleStalkSpecialization.sectionsStalkModule N y.2
  let := (X.presheaf.germ U y.1 y.2).hom.toAlgebra
  have := Stacks.ModuleStalkSpecialization.isScalarTower_sectionsStalk N y.2
  have : Module.Free (X.presheaf.stalk y.1) (N.presheaf.stalk y.1) :=
    AlgebraicGeometry.SheafOfModules.free_stalk_of_isFiniteLocallyFreeOfRank N 1 y.1
  have : IsLocalization.AtPrime (X.presheaf.stalk y.1) (hU.primeIdealOf y).asIdeal :=
    hU.isLocalization_stalk y
  have : Module.Flat Γ(X, U) (X.presheaf.stalk y.1) :=
    IsLocalization.flat _ (hU.primeIdealOf y).asIdeal.primeCompl
  have : Module.Flat (X.presheaf.stalk y.1) (N.presheaf.stalk y.1) := Module.Flat.of_free
  exact Module.Flat.trans Γ(X, U) (X.presheaf.stalk y.1) (N.presheaf.stalk y.1)

theorem flat_sections_of_isInvertible' {X : Scheme.{0}} (N : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N]
    (U : X.affineOpens) : Module.Flat Γ(X, U.1) Γ(N, U.1) := by
  have hfree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := X.Opens)
      (J := Opens.grothendieckTopology X) N 1 :=
    (Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X N).mp
      inferInstance
  have : N.IsQuasicoherent := by
    obtain ⟨q, hq, -⟩ := hfree.exists_isFiniteLocallyFreeOfRankData
    have := hq
    exact q.quasiCoherentData.isQuasicoherent
  have hU := U.2
  refine Module.flat_of_localized_maximal (R := Γ(X, U.1)) (M := Γ(N, U.1))
    fun P hP => ?_
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.forgetToTop.map hU.isoSpec.hom)).2 (⟨P, hP.isPrime⟩ : PrimeSpectrum Γ(X, U.1))
  obtain rfl : P = (hU.primeIdealOf y).asIdeal := congrArg PrimeSpectrum.asIdeal hy.symm
  let := Stacks.ModuleStalkSpecialization.sectionsStalkModule N y.2
  have : IsLocalizedModule (hU.primeIdealOf y).asIdeal.primeCompl
      (Stacks.ModuleStalkSpecialization.germₗ N y.2) :=
    Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ N hU y.2
  have := flat_stalk' N hU y
  exact Module.Flat.of_linearEquiv (IsLocalizedModule.iso (hU.primeIdealOf y).asIdeal.primeCompl
    (Stacks.ModuleStalkSpecialization.germₗ N y.2))

theorem ker_eq_baseIdealSheaf' {R k : Type} [CommRing R] [Field k]
    (φ₀ : R →+* k) (hφ₀ : Function.Surjective φ₀) {P W : Scheme.{0}}
    (f : P ⟶ Spec (.of R)) (s : W ⟶ P) (h : W ⟶ Spec (.of k))
    (hsq : IsPullback s h f (Spec.map (CommRingCat.ofHom φ₀))) :
    IsClosedImmersion s ∧ s.ker = baseIdealSheaf R (RingHom.ker φ₀) f ^ 1 := by
  let ψ : R ⧸ RingHom.ker φ₀ ≃+* k := RingHom.quotientKerEquivOfSurjective hφ₀
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ₀)))
  let ψs : Spec (.of k) ≅ Spec (.of (R ⧸ RingHom.ker φ₀)) :=
    Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso ψ).op
  have hcomp : Spec.map (CommRingCat.ofHom φ₀) = ψs.hom ≫ q := by
    change _ = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ q
    rw [← Spec.map_comp]
    congr 1
  have H : IsPullback s (h ≫ ψs.hom) f q :=
    hsq.of_iso (Iso.refl _) (Iso.refl _) ψs (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [hcomp])
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_quotient_mk (R := .of R) _
  rw [← H.isoPullback_hom_fst]
  refine ⟨inferInstance, ?_⟩
  rw [Scheme.Hom.ker_comp_of_isIso, pow_one]
  exact (Stacks.PuncturedSpectrumPicard.baseIdealSheaf_eq_ker_pullback_fst _ _ _).symm

/-! ### `ℂ[ε]` -/

/-- `(ε) = ker(ℂ[ε] → ℂ)`. -/
abbrev epsIdeal : Ideal (DualNumber ℂ) := RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

theorem mem_epsIdeal_iff (x : DualNumber ℂ) : x ∈ epsIdeal ↔ x.fst = 0 := Iff.rfl

theorem eps_mul_eq_zero_iff (x : DualNumber ℂ) : DualNumber.eps * x = 0 ↔ x.fst = 0 := by
  constructor
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simpa using this
  · intro h
    ext
    · simp
    · simp [h]

theorem epsIdeal_eq_span : epsIdeal = Ideal.span {(DualNumber.eps : DualNumber ℂ)} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · rw [mem_epsIdeal_iff] at hx
    refine Ideal.mem_span_singleton'.2 ⟨TrivSqZeroExt.inl x.snd, ?_⟩
    ext
    · simp [hx]
    · simp
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change (DualNumber.eps : DualNumber ℂ).fst = 0
    simp

/-- **Over a flat `ℂ[ε]`-module, `ker(ε ·) = ε M`.** -/
theorem ker_eps_smul {M : Type} [AddCommGroup M] [Module (DualNumber ℂ) M]
    [Module.Flat (DualNumber ℂ) M] (y : M) (hy : (DualNumber.eps : DualNumber ℂ) • y = 0) :
    ∃ x : M, y = (DualNumber.eps : DualNumber ℂ) • x := by
  let f : DualNumber ℂ →ₗ[DualNumber ℂ] DualNumber ℂ :=
    LinearMap.mulRight (DualNumber ℂ) (DualNumber.eps : DualNumber ℂ)
  have hf : Function.Exact f f := by
    intro z
    constructor
    · intro hz
      change z * DualNumber.eps = 0 at hz
      rw [mul_comm, eps_mul_eq_zero_iff] at hz
      refine ⟨TrivSqZeroExt.inl z.snd, ?_⟩
      change TrivSqZeroExt.inl z.snd * DualNumber.eps = z
      ext
      · simp [hz]
      · simp
    · rintro ⟨w, rfl⟩
      change w * DualNumber.eps * DualNumber.eps = 0
      rw [mul_assoc, DualNumber.eps_mul_eps, mul_zero]
  have hT := Module.Flat.rTensor_exact M hf
  let e := TensorProduct.lid (DualNumber ℂ) M
  have hlin : e.toLinearMap ∘ₗ f.rTensor M =
      LinearMap.lsmul (DualNumber ℂ) M (DualNumber.eps : DualNumber ℂ) ∘ₗ e.toLinearMap :=
    TensorProduct.ext' fun r m => by
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
        LinearMap.lsmul_apply]
      change (r * DualNumber.eps) • m = DualNumber.eps • r • m
      rw [mul_smul, smul_comm]
  have he : ∀ t, e (f.rTensor M t) = (DualNumber.eps : DualNumber ℂ) • e t :=
    fun t => LinearMap.congr_fun hlin t
  have h0 : f.rTensor M (e.symm y) = 0 := by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, hy, map_zero]
  obtain ⟨s, hs⟩ := (hT (e.symm y)).1 h0
  refine ⟨e s, ?_⟩
  rw [← he, hs, LinearEquiv.apply_symm_apply]

theorem eps_mem_epsIdeal : (DualNumber.eps : DualNumber ℂ) ∈ epsIdeal := by
  rw [epsIdeal_eq_span]; exact Ideal.mem_span_singleton_self _

theorem epsIdeal_sq : epsIdeal ^ 2 = ⊥ := by
  rw [epsIdeal_eq_span, Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
  exact Ideal.span_singleton_eq_bot.2 rfl

/-! ### `A / ε A ≅ ε A` on a flat `ℂ[ε]`-scheme -/

section Sheaf

variable {Z : Scheme.{0}} (g : Z ⟶ Spec (.of (DualNumber ℂ))) (G : Z.Modules)

theorem comp_app_apply {M N K : Z.Modules} (f : M ⟶ N) (h : N ⟶ K) (U : Z.Opens)
    (x : Γ(M, U)) : (f ≫ h).app U x = h.app U (f.app U x) := rfl

theorem hom_ext_affine {M N : Z.Modules} (φ ψ : M ⟶ N)
    (h : ∀ U : Z.affineOpens, φ.app U.1 = ψ.app U.1) : φ = ψ := by
  apply (Scheme.Modules.toPresheaf Z).map_injective
  let N' : TopCat.Sheaf AddCommGrpCat Z := ⟨N.presheaf, N.isSheaf⟩
  exact TopCat.Sheaf.hom_ext M.presheaf N' (B := fun U : Z.affineOpens => U.1)
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using Z.isBasis_affineOpens)
    h

/-- `(ε) · 𝒪_Z`. -/
noncomputable abbrev Jε : Z.IdealSheafData := baseIdealSheaf (DualNumber ℂ) epsIdeal g

/-- `A / ε A`. -/
noncomputable abbrev quo1 : Z.Modules := idealPowerQuotient (Jε g) 1 G

/-- `A → A / ε A`. -/
noncomputable abbrev π1 : G ⟶ quo1 g G :=
  cokernel.π (C := Z.Modules) (idealPowerMultiple (Jε g) 1 G).ι

/-- `ℂ[ε] → Γ(Z, 𝒪)`. -/
noncomputable abbrev baseTop : DualNumber ℂ →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv ≫ g.appTop).hom

theorem restrictTop_baseTop (a : DualNumber ℂ) (U : Z.Opens) :
    AlgebraicGeometry.restrictTop (baseTop g a) U = baseSectionHom (DualNumber ℂ) g U a := rfl

theorem mem_smul_top_iff (U : Z.Opens) (s : Γ(G, U)) :
    s ∈ (epsIdeal.map (baseSectionHom (DualNumber ℂ) g U)) ^ 1 •
        (⊤ : Submodule Γ(Z, U) Γ(G, U)) ↔
      ∃ x : Γ(G, U), s = baseSectionHom (DualNumber ℂ) g U DualNumber.eps • x := by
  rw [pow_one, epsIdeal_eq_span, Ideal.map_span, Set.image_singleton,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, Submodule.mem_top, rfl⟩

variable [G.IsQuasicoherent]

theorem π1_app_eq_zero_iff (U : Z.affineOpens) (s : Γ(G, U.1)) :
    (π1 g G).app U.1 s = 0 ↔
      ∃ x : Γ(G, U.1), s = baseSectionHom (DualNumber ℂ) g U.1 DualNumber.eps • x := by
  rw [cokernel_π_idealPowerMultiple_app_eq_zero_iff, baseIdealSheaf_ideal_eq_map,
    mem_smul_top_iff]

theorem surjective_π1_app (U : Z.affineOpens) : Function.Surjective ((π1 g G).app U.1) :=
  AlgebraicGeometry.surjective_app_of_epi_of_isAffineOpen _ U.2

/-- Multiplication by `ε`, `A / ε A → A`. -/
noncomputable def mulMap : quo1 g G ⟶ G :=
  cokernel.desc (C := Z.Modules) (idealPowerMultiple (Jε g) 1 G).ι
    (AlgebraicGeometry.globalSmul (baseTop g DualNumber.eps) G) (by
      refine Stacks.Coherent.idealPowerMultiple_ι_comp_eq_zero_of_app_smul _ _ _
        fun U b hb y => ?_
      rw [AlgebraicGeometry.globalSmul_app, restrictTop_baseTop, smul_smul]
      rw [baseIdealSheaf_ideal_eq_map, pow_one] at hb
      have hm : baseSectionHom (DualNumber ℂ) g U.1 DualNumber.eps * b ∈
          (epsIdeal ^ 2).map (baseSectionHom (DualNumber ℂ) g U.1) := by
        rw [Ideal.map_pow, pow_two]
        exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ eps_mem_epsIdeal) hb
      rw [epsIdeal_sq, Ideal.map_bot, Ideal.mem_bot] at hm
      rw [hm, zero_smul])

omit [SheafOfModules.IsQuasicoherent G] in
theorem π1_mulMap : π1 g G ≫ mulMap g G = AlgebraicGeometry.globalSmul
    (baseTop g DualNumber.eps) G :=
  cokernel.π_desc _ _ _

theorem mulMap_π1 : mulMap g G ≫ π1 g G = 0 := by
  refine (cancel_epi (π1 g G)).1 ?_
  rw [← Category.assoc, π1_mulMap, comp_zero]
  refine hom_ext_affine _ _ fun U => ?_
  ext y
  change (π1 g G).app U.1
      ((AlgebraicGeometry.globalSmul (baseTop g DualNumber.eps) G).app U.1 y) = 0
  rw [AlgebraicGeometry.globalSmul_app, restrictTop_baseTop, π1_app_eq_zero_iff]
  exact ⟨y, rfl⟩

/-- `A / ε A → ker(A → A / ε A)`. -/
noncomputable def mulK : quo1 g G ⟶ kernel (C := Z.Modules) (π1 g G) :=
  kernel.lift (C := Z.Modules) _ (mulMap g G) (mulMap_π1 g G)

/-- **On `Z` flat over `ℂ[ε]`, `ε · : A / ε A → ε A` is an isomorphism** (`A` invertible). -/
theorem isIso_mulK [Flat g]
    [Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property G] :
    IsIso (mulK g G) := by
  refine Stacks.Algebraization.isIso_of_affine_sections_bijective _ fun U => ?_
  change Function.Bijective ((mulK g G).app U.1)
  let A := Γ(Z, U.1)
  let φU := baseSectionHom (DualNumber ℂ) g U.1
  let : Algebra (DualNumber ℂ) A := φU.toAlgebra
  let : Module (DualNumber ℂ) Γ(G, U.1) := Module.compHom Γ(G, U.1) φU
  have : IsScalarTower (DualNumber ℂ) A Γ(G, U.1) := ⟨fun a b m => by
    change (φU a * b) • m = φU a • b • m
    rw [mul_smul]⟩
  have : Module.Flat (DualNumber ℂ) A := flat_baseSectionHom' g U
  have : Module.Flat A Γ(G, U.1) := flat_sections_of_isInvertible' G U
  have : Module.Flat (DualNumber ℂ) Γ(G, U.1) := Module.Flat.trans (DualNumber ℂ) A Γ(G, U.1)
  have hι : Function.Injective ((kernel.ι (C := Z.Modules) (π1 g G)).app U.1) :=
    Stacks.Algebraization.app_injective_of_mono _ inferInstance U.1
  have hval : ∀ y : Γ(G, U.1), (kernel.ι (C := Z.Modules) (π1 g G)).app U.1
      ((mulK g G).app U.1 ((π1 g G).app U.1 y)) = φU DualNumber.eps • y := by
    intro y
    rw [← comp_app_apply, ← comp_app_apply, mulK, kernel.lift_ι, π1_mulMap,
      AlgebraicGeometry.globalSmul_app, restrictTop_baseTop]
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun z => ?_⟩
  · obtain ⟨y, rfl⟩ := surjective_π1_app g G U w
    have h0 := hval y
    rw [hw, map_zero] at h0
    obtain ⟨x, hx⟩ := ker_eps_smul (M := Γ(G, U.1)) y h0.symm
    rw [π1_app_eq_zero_iff]
    exact ⟨x, hx⟩
  · have hz : (π1 g G).app U.1 ((kernel.ι (C := Z.Modules) (π1 g G)).app U.1 z) = 0 := by
      rw [← comp_app_apply, kernel.condition]; rfl
    obtain ⟨x, hx⟩ := (π1_app_eq_zero_iff g G U _).1 hz
    exact ⟨(π1 g G).app U.1 x, hι (by rw [hval, ← hx])⟩

end Sheaf

end EpsSeq

open EpsSeq InfBN in
/-- **`EpsSequence`.** -/
theorem epsSequence : EpsSequence := by
  intro X L t v Aε hA
  have : Aε.IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule Aε
  have : Stacks.SheafOfModules.IsInvertible v.Z.presheaf v.Z.ringCatSheaf.property Aε := hA
  have := v.flat
  obtain ⟨hj, hker⟩ := ker_eq_baseIdealSheaf' (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
    (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩) (v.ι ≫ pullback.snd X.hom dualStructure) v.j
    (curveOf X L t) v.isPullback
  have := hj
  have := isIso_mulK (v.ι ≫ pullback.snd X.hom dualStructure) Aε
  have e1 := idealQuotientPushforwardIso
    (baseIdealSheaf (DualNumber ℂ) epsIdeal (v.ι ≫ pullback.snd X.hom dualStructure)) 1 Aε v.j hker
  refine
      ⟨ShortComplex.mk
          (kernel.ι (C := v.Z.Modules) (π1 (v.ι ≫ pullback.snd X.hom dualStructure) Aε))
    (π1 (v.ι ≫ pullback.snd X.hom dualStructure) Aε) (kernel.condition _),
    { exact := ShortComplex.exact_kernel (C := v.Z.Modules) _
      mono_f := equalizer.ι_mono (C := v.Z.Modules)
      epi_g := inferInstance },
    ⟨Iso.refl _⟩, ⟨(asIso (mulK _ Aε)).symm ≪≫ e1⟩, ⟨e1⟩⟩

end Sard
end AbelianPetri

/-!
# `ExistsPiecesUniversal` split

* (i) `BNStratumFamily` (named, true): a reduced stratum `W → 𝔸ⁿ`, finite type over `ℂ`, covering
  the failing curves, with an invertible family `𝒜` on `𝒞_W = 𝒞 ×_{𝔸ⁿ} W` (`𝒞 → W` proper and
  flat) whose fibre at each `ℂ`-point is `𝒪(D)` with `h⁰ = r + 1`. Construction: the reduced
  locally closed stratum `{h⁰ = r + 1, base-point free, Petri failing}` of `W^r_d` in the relative
  Picard scheme of `𝒞` over the smooth locus of `|L|`, replaced by a finite étale-local cover on
  which the tautological class is a line bundle.
* (ii) `GrauertDualNumbers` (named, true, general): a proper flat family over a reduced base of
  finite type over `ℂ` and an invertible module with constant `h⁰ = m` on the `ℂ`-fibres has
  `h⁰ ≥ 2m` on the restriction to every `Spec ℂ[ε] → W` (Grauert, [Stacks, Tag 0BDN]-type
  semicontinuity: `π_* 𝒜` locally free of rank `m` commuting with base change).
* (iii) the lifting-of-directions clause, proved here (`pieceUniversal_of`): along `ξ' : Spec ℂ[ε] →
  W`
  over `dualPt c u`, `𝒞_W ×_W Spec ℂ[ε] ≅ 𝒞 ×_{𝔸ⁿ, dualPt c u} Spec ℂ[ε]` (pasting), and the
  restriction of `𝒜` is the required extension (`extendsAtLeastAt_of_iso`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

/-- **Grauert for tangent vectors** (named, true). -/
def GrauertDualNumbers : Prop :=
  ∀ (W : Scheme.{0}) [IsReduced W] (s : W ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s]
    (P : Scheme.{0}) (q : P ⟶ W) [IsProper q] [Flat q] (𝒜 : P.Modules)
    [Stacks.Ample.IsInvertibleModule P 𝒜] (m : ℕ),
    (∀ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ →
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q w)
        ((Scheme.Modules.pullback (pullback.fst q w)).obj 𝒜) 0) = m) →
    ∀ ξ' : Spec (.of (DualNumber ℂ)) ⟶ W, ξ' ≫ s = dualStructure →
      2 * m ≤ Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q ξ' ≫ dualStructure)
        ((Scheme.Modules.pullback (pullback.fst q ξ')).obj 𝒜) 0)

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- **A Brill–Noether stratum with a family over the universal curve** (named, true). -/
structure BNStratumFamily (b : Fin n → Γ(L, ⊤)) (r d : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  red : IsReduced W
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  proper : IsProper (pullback.snd (univQ b) p)
  flat : Flat (pullback.snd (univQ b) p)
  𝒜 : (pullback (univQ b) p).Modules
  inv : Stacks.Ample.IsInvertibleModule _ 𝒜
  /-- constant `h⁰ = r + 1` on the `ℂ`-fibres -/
  h0fibre : ∀ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ →
    Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd (univQ b) p) w)
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) p) w)).obj 𝒜) 0) = r + 1
  cover : ∀ c, FailsWith X L n r d (comb X L b c) →
    ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c
  realize : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (_ : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
      (D K : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L (comb X L b c)) K ∧
      IsBasePointFree (curveOf X L (comb X L b c)) D ∧
      2 ≤ h0 (curveOf X L (comb X L b c)) D ∧ divDeg D < n ∧
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) ∧
      h0 (curveOf X L (comb X L b c)) D = r + 1 ∧
      ∀ jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
          pullback (univQ b) p,
        jW ≫ pullback.snd (univQ b) p = curveOf X L (comb X L b c) ≫ w →
        jW ≫ pullback.fst (univQ b) p ≫ (univCurve b).subschemeι ≫
            pullback.fst X.hom (affStr n) =
          (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι →
        Nonempty ((Scheme.Modules.pullback jW).obj 𝒜 ≅ lineBundle L (comb X L b c) D)

variable (X L n) in
/-- Every stratum has a family (named, true). -/
def ExistsBNStratumFamily : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (BNStratumFamily X L n b r d)

-- the unused hypothesis is part of the statement, which is not changed
set_option linter.unusedVariables false in
/-- **The lifting-of-directions clause**: a tangent `ξ'` of the stratum over `dualPt c u` gives the
extension on `𝒞 ×_{𝔸ⁿ, dualPt c u} Spec ℂ[ε]`. -/
theorem extendsAtLeastAt_of_family (hG : GrauertDualNumbers) {b : Fin n → Γ(L, ⊤)} {r d : ℕ}
    (F : BNStratumFamily X L n b r d) (c u : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ F.W)
    (hws : w ≫ F.s = 𝟙 _)
    [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
    [IsCurve ℂ (curveOf X L (comb X L b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
    (D : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ)
    (hD : h0 (curveOf X L (comb X L b c)) D = r + 1)
    (hfib : ∀ jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
          pullback (univQ b) F.p,
        jW ≫ pullback.snd (univQ b) F.p = curveOf X L (comb X L b c) ≫ w →
        jW ≫ pullback.fst (univQ b) F.p ≫ (univCurve b).subschemeι ≫
            pullback.fst X.hom (affStr n) =
          (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι →
        Nonempty ((Scheme.Modules.pullback jW).obj F.𝒜 ≅ lineBundle L (comb X L b c) D))
    (ξ' : Spec (.of (DualNumber ℂ)) ⟶ F.W) (hξw : dualClosedPoint ≫ ξ' = w)
    (hξp : ξ' ≫ F.p = dualPt c u) :
    ExtendsAtLeastAt L (comb X L b c) (pullback (univQ b) (dualPt c u))
      (univToXeps b (dualPt c u) (dualPt_affStr c u)) D := by
  have := F.ft
  have := F.red
  have := F.proper
  have := F.flat
  have := F.inv
  set qW := pullback.snd (univQ b) F.p
  set P' := pullback qW ξ'
  set f' : P' ⟶ (univCurve b).subscheme := pullback.fst qW ξ' ≫ pullback.fst (univQ b) F.p
  -- `P' = 𝒞 ×_{𝔸ⁿ} Spec ℂ[ε]`
  have H : IsPullback f' (pullback.snd qW ξ') (univQ b) (dualPt c u) := by
    rw [← hξp]
    exact (IsPullback.of_hasPullback qW ξ').paste_horiz (IsPullback.of_hasPullback (univQ b) F.p)
  set e := H.isoIsPullback _ _ (IsPullback.of_hasPullback (univQ b) (dualPt c u))
  have he1 : e.hom ≫ pullback.fst (univQ b) (dualPt c u) = f' :=
    IsPullback.isoIsPullback_hom_fst _ _ H _
  have he2 : e.hom ≫ pullback.snd (univQ b) (dualPt c u) = pullback.snd qW ξ' :=
    IsPullback.isoIsPullback_hom_snd _ _ H _
  set ι' := univToXeps b (dualPt c u) (dualPt_affStr c u)
  have hι1 : ι' ≫ pullback.fst X.hom dualStructure =
      pullback.fst (univQ b) (dualPt c u) ≫ (univCurve b).subschemeι ≫
        pullback.fst X.hom (affStr n) := pullback.lift_fst _ _ _
  have hι2 : ι' ≫ pullback.snd X.hom dualStructure = pullback.snd (univQ b) (dualPt c u) :=
    pullback.lift_snd _ _ _
  refine extendsAtLeastAt_of_iso e.symm (Z' := P') (ι' := e.hom ≫ ι')
    (by rw [Iso.symm_hom, Iso.inv_hom_id_assoc]) ?_
  refine ⟨(Scheme.Modules.pullback (pullback.fst qW ξ')).obj F.𝒜,
    isInvertible_pullbackObj _ _, ?_, ?_⟩
  · intro jC hjC
    have hsnd : jC ≫ pullback.snd qW ξ' =
        curveOf X L (comb X L b c) ≫ dualClosedPoint := by
      rw [← he2, ← hι2, ← Category.assoc, ← Category.assoc, Category.assoc jC e.hom ι', hjC]
      simp only [Category.assoc, sigma_snd]
      rfl
    obtain ⟨i⟩ := hfib (jC ≫ pullback.fst qW ξ')
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hsnd, Category.assoc, hξw])
      (by
        have h1 : jC ≫ e.hom ≫ ι' ≫ pullback.fst X.hom dualStructure =
            (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι := by
          rw [← Category.assoc, ← Category.assoc, Category.assoc jC e.hom ι', hjC,
            Category.assoc, sigma_fst, Category.comp_id]
        rw [← h1, hι1, ← Category.assoc e.hom, he1]
        simp only [f', Category.assoc])
    exact ⟨(Scheme.Modules.pullbackComp jC (pullback.fst qW ξ')).app F.𝒜 ≪≫ i⟩
  · have hstr : (e.hom ≫ ι') ≫ pullback.fst X.hom dualStructure ≫ X.hom =
        pullback.snd qW ξ' ≫ dualStructure := by
      rw [pullback.condition, ← Category.assoc, Category.assoc e.hom, hι2, he2]
    rw [hstr]
    exact hG F.W F.s (pullback (univQ b) F.p) qW F.𝒜 (h0 (curveOf X L (comb X L b c)) D)
        (fun w' hw' => (F.h0fibre w' hw').trans hD.symm) ξ'
      (by rw [← F.hover, ← Category.assoc, hξp, dualPt_affStr])

/-- **A stratum with a family is a piece over the universal curve** (given Grauert). -/
noncomputable def pieceUniversal_of (hG : GrauertDualNumbers) {b : Fin n → Γ(L, ⊤)} {r d : ℕ}
    (F : BNStratumFamily X L n b r d) : PieceUniversal X L n b r d where
  W := F.W
  s := F.s
  ft := F.ft
  qc := F.qc
  p := F.p
  hover := F.hover
  cover := F.cover
  realize c w hws hwp := by
    obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, hr, hfib⟩ := F.realize c w hws hwp
    refine ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, fun u ⟨ξ', hξw, hξp⟩ => ?_⟩
    exact extendsAtLeastAt_of_family hG F c u w hws D hr hfib ξ' hξw hξp

/-- **`ExistsPiecesUniversal` from the strata with families and Grauert.** -/
theorem existsPiecesUniversal_of (hG : GrauertDualNumbers) (hS : ExistsBNStratumFamily X L n) :
    ExistsPiecesUniversal X L n :=
  fun b hb r d hr hd =>
    let ⟨F⟩ := hS b hb r d hr hd
    ⟨pieceUniversal_of hG F⟩

end Sard

end AbelianPetri
