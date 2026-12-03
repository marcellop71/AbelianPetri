/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CokernelPairing
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
import StacksFrontier.AlgebraicGeometry.AmplePredicateBridge.Basic
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation

/-!
# The base locus of `|L|` by counting

`BaseLocus X L n` from three named geometric statements, by the counting argument:
`K(L)` (order `n²`) acts freely on the base locus, whose points have local intersection
multiplicities `≥ 1` summing to at most `L² = 2n`.

* `generates_of_commonZeroSet_eq_empty`: on an integral `X`, no common zero ⇒ `Generates`.
* `SimpleAt`, `ClosedBasePoints`, `LengthBound`, `FreeSymmetry` (for a `FamilyDivisors`).
* `commonZeroSet_eq_empty_of_lt`, `simpleAt_of_eq`: the counting.
* `chartSimpleBasePoints_of`: closed simple base points ⇒ `ChartSimpleBasePoints`.
* `AbelianPetri.baseLocus_of`: `BaseLocus X L n` from `BasePointsClosed`, `BaseLengthBound`,
  `KLTranslations`.
-/

open AlgebraicGeometry CategoryTheory Opposite Stacks.Bertini

universe u v

namespace AbelianPetri.BaseLocusCount

variable (D : FamilyDivisors.{u, v})

/-- **No common zero gives generation** (integral `X`): at a point outside `⋂ H_w`, some
section `ψ(w)` is outside its zero scheme, hence does not vanish there. -/
theorem generates_of_commonZeroSet_eq_empty [IsIntegral D.X] (h : D.commonZeroSet = ∅) :
    D.Generates := by
  have : SheafOfModules.IsInvertible D.X.sheaf.obj D.X.ringCatSheaf.property D.L := D.isInvertible
  unfold FamilyDivisors.Generates
  rw [Stacks.AmpleImmersionReduction.generatesStalks_iff_forall_exists_mem]
  intro x
  have hx : x ∉ D.commonZeroSet := by rw [h]; exact id
  simp only [FamilyDivisors.commonZeroSet, Set.mem_iInter, not_forall] at hx
  obtain ⟨w, hw⟩ := hx
  refine ⟨w, ?_⟩
  by_cases hs : D.sectionOf w = 0
  · exfalso
    apply hw
    change x ∈ (zeroScheme D.X D.L (D.sectionOf w)).supportSet
    rw [hs, zeroScheme_zero]
    change x ∈ ((⊥ : D.X.IdealSheafData).support : Set D.X)
    rw [Scheme.IdealSheafData.support_bot]
    trivial
  · set σ := Stacks.SheafOfModules.sectionsOfTop D.L (D.sectionOf w)
    have ht : σ.eval (op ⊤) = D.sectionOf w :=
      Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
    have hc := nonvanishingLocus_eq_compl_supportSet_zeroScheme D.L σ (by rw [ht]; exact hs)
    have hb := Stacks.AmplePredicateBridge.coe_nonvanishingOpen_eval D.X D.L σ
    change x ∈ (Stacks.NonvanishingOpen.nonvanishingOpen D.X D.L (D.sectionOf w) : Set D.X)
    rw [Stacks.NonvanishingOpen.coe_nonvanishingOpen, ← ht, ← hb]
    change x ∈ Stacks.SheafOfModules.nonvanishingLocus D.L σ
    rw [hc, ht]
    exact hw

/-- **Some member of the system is smooth at `x`**, read on every trivializing chart through
`x`: some chart equation is not in `m_x²`. -/
def SimpleAt (x : D.X) : Prop :=
  ∀ (c : D.Chart) (hx : x ∈ c.U), ∃ i, D.chartEquationIndex c.U c.triv i ∉
    (c.U.toScheme.toSpecΓ (⟨x, hx⟩ : c.U.toScheme)).asIdeal ^ 2

/-- The base points are closed points. -/
def ClosedBasePoints : Prop := ∀ x ∈ D.commonZeroSet, IsClosed ({x} : Set D.X)

/-- **Intersection count**: multiplicities `μ ≥ 1` on the base locus, `μ = 1` only at points
where some member is smooth, summing to at most `N` on every finite part of the base locus.
(For `|L|`: `μ = i_x(C₁, C₂)` for two general members, `N = C₁·C₂ = L²`.) -/
def LengthBound (N : ℕ) : Prop :=
  ∃ μ : D.X → ℕ, (∀ x ∈ D.commonZeroSet, 1 ≤ μ x ∧ (μ x = 1 → SimpleAt D x)) ∧
    ∀ s : Finset D.X, (↑s : Set D.X) ⊆ D.commonZeroSet → ∑ x ∈ s, μ x ≤ N

/-- **A group of order `M` acting freely on the base locus.** (For `|L|`: `K(L)` by
translations, `M = χ(L)² = n²`.) -/
def FreeSymmetry (M : ℕ) : Prop :=
  ∃ (G : Type) (_ : Fintype G), Fintype.card G = M ∧ ∃ τ : G → D.X → D.X,
    (∀ g x, x ∈ D.commonZeroSet → τ g x ∈ D.commonZeroSet) ∧
    ∀ g h x, x ∈ D.commonZeroSet → τ g x = τ h x → g = h

/-- The counting: an orbit plus `x` is a finite part of the base locus of size `≥ M`. -/
theorem exists_finset {M : ℕ} (hτ : FreeSymmetry D M) {x : D.X} (hx : x ∈ D.commonZeroSet) :
    ∃ s : Finset D.X, x ∈ s ∧ (↑s : Set D.X) ⊆ D.commonZeroSet ∧ M ≤ s.card := by
  classical
  obtain ⟨G, _, hcard, τ, hB, hfree⟩ := hτ
  let s := insert x (Finset.univ.image fun g => τ g x)
  refine ⟨s, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hx
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact hB g x hx
  · rw [← hcard]
    calc Fintype.card G = (Finset.univ.image fun g => τ g x).card := by
          rw [Finset.card_image_of_injective _ (fun g h e => hfree g h x hx e)]; rfl
      _ ≤ s.card := Finset.card_le_card (Finset.subset_insert _ _)

theorem card_le_sum {μ : D.X → ℕ} (hμ1 : ∀ x ∈ D.commonZeroSet, 1 ≤ μ x) (s : Finset D.X)
    (hs : (↑s : Set D.X) ⊆ D.commonZeroSet) : s.card ≤ ∑ x ∈ s, μ x := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun x hx => hμ1 x (hs hx)

/-- **`N < M` forces an empty base locus.** -/
theorem commonZeroSet_eq_empty_of_lt {N M : ℕ} (hμ : LengthBound D N) (hτ : FreeSymmetry D M)
    (hlt : N < M) : D.commonZeroSet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨μ, hμ1, hsum⟩ := hμ
  obtain ⟨s, -, hs, hM⟩ := exists_finset D hτ hx
  have := card_le_sum D (fun y hy => (hμ1 y hy).1) s hs
  have := hsum s hs
  omega

/-- **`N = M` forces every base point to be simple.** -/
theorem simpleAt_of_eq {N M : ℕ} (hμ : LengthBound D N) (hτ : FreeSymmetry D M) (heq : M = N) :
    ∀ x ∈ D.commonZeroSet, SimpleAt D x := by
  intro x hx
  obtain ⟨μ, hμ1, hsum⟩ := hμ
  obtain ⟨s, hxs, hs, hM⟩ := exists_finset D hτ hx
  have hle := hsum s hs
  have hge : ∑ y ∈ s, (1 : ℕ) = ∑ y ∈ s, μ y := by
    refine le_antisymm (Finset.sum_le_sum fun y hy => (hμ1 y (hs hy)).1) ?_
    rw [← Finset.card_eq_sum_ones]
    omega
  have hall := (Finset.sum_eq_sum_iff_of_le fun y hy => (hμ1 y (hs hy)).1).1 hge
  exact (hμ1 x hx).2 (hall x hxs).symm

/-- A point of a chart where all chart equations vanish lies in the base locus, and its prime
is the given one. -/
theorem exists_point_of_le (c : D.Chart) (p : Ideal Γ(c.U.toScheme, ⊤)) (hp : p.IsPrime)
    (h : ∀ i, D.chartEquationIndex c.U c.triv i ∈ p) :
    ∃ x : c.U.toScheme, c.U.toScheme.toSpecΓ x = ⟨p, hp⟩ ∧ c.U.ι x ∈ D.commonZeroSet := by
  let x : c.U.toScheme := c.U.toScheme.isoSpec.inv ⟨p, hp⟩
  have hxm : c.U.toScheme.toSpecΓ x = ⟨p, hp⟩ := by
    rw [← Scheme.isoSpec_hom]
    change (c.U.toScheme.isoSpec.inv ≫ c.U.toScheme.isoSpec.hom) _ = _
    rw [Iso.inv_hom_id]
    rfl
  have hle : Ideal.span (Set.range (D.chartEquation c.triv)) ≤ p := by
    rw [← FamilyDivisors.range_chartEquationIndex, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hx : x ∈ c.U.toScheme.zeroLocus (U := ⊤)
      ((Ideal.span (Set.range (D.chartEquation c.triv)) : Ideal _) : Set Γ(c.U.toScheme, ⊤)) := by
    rw [← Scheme.toSpecΓ_preimage_zeroLocus]
    change c.U.toScheme.toSpecΓ x ∈ (PrimeSpectrum.zeroLocus
      ((Ideal.span (Set.range (D.chartEquation c.triv)) : Ideal Γ(c.U.toScheme, ⊤)) :
        Set Γ(c.U.toScheme, ⊤)) : Set (PrimeSpectrum Γ(c.U.toScheme, ⊤)))
    rw [hxm]
    exact hle
  exact ⟨x, hxm, FamilyDivisors.image_zeroLocus_subset_commonZeroSet c.triv ⟨x, hx, rfl⟩⟩

/-- **Closed simple base points give `ChartSimpleBasePoints`.** -/
theorem chartSimpleBasePoints_of (hcl : ClosedBasePoints D)
    (hs : ∀ x ∈ D.commonZeroSet, SimpleAt D x) : SimpleBertini.ChartSimpleBasePoints D := by
  intro c
  refine ⟨fun p hp h => ?_, fun m hm h => ?_⟩
  · obtain ⟨x, hxp, hxB⟩ := exists_point_of_le D c p hp h
    have h2 : (c.U.ι : c.U.toScheme → D.X) ⁻¹' {c.U.ι x} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact c.U.ι.isOpenEmbedding.injective.eq_iff
    have hclx : IsClosed ({x} : Set c.U.toScheme) := by
      rw [← h2]
      exact (hcl _ hxB).preimage c.U.ι.continuous
    let hom := Scheme.homeoOfIso c.U.toScheme.isoSpec
    have h3 := hom.isClosedMap _ hclx
    rw [Set.image_singleton] at h3
    have h4 : hom x = ⟨p, hp⟩ := by
      rw [← hxp, ← Scheme.isoSpec_hom]
      rfl
    rw [h4] at h3
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 h3
  · obtain ⟨x, hxp, hxB⟩ := exists_point_of_le D c m hm.isPrime h
    obtain ⟨i, hi⟩ := hs _ hxB c x.2
    refine ⟨i, ?_⟩
    have hx : (⟨c.U.ι x, x.2⟩ : c.U.toScheme) = x := rfl
    rw [hx, hxp] at hi
    exact hi

end AbelianPetri.BaseLocusCount

namespace AbelianPetri

open AlgebraicGeometry CategoryTheory

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The base points of `|L|` are closed points** (step 1: no fixed component, so
`Bs|L| ⊆ C₁ ∩ C₂` is finite). -/
def BasePointsClosed : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    BaseLocusCount.ClosedBasePoints (GenericAlg.sectionsFamily X L)

/-- **Local intersection multiplicities of two general members sum to at most `L² = 2n`**
(step 1), multiplicity one only where the members are smooth. -/
def BaseLengthBound (n : ℕ) : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    BaseLocusCount.LengthBound (GenericAlg.sectionsFamily X L) (2 * n)

/-- **`K(L)`, of order `χ(L)² = n²`, acts freely on `Bs|L|` by translations** (step 2). -/
def KLTranslations (n : ℕ) : Prop :=
  ∀ [FiniteDimensional ℂ (Stacks.Bertini.globalSections ℂ X.hom L)],
    BaseLocusCount.FreeSymmetry (GenericAlg.sectionsFamily X L) (n ^ 2)

/-- **`BaseLocus` from the three geometric statements** (step 3, the counting). -/
theorem baseLocus_of [IsIntegral X.left] (n : ℕ) (hcl : BasePointsClosed X L)
    (hlen : BaseLengthBound X L n) (hK : KLTranslations X L n) : BaseLocus X L n := by
  refine ⟨fun h3 {_} => ?_, fun h2 {_} => ?_⟩
  · have : IsIntegral (GenericAlg.sectionsFamily X L).X := ‹IsIntegral X.left›
    refine BaseLocusCount.generates_of_commonZeroSet_eq_empty _ ?_
    refine BaseLocusCount.commonZeroSet_eq_empty_of_lt _ hlen hK ?_
    nlinarith
  · subst h2
    exact BaseLocusCount.chartSimpleBasePoints_of _ hcl
      (BaseLocusCount.simpleAt_of_eq _ hlen hK (by norm_num))

end AbelianPetri

namespace AbelianPetri

/-- The named statements left about `(X, L, n)`, the base locus by counting. -/
def SurfaceBackground61 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelPairing X L ∧ BasePointsClosed X L ∧ BaseLengthBound X L n ∧
    KLTranslations X L n ∧ Sard.ExistsBNPieces X L n ∧ Sard.LineBundleH0 X L ∧
    Sard.Pareschi18NormalSpan X L n

/-- **The thesis's theorem from 9 named statements**, the base locus of `|L|` by counting
(`Bs|L|` has at most `L² = 2n` points with multiplicity and at least `|K(L)| = n²` if nonempty). -/
theorem mainTheorem_of_61 (hdeg : Sard.DegreeBound) (hT : Sard.TrivialH0)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground61 X L n) :
    MainTheorem :=
  mainTheorem_of_60 hdeg hT fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hcl, hlen, hK, hP, hL, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hc, baseLocus_of X L n hcl hlen hK, hP, hL, hp⟩

end AbelianPetri
