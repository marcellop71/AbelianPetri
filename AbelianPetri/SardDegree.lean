/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardLineBundle

/-!
# `Sard.DegreeBound`, proved

On a smooth projective curve over `ℂ`: `h⁰(D) ≥ 1 ⇒ h⁰(D) ≤ deg D + 1`.
* `divDeg_nonneg_of_mem`: a nonzero `φ ∈ L(D)` gives `0 ≤ deg D` (`div φ + D ≥ 0`, `deg div φ = 0`).
* `finrank_le_sub_single`: `L(D - P)` has codimension `≤ 1` in `L(D)` (residue field `ℂ` at `P`:
  `exists_one_le_ord_sub`).
* iterate `deg D + 1` times at one closed point.
-/

open AlgebraicGeometry CategoryTheory Stacks.Zeta

set_option linter.unusedSectionVars false

namespace AbelianPetri
namespace Sard
namespace Deg

variable {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
  [IsLocallyNoetherian C]

theorem divDeg_add (D E : ClosedPoint C →₀ ℤ) : divDeg (D + E) = divDeg D + divDeg E := by
  unfold divDeg; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem divDeg_single (P : ClosedPoint C) (k : ℤ) : divDeg (Finsupp.single P k) = k := by
  unfold divDeg; exact Finsupp.sum_single_index rfl

/-- A nonzero element of `L(D)` forces `deg D ≥ 0`. -/
theorem divDeg_nonneg_of_mem {D : ClosedPoint C →₀ ℤ} {φ : C.functionField}
    (hφ : letI := ffAlg f; φ ∈ rrSpace f D) (h0 : φ ≠ 0) : 0 ≤ divDeg D := by
  letI := ffAlg f
  haveI : IsIntegral C := inferInstance
  rcases hφ with h | h
  · exact absurd h h0
  have hdeg : divDeg (divOf f h0) = 0 := degree_divOf f h0
  have hnn : 0 ≤ divDeg (divOf f h0 + D) := by
    unfold divDeg
    exact Finset.sum_nonneg fun x _ => by
      simp only [Finsupp.coe_add, Pi.add_apply, divOf_apply]
      exact h x
  rw [divDeg_add, hdeg, zero_add] at hnn
  exact hnn

/-- `L(D)` has no nonzero element when `deg D < 0`. -/
theorem finrank_eq_zero_of_divDeg_neg {D : ClosedPoint C →₀ ℤ} (hD : divDeg D < 0) :
    letI := ffAlg f
    Module.finrank ℂ (rrSpace f D) = 0 := by
  letI := ffAlg f
  haveI : IsIntegral C := inferInstance
  haveI : FiniteDimensional ℂ (rrSpace f D) := rrSpaceFinite f D
  by_contra hne
  obtain ⟨⟨φ, hφ⟩, hφ0⟩ := (Module.finrank_pos_iff_exists_ne_zero).1 (Nat.pos_of_ne_zero hne)
  have : φ ≠ 0 := fun h => hφ0 (Subtype.ext h)
  have := divDeg_nonneg_of_mem f hφ this
  omega

/-- **`L(D - P)` has codimension at most one in `L(D)`.** -/
theorem finrank_le_sub_single (D : ClosedPoint C →₀ ℤ) (P : ClosedPoint C) :
    letI := ffAlg f
    Module.finrank ℂ (rrSpace f D) ≤ Module.finrank ℂ (rrSpace f (D - Finsupp.single P 1)) + 1 := by
  classical
  letI := ffAlg f
  haveI : IsIntegral C := inferInstance
  haveI : FiniteDimensional ℂ (rrSpace f D) := rrSpaceFinite f D
  haveI : FiniteDimensional ℂ (rrSpace f (D - Finsupp.single P 1)) := rrSpaceFinite f _
  by_cases hall : rrSpace f D ≤ rrSpace f (D - Finsupp.single P 1)
  · exact (Submodule.finrank_mono hall).trans (Nat.le_succ _)
  obtain ⟨g, hg, hg'⟩ := Set.not_subset.1 hall
  have hg0 : g ≠ 0 := fun h => hg' (h ▸ Submodule.zero_mem _)
  have hgD : ∀ x : ClosedPoint C, 0 ≤ C.ord g x.1 + D x := by
    rcases hg with h | h
    · exact absurd h hg0
    · exact h
  have hgP : C.ord g P.1 + D P = 0 := by
    by_contra hne
    apply hg'
    refine Or.inr fun x => ?_
    have := hgD x
    rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hx
    · subst hx; omega
    · omega
  have hsup : rrSpace f D ≤ rrSpace f (D - Finsupp.single P 1) ⊔ Submodule.span ℂ {g} := by
    intro φ hφ
    by_cases hφ0 : φ = 0
    · rw [hφ0]; exact Submodule.zero_mem _
    have hφD : ∀ x : ClosedPoint C, 0 ≤ C.ord φ x.1 + D x := by
      rcases hφ with h | h
      · exact absurd h hφ0
      · exact h
    have := dvr_closedPoint f P
    have hginv : C.ord g⁻¹ P.1 = - C.ord g P.1 := by
      have h1 := Scheme.ord_mul (x := P.1) hg0 (inv_ne_zero hg0)
      rw [mul_inv_cancel₀ hg0, Scheme.ord_one] at h1
      omega
    have hh : 0 ≤ C.ord (φ * g⁻¹) P.1 := by
      rw [Scheme.ord_mul hφ0 (inv_ne_zero hg0), hginv]
      have := hφD P
      omega
    obtain ⟨c, hc⟩ := exists_one_le_ord_sub f P.2 hh
    have hφeq : φ = (φ * g⁻¹) * g := by rw [mul_assoc, inv_mul_cancel₀ hg0, mul_one]
    have hdecomp : φ = (φ - c • g) + c • g := by abel
    rw [hdecomp]
    refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ c (Submodule.subset_span rfl))
    -- `φ - c • g = (φ g⁻¹ - c) g`
    have hψ : φ - c • g = (φ * g⁻¹ - algebraMap ℂ C.functionField c) * g := by
      rw [sub_mul, ← hφeq, Algebra.smul_def]
    rcases hc with hc | hc
    · rw [hψ, hc, sub_self, zero_mul]; exact Submodule.zero_mem _
    by_cases hz : φ * g⁻¹ - algebraMap ℂ C.functionField c = 0
    · rw [hψ, hz, zero_mul]; exact Submodule.zero_mem _
    have hψ0 : φ - c • g ≠ 0 := by rw [hψ]; exact mul_ne_zero hz hg0
    have hψD : φ - c • g ∈ rrSpace f D :=
      Submodule.sub_mem _ hφ (Submodule.smul_mem _ c hg)
    have hψD' : ∀ x : ClosedPoint C, 0 ≤ C.ord (φ - c • g) x.1 + D x := by
      rcases hψD with h | h
      · exact absurd h hψ0
      · exact h
    refine Or.inr fun x => ?_
    rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with hx
    · subst hx
      rw [hψ, Scheme.ord_mul hz hg0]
      omega
    · have := hψD' x
      omega
  calc Module.finrank ℂ (rrSpace f D)
      ≤ Module.finrank ℂ (rrSpace f (D - Finsupp.single P 1) ⊔ Submodule.span ℂ {g} :
          Submodule ℂ C.functionField) := Submodule.finrank_mono hsup
    _ ≤ Module.finrank ℂ (rrSpace f (D - Finsupp.single P 1)) +
          Module.finrank ℂ (Submodule.span ℂ {g}) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := by
        rw [finrank_span_singleton hg0]

/-- Iterating: `h⁰(D) ≤ h⁰(D - k P) + k`. -/
theorem finrank_le_sub_single_nat (D : ClosedPoint C →₀ ℤ) (P : ClosedPoint C) (k : ℕ) :
    letI := ffAlg f
    Module.finrank ℂ (rrSpace f D) ≤
      Module.finrank ℂ (rrSpace f (D - Finsupp.single P (k : ℤ))) + k := by
  letI := ffAlg f
  induction k with
  | zero =>
    have h0 : D - Finsupp.single P ((0 : ℕ) : ℤ) = D := by simp
    rw [h0]; omega
  | succ k ih =>
    have h := finrank_le_sub_single f (D - Finsupp.single P (k : ℤ)) P
    have he : D - Finsupp.single P (k : ℤ) - Finsupp.single P 1 =
        D - Finsupp.single P ((k + 1 : ℕ) : ℤ) := by
      rw [sub_sub, ← Finsupp.single_add]; push_cast; rfl
    rw [he] at h
    omega

/-- **`DegreeBound`, proved.** -/
theorem degreeBound : DegreeBound := by
  intro C f _ _ _ _ D h1
  letI := ffAlg f
  haveI : IsIntegral C := inferInstance
  have hh : AbelianPetri.h0 f D = Module.finrank ℂ (rrSpace f D) := rfl
  obtain ⟨x, hx⟩ := (Stacks.EtaleCohomology.infinite_closedPoints_of_isCurve f).nonempty
  let P : ClosedPoint C := ⟨x, hx⟩
  by_cases hneg : divDeg D < 0
  · have := finrank_eq_zero_of_divDeg_neg f hneg
    omega
  push_neg at hneg
  have hk := finrank_le_sub_single_nat f D P ((divDeg D).toNat + 1)
  have hdeg : divDeg (D - Finsupp.single P (((divDeg D).toNat + 1 : ℕ) : ℤ)) < 0 := by
    rw [divDeg_sub, divDeg_single]
    omega
  rw [finrank_eq_zero_of_divDeg_neg f hdeg] at hk
  omega

end Deg
end Sard
end AbelianPetri
