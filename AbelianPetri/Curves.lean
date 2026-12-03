/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Statement

/-!
# Reductions of the Petri condition on a curve

Pure curve algebra, proved: the reductions that bring an arbitrary line bundle `A` of degree
`d ≠ g - 1` to a base-point-free one of degree `< g - 1`, where chapter 3 applies.

* `petri_of_removal`: removing base points (`D' ≤ D`, `h⁰(D') = h⁰(D)`) keeps injectivity
  (`L(D') = L(D)` and `L(K - D) ⊆ L(K - D')`);
* `petri_of_symm`: `μ₀(K - D)` injective implies `μ₀(D)` injective (the tensor factors
  swapped, `K - (K - D) = D`);
* `petriMap_injective_of_h0_le_one`: if `h⁰(D) ≤ 1` the Petri map is injective
  (multiplication by one nonzero rational function);
* `petri_of_base_case`: every `d ≠ g - 1` reduces to the base case. For `d < g - 1` remove
  the base points of `A`; for `d > g - 1` pass to `K_C - A`, of degree `< g - 1`, and remove
  its base points. This is the step the thesis leaves implicit: the base-point reduction alone
  can land in degree `g - 1`, applied after the symmetry it cannot.

Two statements about curves enter as hypotheses: `BasePointRemoval` (Avvertenza, p. 8) and
`RRSpaceFinite` (`L(D)` is finite dimensional; only used when `h⁰ = 0`).
-/

open AlgebraicGeometry CategoryTheory TensorProduct Stacks.Zeta

set_option linter.unusedSectionVars false

universe u

namespace AbelianPetri

/-! ### Degrees -/

theorem divDeg_sub {C : Scheme.{u}} (D E : ClosedPoint C →₀ ℤ) :
    divDeg (D - E) = divDeg D - divDeg E := by
  unfold divDeg; exact Finsupp.sum_sub_index (fun _ _ _ => rfl)

theorem divDeg_mono {C : Scheme.{u}} {D' D : ClosedPoint C →₀ ℤ} (hle : D' ≤ D) :
    divDeg D' ≤ divDeg D := by
  have : 0 ≤ divDeg (D - D') := by
    unfold divDeg
    exact Finset.sum_nonneg fun x _ => by
      have := Finsupp.le_def.1 hle x; simp only [Finsupp.coe_sub, Pi.sub_apply]; omega
  rw [divDeg_sub] at this; omega

section Curve

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (f : C ⟶ Spec (.of Ω))
  [IsProper f] [Smooth f] [IsCurve Ω f] [IsLocallyNoetherian C]

/-- `|D|` has no base points: at every closed point some section of `𝒪_C(D)` does not
vanish. -/
def IsBasePointFree (D : ClosedPoint C →₀ ℤ) : Prop :=
  let := ffAlg f
  have : IsIntegral C := inferInstance
  ∀ x : ClosedPoint C, ∃ φ ∈ rrSpace f D, φ ≠ 0 ∧ C.ord φ x.1 + D x = 0

/-! ### Riemann–Roch spaces -/

theorem rrSpace_mono {D D' : ClosedPoint C →₀ ℤ} (h : D ≤ D') :
    letI := ffAlg f
    rrSpace f D ≤ rrSpace f D' := by
  let := ffAlg f
  intro φ hφ
  rw [mem_rrSpace] at hφ ⊢
  rcases hφ with h0 | h1
  · exact Or.inl h0
  · exact Or.inr fun x => by have := Finsupp.le_def.1 h x; have := h1 x; omega

theorem rrSpace_eq_of_le {D' D : ClosedPoint C →₀ ℤ} (hle : D' ≤ D) (hh : h0 f D' = h0 f D)
    (hpos : 1 ≤ h0 f D) :
    letI := ffAlg f
    rrSpace f D' = rrSpace f D := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have : FiniteDimensional Ω (rrSpace f D) :=
    Module.finite_of_finrank_pos (lt_of_lt_of_le Nat.zero_lt_one hpos)
  exact Submodule.eq_of_le_of_finrank_eq (rrSpace_mono f hle) hh

/-! ### The Petri map -/

theorem petriMap_tmul (D K : ClosedPoint C →₀ ℤ) (x y) :
    letI := ffAlg f
    haveI : IsIntegral C := inferInstance
    petriMap f D K (x ⊗ₜ y) = (x : C.functionField) * (y : C.functionField) := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  simp [petriMap]

/-- **Base points.** If `D' ≤ D` and `h⁰(D') = h⁰(D)`, Petri for `D'` gives Petri for `D`. -/
theorem petri_of_removal {D' D K : ClosedPoint C →₀ ℤ} (hle : D' ≤ D)
    (hh : h0 f D' = h0 f D) (hpos : 1 ≤ h0 f D)
    (h : Function.Injective (petriMap f D' K)) : Function.Injective (petriMap f D K) := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have h1 : rrSpace f D ≤ rrSpace f D' := (rrSpace_eq_of_le f hle hh hpos).ge
  have h2 : rrSpace f (K - D) ≤ rrSpace f (K - D') :=
    rrSpace_mono f (fun x => by have := Finsupp.le_def.1 hle x; simp; omega)
  have hfac : petriMap f D K =
      petriMap f D' K ∘ₗ TensorProduct.map (Submodule.inclusion h1) (Submodule.inclusion h2) := by
    apply TensorProduct.ext'; intro x y; simp [petriMap_tmul]
  rw [hfac]
  exact h.comp (TensorProduct.map_injective_of_flat_flat _ _
    (Submodule.inclusion_injective h1) (Submodule.inclusion_injective h2))

/-- **Serre symmetry.** Petri for `K - D` gives Petri for `D`. -/
theorem petri_of_symm {D K : ClosedPoint C →₀ ℤ}
    (h : Function.Injective (petriMap f (K - D) K)) : Function.Injective (petriMap f D K) := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have h1 : rrSpace f D ≤ rrSpace f (K - (K - D)) := by rw [sub_sub_cancel]
  have hfac : petriMap f D K = petriMap f (K - D) K ∘ₗ
      TensorProduct.map LinearMap.id (Submodule.inclusion h1) ∘ₗ
      (TensorProduct.comm Ω _ _).toLinearMap := by
    apply TensorProduct.ext'; intro x y; simp [petriMap_tmul, mul_comm]
  rw [hfac]
  exact h.comp ((TensorProduct.map_injective_of_flat_flat LinearMap.id (Submodule.inclusion h1)
    (fun _ _ h => h)
    (Submodule.inclusion_injective h1)).comp (TensorProduct.comm Ω _ _).injective)

-- `TensorProduct.inductionOn` is not an eliminator for `induction ... using`.
set_option linter.deprecated false in
/-- **`h⁰ ≤ 1`.** Then the Petri map is injective. -/
theorem petriMap_injective_of_h0_le_one {D K : ClosedPoint C →₀ ℤ}
    (hfin : letI := ffAlg f; haveI : IsIntegral C := inferInstance
      FiniteDimensional Ω (rrSpace f D)) (h : h0 f D ≤ 1) :
    Function.Injective (petriMap f D K) := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have := hfin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0' | h1'
  · have : Subsingleton (rrSpace f D) := Module.finrank_zero_iff.1 h0'
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul w y => rw [Subsingleton.elim w 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  · obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1'
    obtain ⟨m, rfl⟩ : ∃ m, x = v ⊗ₜ m := by
      clear hx
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul w y =>
        obtain ⟨c, rfl⟩ := hv w
        exact ⟨c • y, by rw [TensorProduct.smul_tmul]⟩
      | add a b ha hb =>
        obtain ⟨m₁, rfl⟩ := ha; obtain ⟨m₂, rfl⟩ := hb
        exact ⟨m₁ + m₂, by rw [TensorProduct.tmul_add]⟩
    rw [petriMap_tmul, mul_eq_zero] at hx
    rcases hx with hx | hx
    · exact absurd (Subtype.ext hx) hv0
    · rw [show m = 0 from Subtype.ext hx, TensorProduct.tmul_zero]

end Curve

/-! ### Statements about curves taken as hypotheses -/

/-- **Avvertenza, p. 8.** A complete linear series with `h⁰ ≥ 1` loses its base locus
without losing sections: `D = D' + B` with `|D'|` base-point free. -/
def BasePointRemoval : Prop :=
  ∀ {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
    [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ), 1 ≤ h0 f D →
    ∃ D' : ClosedPoint C →₀ ℤ, D' ≤ D ∧ IsBasePointFree f D' ∧ h0 f D' = h0 f D

/-- `L(D)` is finite dimensional (Riemann's inequality `h⁰(D) ≤ deg D + 1`). -/
def RRSpaceFinite : Prop :=
  ∀ {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
    [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ),
    letI := ffAlg f
    haveI : IsIntegral C := inferInstance
    FiniteDimensional ℂ (rrSpace f D)

/-! ### The reduction to the base case -/

/-- **Every `d ≠ g - 1` reduces to a base-point-free `A` of degree `< g - 1` with
`h⁰(A) ≥ 2`.** -/
theorem petri_of_base_case {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f]
    [IsCurve ℂ f] [IsLocallyNoetherian C] (n : ℕ) (hBPR : BasePointRemoval)
    (hfin : RRSpaceFinite) (hg : genus f = n + 1)
    (hbase : ∀ D K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor f K → IsBasePointFree f D →
      2 ≤ h0 f D → divDeg D < n → Function.Injective (petriMap f D K)) :
    ∀ r d : ℕ, 1 ≤ r → d ≠ n → PetriCondition f r d := by
  intro r d hr hd D K hK hdeg hh0
  have hKdeg : divDeg K = 2 * (n : ℤ) := by rw [hK.1, hg]; push_cast; ring
  rcases Nat.lt_or_gt_of_ne hd with hlt | hgt
  · obtain ⟨D₁, hle, hbpf, hh⟩ := hBPR f D (by omega)
    exact petri_of_removal f hle hh (by omega)
      (hbase D₁ K hK hbpf (by omega) (lt_of_le_of_lt (divDeg_mono hle) (by omega)))
  · apply petri_of_symm f
    have hE : divDeg (K - D) < n := by rw [divDeg_sub]; omega
    by_cases h1 : h0 f (K - D) ≤ 1
    · exact petriMap_injective_of_h0_le_one f (hfin f (K - D)) h1
    · obtain ⟨E₁, hle, hbpf, hh⟩ := hBPR f (K - D) (by omega)
      exact petri_of_removal f hle hh (by omega)
        (hbase E₁ K hK hbpf (by omega) (lt_of_le_of_lt (divDeg_mono hle) hE))

end AbelianPetri
