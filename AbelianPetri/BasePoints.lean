/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Curves

/-!
# Removing the base points of a complete linear series

`basePointRemoval : BasePointRemoval`, proved (Avvertenza, p. 8). For `D` with `L(D) ≠ 0` let
`B(x) = min {ord_x φ + D(x) : 0 ≠ φ ∈ L(D)}`, the multiplicity of the base locus at `x`. It is
finitely supported (bounded by `ord_x φ₀ + D(x)` for one fixed `φ₀`), `D' = D - B` has
`L(D') = L(D)`, and at every `x` a `φ` attaining the minimum has `ord_x φ + D'(x) = 0`.
-/

open AlgebraicGeometry CategoryTheory Stacks.Zeta

namespace AbelianPetri

theorem basePointRemoval : BasePointRemoval := by
  intro C f _ _ _ _ D hD
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have hpos : 0 < h0 f D := lt_of_lt_of_le Nat.zero_lt_one hD
  have : FiniteDimensional ℂ (rrSpace f D) := Module.finite_of_finrank_pos hpos
  obtain ⟨⟨φ₀, hφ₀⟩, hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := rrSpace f D)).1 hpos
  have hφ₀0 : φ₀ ≠ 0 := fun h => hne (Subtype.ext h)
  have hval : ∀ φ ∈ rrSpace f D, φ ≠ 0 → ∀ x : ClosedPoint C, 0 ≤ C.ord φ x.1 + D x := by
    intro φ hφ h0 x
    rw [mem_rrSpace] at hφ
    exact hφ.resolve_left h0 x
  let S : ClosedPoint C → Set ℕ := fun x =>
    {m | ∃ φ ∈ rrSpace f D, φ ≠ 0 ∧ C.ord φ x.1 + D x = m}
  have hmem : ∀ φ ∈ rrSpace f D, φ ≠ 0 → ∀ x, (C.ord φ x.1 + D x).toNat ∈ S x :=
    fun φ hφ h0 x => ⟨φ, hφ, h0, (Int.toNat_of_nonneg (hval φ hφ h0 x)).symm⟩
  let b : ClosedPoint C → ℕ := fun x => sInf (S x)
  have hb_le : ∀ φ ∈ rrSpace f D, φ ≠ 0 → ∀ x, (b x : ℤ) ≤ C.ord φ x.1 + D x := by
    intro φ hφ h0 x
    have h1 : b x ≤ (C.ord φ x.1 + D x).toNat := Nat.sInf_le (hmem φ hφ h0 x)
    have h2 := Int.toNat_of_nonneg (hval φ hφ h0 x)
    omega
  have hfin : (Function.support fun x => (b x : ℤ)).Finite := by
    apply ((finite_setOf_ord_ne_zero f hφ₀0).union D.support.finite_toSet).subset
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff,
      not_or, not_not] at hcon
    have := hb_le φ₀ hφ₀ hφ₀0 x
    rw [hcon.1, hcon.2] at this
    exact hx (by simp only; omega)
  let B : ClosedPoint C →₀ ℤ := Finsupp.ofSupportFinite (fun x => (b x : ℤ)) hfin
  have hB : ∀ x, B x = b x := fun x => rfl
  have hle : D - B ≤ D := Finsupp.le_def.2 fun x => by
    rw [Finsupp.coe_sub, Pi.sub_apply, hB]; omega
  have heq : rrSpace f (D - B) = rrSpace f D := by
    refine le_antisymm (rrSpace_mono f hle) fun φ hφ => ?_
    rw [mem_rrSpace]
    by_cases h0 : φ = 0
    · exact Or.inl h0
    · refine Or.inr fun x => ?_
      have := hb_le φ hφ h0 x
      rw [Finsupp.coe_sub, Pi.sub_apply, hB]
      omega
  refine ⟨D - B, hle, fun x => ?_, ?_⟩
  · obtain ⟨φ, hφ, h0, hφx⟩ :=
      Nat.sInf_mem (show (S x).Nonempty from ⟨_, hmem φ₀ hφ₀ hφ₀0 x⟩)
    refine ⟨φ, by rw [heq]; exact hφ, h0, ?_⟩
    rw [Finsupp.coe_sub, Pi.sub_apply, hB]
    have : (b x : ℤ) = C.ord φ x.1 + D x := hφx.symm
    omega
  · change Module.finrank ℂ (rrSpace f (D - B)) = Module.finrank ℂ (rrSpace f D)
    rw [heq]

end AbelianPetri
