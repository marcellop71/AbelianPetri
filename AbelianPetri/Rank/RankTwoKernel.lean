/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.ThetaCharacteristics

/-!
# No element of tensor rank two in the kernel of the Petri map

The curve side of the case `ρ = 2` of the plan for `k = 2` (`plan-k2.md`, §1.4 (iv)). For a
homomorphism `φ ∉ ℂq` the sheaf side (not in this file) produces elements
`a ∈ L(D)` and `b ∈ L(K - D)` with `Σ aᵢ bᵢ = 0`; `ρ` is the dimension of the span of the `bᵢ`.
This file shows that on a curve of genus `n + 1` with Petri in every rank in degrees `< n` and
no theta-characteristic with two sections, a relation `a₀ b₀ + a₁ b₁ = 0` with `a₀, a₁`
independent in `L(D)` and `b₀, b₁` independent in `L(K - D)` is impossible, for `deg D = n`.

## The argument

From `a₀ b₀ + a₁ b₁ = 0` put `u = b₁ / a₀ = -b₀ / a₁ ≠ 0`, so that `u a₀ = b₁` and
`u a₁ = -b₀` lie in `L(K - D)`. The relation `u aᵢ ∈ L(K - D)` (with `aᵢ ∈ L(D)` independent)
is kept when `D` is replaced by `D - p` for a common base point `p` of `a₀, a₁` (a point where
both `ord aᵢ + D ≥ 1`), since `L(K - D) ⊆ L(K - D + p)`. Removing common base points one at a
time (an induction on `deg D`) reaches a `D'` with no common base point of `a₀, a₁`; there, at
every point some `aᵢ` has `ord aᵢ = -D'`, so `u ∈ L(K - 2D')`, and
`a₀ ⊗ u a₁ - a₁ ⊗ u a₀` is a nonzero element of the kernel of the Petri map of `D'`
(`petriMap_not_injective_of_linearIndependent`). If `deg D' < n` this contradicts Petri in
rank `h⁰(D') - 1 ≥ 1` and degree `deg D' < n`; if `deg D' = n` then `D' = D`, `2D ∼ K`
(`u ≠ 0` in `L(K - 2D)` and `deg (K - 2D) = 0`) with `h⁰(D) ≥ 2`, against `NoThetaPencil`.

This removes common base points one point at a time instead of subtracting the whole common
base divisor `min(div a₀, div a₁) + D` at once (the route sketched in the plan); the two give
the same contradiction, and the point-by-point form needs no construction of a `min` of
principal divisors as a finitely supported function.

## Proved here

* `NoRankTwoKernel f D K` (definition): no `a₀ b₀ + a₁ b₁ = 0` with `a` independent in `L(D)`
  and `b` independent in `L(K - D)`.
* `mem_rrSpace_sub_single`: a nonzero `a ∈ L(D)` with `ord_p a + D(p) ≥ 1` lies in `L(D - p)`.
* `mem_rrSpace_sub_two_nsmul_of_forall`: if `u aᵢ ∈ L(K - D)` and at every point some `aᵢ` has
  `ord aᵢ + D = 0`, then `u ∈ L(K - 2D)`.
* `two_le_h0_of_linearIndependent`: two independent functions in `L(D)` give `h⁰(D) ≥ 2`.
* `false_of_mul_mem_rrSpace`: the induction above.
* `noRankTwoKernel_of_petri`: on a curve of genus `n + 1`, for a canonical `K` and
  `deg D = n`, Petri in every rank `r ≥ 1` and degree `< n` and `NoThetaPencil` give
  `NoRankTwoKernel f D K`.

## Not proved here

* Nothing about sheaves: the elements `aᵢ, bᵢ` coming from a homomorphism `φ` (the sheaf side
  of `ρ`), and the application on the generic curve of `|L|` (through `mainTheorem` and
  `claimT`), are not in this file.
* Tensor rank `≥ 3` is not excluded, and is not expected to be.
-/

open AlgebraicGeometry CategoryTheory TensorProduct Stacks.Zeta

universe u

namespace AbelianPetri.Rank

section Curve

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (f : C ⟶ Spec (.of Ω))
  [IsProper f] [Smooth f] [IsCurve Ω f] [IsLocallyNoetherian C]

/-- No element of tensor rank two in the kernel of the Petri map: there are no `a₀, a₁`
independent in `L(D)` and `b₀, b₁` independent in `L(K - D)` with `a₀ b₀ + a₁ b₁ = 0`. -/
def NoRankTwoKernel (D K : ClosedPoint C →₀ ℤ) : Prop :=
  letI := ffAlg f
  ∀ (a : Fin 2 → rrSpace f D) (b : Fin 2 → rrSpace f (K - D)),
    LinearIndependent Ω a → LinearIndependent Ω b →
    ((a 0 : C.functionField) * b 0 + (a 1 : C.functionField) * b 1) ≠ 0

omit [IsAlgClosed Ω] [IsProper f] in
/-- A nonzero `a ∈ L(D)` vanishing at `p` to order at least `1 - D(p)` lies in `L(D - p)`. -/
theorem mem_rrSpace_sub_single {D : ClosedPoint C →₀ ℤ} {a : C.functionField}
    (ha : letI := ffAlg f; a ∈ rrSpace f D) (ha0 : a ≠ 0) {p : ClosedPoint C}
    (hp : 1 ≤ C.ord a p.1 + D p) :
    letI := ffAlg f
    a ∈ rrSpace f (D - Finsupp.single p 1) := by
  classical
  let := ffAlg f
  refine (mem_rrSpace f).2 (Or.inr fun x => ?_)
  have h1 := ((mem_rrSpace f).1 ha).resolve_left ha0 x
  rw [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs with hx
  · subst hx; omega
  · omega

omit [IsAlgClosed Ω] [IsProper f] in
/-- **No common base point.** If `u aᵢ ∈ L(K - D)` for two nonzero functions `a₀, a₁` and at
every point some `aᵢ` has `ord aᵢ + D = 0`, then `u ∈ L(K - 2D)`. -/
theorem mem_rrSpace_sub_two_nsmul_of_forall {D K : ClosedPoint C →₀ ℤ} {u : C.functionField}
    (a : Fin 2 → C.functionField) (hu : u ≠ 0) (ha0 : ∀ i, a i ≠ 0)
    (hua : ∀ i, letI := ffAlg f; u * a i ∈ rrSpace f (K - D))
    (hbase : ∀ x : ClosedPoint C, ∃ i, C.ord (a i) x.1 + D x = 0) :
    letI := ffAlg f
    u ∈ rrSpace f (K - 2 • D) := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  refine (mem_rrSpace f).2 (Or.inr fun x => ?_)
  obtain ⟨i, hi⟩ := hbase x
  have h1 := ((mem_rrSpace f).1 (hua i)).resolve_left (mul_ne_zero hu (ha0 i)) x
  have := dvr_closedPoint f x
  rw [Scheme.ord_mul hu (ha0 i)] at h1
  have h3 : (K - D) x = K x - D x := rfl
  have h4 : (K - 2 • D) x = K x - 2 * D x := by simp
  omega

end Curve

section Complex

variable {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
  [IsLocallyNoetherian C]

/-- Two linearly independent functions in `L(D)` give `h⁰(D) ≥ 2`. -/
theorem two_le_h0_of_linearIndependent {D : ClosedPoint C →₀ ℤ} (a : Fin 2 → C.functionField)
    (ha : letI := ffAlg f; LinearIndependent ℂ a)
    (hmem : ∀ i, letI := ffAlg f; a i ∈ rrSpace f D) : 2 ≤ h0 f D := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have : FiniteDimensional ℂ (rrSpace f D) := rrSpaceFinite f D
  let s : Fin 2 → rrSpace f D := fun i => ⟨a i, hmem i⟩
  have hs : LinearIndependent ℂ s :=
    LinearIndependent.of_comp (rrSpace f D).subtype ha
  have := hs.fintype_card_le_finrank
  simpa [h0] using this

/-- **Removing common base points.** On a curve of genus `n + 1` with Petri in every rank
`r ≥ 1` and degree `< n` and `NoThetaPencil`: there are no `D` of degree `≤ n`, `a₀, a₁`
independent in `L(D)` and `u ≠ 0` with `u aᵢ ∈ L(K - D)`. Induction on `deg D` (the index
`m`): a common base point `p` of `a₀, a₁` passes to `D - p`; without one, `u ∈ L(K - 2D)`. -/
theorem false_of_mul_mem_rrSpace {n : ℕ} {K : ClosedPoint C →₀ ℤ}
    (hK : IsCanonicalDivisor f K) (hg : genus f = n + 1)
    (hP : ∀ r d : ℕ, 1 ≤ r → d < n → PetriCondition f r d) (hT : NoThetaPencil f) :
    ∀ (m : ℕ) (D : ClosedPoint C →₀ ℤ), (divDeg D).toNat = m → divDeg D ≤ n →
    ∀ (a : Fin 2 → C.functionField) (u : C.functionField),
      (letI := ffAlg f; LinearIndependent ℂ a) → u ≠ 0 →
      (∀ i, letI := ffAlg f; a i ∈ rrSpace f D) →
      (∀ i, letI := ffAlg f; u * a i ∈ rrSpace f (K - D)) → False := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro D hm hDn a u ha hu hmem hua
  have ha0 : ∀ i, a i ≠ 0 := ha.ne_zero
  have h2 := two_le_h0_of_linearIndependent f a ha hmem
  have hd0 : 0 ≤ divDeg D := Sanity.deg_nonneg_of_h0_pos f (by omega)
  by_cases hbase : ∀ x : ClosedPoint C, ∃ i, C.ord (a i) x.1 + D x = 0
  · have huK := mem_rrSpace_sub_two_nsmul_of_forall f a hu ha0 hua hbase
    let s : Fin 2 → rrSpace f D := fun i => ⟨a i, hmem i⟩
    have hs : LinearIndependent ℂ s :=
      LinearIndependent.of_comp (rrSpace f D).subtype ha
    have hni := petriMap_not_injective_of_linearIndependent f s hs huK hu
    by_cases hlt : divDeg D < n
    · exact hni (hP (h0 f D - 1) (divDeg D).toNat (by omega) (by omega) D K hK (by omega)
        (by omega))
    · have hKd := hK.1
      rw [hg] at hKd
      push_cast at hKd
      have : FiniteDimensional ℂ (rrSpace f (K - 2 • D)) := rrSpaceFinite f _
      have hne : h0 f (K - 2 • D) ≠ 0 := by
        change Module.finrank ℂ (rrSpace f (K - 2 • D)) ≠ 0
        exact (Module.finrank_pos_iff_exists_ne_zero.2
          ⟨⟨u, huK⟩, fun h => hu (congrArg Subtype.val h)⟩).ne'
      have := hT D K hK (by omega) hne
      omega
  · push Not at hbase
    obtain ⟨p, hp⟩ := hbase
    have hp' : ∀ i, 1 ≤ C.ord (a i) p.1 + D p := fun i => by
      have h1 := ((mem_rrSpace f).1 (hmem i)).resolve_left (ha0 i) p
      have h2 := hp i
      omega
    have hmem' : ∀ i, a i ∈ rrSpace f (D - Finsupp.single p 1) := fun i =>
      mem_rrSpace_sub_single f (hmem i) (ha0 i) (hp' i)
    have hle : K - D ≤ K - (D - Finsupp.single p 1) :=
      sub_le_sub_left (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) K
    have hua' : ∀ i, u * a i ∈ rrSpace f (K - (D - Finsupp.single p 1)) := fun i =>
      rrSpace_mono f hle (hua i)
    have h2' := two_le_h0_of_linearIndependent f a ha hmem'
    have hd0' := Sanity.deg_nonneg_of_h0_pos f (D := D - Finsupp.single p 1) (by omega)
    have hdeg : divDeg (D - Finsupp.single p 1) = divDeg D - 1 := by
      rw [Sanity.divDeg_sub, Sanity.divDeg_point]
    exact ih _ (by omega) _ rfl (by omega) a u ha hu hmem' hua'

/-- **No element of tensor rank two in the Petri kernel, from Petri in lower degrees and
`NoThetaPencil`.** On a curve of genus `n + 1`, for a canonical divisor `K` and `deg D = n`. -/
theorem noRankTwoKernel_of_petri {n : ℕ} {D K : ClosedPoint C →₀ ℤ}
    (hK : IsCanonicalDivisor f K) (hg : genus f = n + 1) (hdeg : divDeg D = n)
    (hP : ∀ r d : ℕ, 1 ≤ r → d < n → PetriCondition f r d) (hT : NoThetaPencil f) :
    NoRankTwoKernel f D K := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  intro a b ha hb hsum
  have ha0 : (a 0 : C.functionField) ≠ 0 := fun h => ha.ne_zero 0 (Subtype.ext h)
  have hb1 : (b 1 : C.functionField) ≠ 0 := fun h => hb.ne_zero 1 (Subtype.ext h)
  have hu : (b 1 : C.functionField) / a 0 ≠ 0 := div_ne_zero hb1 ha0
  have e0 : (b 1 : C.functionField) / a 0 * a 0 = b 1 := div_mul_cancel₀ _ ha0
  have e1 : (b 1 : C.functionField) / a 0 * a 1 = -(b 0 : C.functionField) := by
    field_simp
    linear_combination hsum
  have ha' : LinearIndependent ℂ (fun i => (a i : C.functionField)) :=
    ha.map' (rrSpace f D).subtype (Submodule.ker_subtype _)
  refine false_of_mul_mem_rrSpace f hK hg hP hT _ D rfl (by omega) (fun i => (a i : _)) _ ha'
    hu (fun i => (a i).2) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · change (b 1 : C.functionField) / a 0 * a 0 ∈ _
    rw [e0]; exact (b 1).2
  · change (b 1 : C.functionField) / a 0 * a 1 ∈ _
    rw [e1]; exact neg_mem (b 0).2

end Complex

end AbelianPetri.Rank
