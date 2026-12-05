/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# A rational function with no pole of the differential `f dl` vanishes

`k` an algebraically closed field, `M` a field over `k`, `l : M` transcendental over `k`.

## What is proved

* `TamePoleAt k t δ f` — the local condition: there is a local domain `R` over `k` inside `M`, a
  nonzero non-unit `π : R`, and `r = u π ^ (e + 1)` (`u` a unit) with image `t` in `M`, such that
  `δ * g = π ^ e * v * f` for some `g : R` and some unit `v`. When `R` is a discrete valuation
  ring of `M` with uniformizer `π` and ramification index `e + 1` over the place `t = 0` of
  `k(t)`, and `δ = dt/dl`, it says: the order of `f dl` at `t = 0` is `> -1`.
* `eq_zero_of_tamePoleAt` (Lemma B) — if `f ∈ k⟮l⟯` satisfies `TamePoleAt k (l - c) 1 f` for
  every `c : k` and `TamePoleAt k l⁻¹ (-(l⁻¹) ^ 2) f`, then `f = 0`. (There is no nonzero
  differential `f dl` on the projective line without poles.)
* auxiliary: `le_of_mul_pow_mul_eq`, `isUnit_aeval_of_coeff_zero_ne_zero`,
  `dvd_of_forall_rootMultiplicity_le`.

No differential is used in this file.
-/

open Polynomial IntermediateField

namespace AbelianPetri.Rigidity

universe u

/-- Comparison of orders: in a domain, if `g * π ^ a * w = π ^ b * w'` with `w'` a unit and `π` a
nonzero non-unit, then `a ≤ b`. -/
theorem le_of_mul_pow_mul_eq {R : Type*} [CommRing R] [IsDomain R] {π g w w' : R} {a b : ℕ}
    (hπ : ¬ IsUnit π) (hπ0 : π ≠ 0) (hw' : IsUnit w') (h : g * π ^ a * w = π ^ b * w') :
    a ≤ b := by
  by_contra hab
  obtain ⟨j, rfl⟩ : ∃ j, a = b + (j + 1) := ⟨a - b - 1, by omega⟩
  have h' : π ^ b * (π * (g * π ^ j * w)) = π ^ b * w' := by rw [← h]; ring
  have h'' := mul_left_cancel₀ (pow_ne_zero b hπ0) h'
  exact hπ (isUnit_of_mul_isUnit_left (h'' ▸ hw'))

/-- In a local `k`-algebra, the value of a polynomial with nonzero constant coefficient at a
non-unit is a unit. -/
theorem isUnit_aeval_of_coeff_zero_ne_zero {k R : Type*} [Field k] [CommRing R] [IsLocalRing R]
    [Algebra k R] {r : R} (hr : ¬ IsUnit r) {p : k[X]} (hp : p.coeff 0 ≠ 0) :
    IsUnit (Polynomial.aeval r p) := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := p)
  have h1 : Polynomial.aeval r p = algebraMap k R (p.coeff 0) + r * Polynomial.aeval r q := by
    have := congrArg (Polynomial.aeval r) hq
    rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [← this]; ring
  by_contra h
  have h2 : ¬ IsUnit (-(r * Polynomial.aeval r q)) := by
    rw [IsUnit.neg_iff]
    exact fun h ↦ hr (isUnit_of_mul_isUnit_left h)
  have h3 := IsLocalRing.nonunits_add h h2
  rw [h1, add_neg_cancel_right] at h3
  exact h3 ((IsUnit.mk0 _ hp).map _)

/-- Over an algebraically closed field, a polynomial whose roots have at most the multiplicity
they have in `P` divides `P`. -/
theorem dvd_of_forall_rootMultiplicity_le {k : Type*} [Field k] [IsAlgClosed k] {P Q : k[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ c : k, Q.rootMultiplicity c ≤ P.rootMultiplicity c) :
    Q ∣ P := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hQ hP, Multiset.le_iff_count]
  intro c
  rw [Polynomial.count_roots, Polynomial.count_roots]
  exact h c

section

variable (k : Type*) {M : Type u} [Field k] [Field M] [Algebra k M]

/-- The local condition of Lemma B at the place `t = 0`: for some local domain `R` over `k`
contained in `M`, with a nonzero non-unit `π` and `t = u π ^ (e + 1)` in `R`, the element `δ` times
an element of `R` is `π ^ e` times a unit times `f`. -/
def TamePoleAt (t δ f : M) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra k R)
    (_ : Algebra R M) (_ : IsScalarTower k R M), Function.Injective (algebraMap R M) ∧
    ∃ (π r g : R) (e : ℕ) (u v : Rˣ), ¬ IsUnit π ∧ π ≠ 0 ∧ algebraMap R M r = t ∧
      r = u * π ^ (e + 1) ∧ δ * algebraMap R M g = algebraMap R M (π ^ e * v) * f

variable {k}

/-- The finite places: if `f = P(l)/Q(l)` has a tame pole at `l = c`, the multiplicity of `c` in
`Q` is at most that in `P`. -/
theorem rootMultiplicity_le_of_tamePoleAt {l : M} {P Q : k[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hQl : Polynomial.aeval l Q ≠ 0) (c : k)
    (h : TamePoleAt k (l - algebraMap k M c) 1 (Polynomial.aeval l P / Polynomial.aeval l Q)) :
    Q.rootMultiplicity c ≤ P.rootMultiplicity c := by
  obtain ⟨R, _, _, _, _, _, _, hinj, π, r, g, e, u, v, hπ, hπ0, hr, hru, hg⟩ := h
  have hrn : ¬ IsUnit r := by
    rw [hru]
    exact fun h ↦ hπ (isUnit_of_dvd_unit ⟨u * π ^ e, by ring⟩ h)
  -- the value at `l` of a polynomial, written at the place
  have key : ∀ S : k[X], S ≠ 0 → ∃ w : R, IsUnit w ∧
      Polynomial.aeval l S = algebraMap R M (r ^ S.rootMultiplicity c * w) := by
    intro S hS
    obtain ⟨S₁, hS₁, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd S hS c
    refine ⟨Polynomial.aeval r (S₁.comp (Polynomial.X + Polynomial.C c)), ?_, ?_⟩
    · refine isUnit_aeval_of_coeff_zero_ne_zero hrn ?_
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simpa [Polynomial.dvd_iff_isRoot] using hdvd
    · have hl : l = algebraMap R M r + algebraMap k M c := by rw [hr]; ring
      conv_lhs => rw [hS₁]
      rw [map_mul, map_pow, map_mul, map_pow, ← Polynomial.aeval_algebraMap_apply,
        Polynomial.aeval_comp, hr]
      simp [hl]
  obtain ⟨p₁, hp₁, hPl⟩ := key P hP
  obtain ⟨q₁, hq₁, hQl'⟩ := key Q hQ
  have h1 : algebraMap R M (g * (r ^ Q.rootMultiplicity c * q₁)) =
      algebraMap R M (π ^ e * v * (r ^ P.rootMultiplicity c * p₁)) := by
    rw [map_mul, ← hQl', map_mul (algebraMap R M) (π ^ e * v), ← hPl]
    rw [one_mul] at hg
    rw [hg]
    field_simp
  have h2 := hinj h1
  have h3 : g * π ^ ((e + 1) * Q.rootMultiplicity c) * ((u : R) ^ Q.rootMultiplicity c * q₁) =
      π ^ (e + (e + 1) * P.rootMultiplicity c) * (v * (u : R) ^ P.rootMultiplicity c * p₁) := by
    rw [hru] at h2
    linear_combination h2
  have h4 := le_of_mul_pow_mul_eq hπ hπ0
    ((v.isUnit.mul (u.isUnit.pow _)).mul hp₁) h3
  by_contra hlt
  have h5 := Nat.mul_le_mul_left (e + 1) (Nat.lt_of_not_le hlt)
  nlinarith

/-- **Lemma B.** A rational function `f ∈ k⟮l⟯` such that `f dl` has a tame pole at every place
of `k(l)` (the points `l = c` and `l = ∞`) is zero. -/
theorem eq_zero_of_tamePoleAt [IsAlgClosed k] {l : M} (hl : Transcendental k l) {f : M}
    (hf : f ∈ k⟮l⟯) (hfin : ∀ c : k, TamePoleAt k (l - algebraMap k M c) 1 f)
    (hinf : TamePoleAt k l⁻¹ (-(l⁻¹) ^ 2) f) : f = 0 := by
  by_contra hf0
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k f).mp hf
  have hQl : Polynomial.aeval l Q ≠ 0 := fun h ↦ hf0 (by rw [h, div_zero])
  have hPl : Polynomial.aeval l P ≠ 0 := fun h ↦ hf0 (by rw [h, zero_div])
  have hQ : Q ≠ 0 := fun h ↦ hQl (by rw [h, map_zero])
  have hP : P ≠ 0 := fun h ↦ hPl (by rw [h, map_zero])
  obtain ⟨S, rfl⟩ := dvd_of_forall_rootMultiplicity_le hP hQ fun c ↦
    rootMultiplicity_le_of_tamePoleAt hP hQ hQl c (hfin c)
  have hS : S ≠ 0 := right_ne_zero_of_mul hP
  have hfS : Polynomial.aeval l (Q * S) / Polynomial.aeval l Q = Polynomial.aeval l S := by
    rw [map_mul]; field_simp
  rw [hfS] at hinf
  obtain ⟨R, _, _, _, _, _, _, hRinj, π, r, g, e, u, v, hπ, hπ0, hr, hru, hg⟩ := hinf
  have hrn : ¬ IsUnit r := by
    rw [hru]
    exact fun h ↦ hπ (isUnit_of_dvd_unit ⟨u * π ^ e, by ring⟩ h)
  have hl0 : l ≠ 0 := fun h ↦ hl (h ▸ isAlgebraic_zero)
  have hw : IsUnit (Polynomial.aeval r S.reverse) := by
    refine isUnit_aeval_of_coeff_zero_ne_zero hrn ?_
    rw [Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hS
  have hrev : Polynomial.aeval l S = algebraMap R M (Polynomial.aeval r S.reverse) *
      l ^ S.natDegree := by
    let := invertibleOfNonzero hl0
    rw [← Polynomial.aeval_algebraMap_apply, hr, ← invOf_eq_inv l]
    exact (Polynomial.eval₂_reverse_mul_pow (algebraMap k M) l S).symm
  have hl' : l⁻¹ ^ S.natDegree * l ^ S.natDegree = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hl0, one_pow]
  have h1 : algebraMap R M (g * r ^ (S.natDegree + 2) * (-1)) =
      algebraMap R M (π ^ e * (v * Polynomial.aeval r S.reverse)) := by
    simp only [map_mul, map_pow, map_neg, map_one, hr] at hg ⊢
    rw [hrev] at hg
    linear_combination (l⁻¹ ^ S.natDegree) * hg + (algebraMap R M π ^ e * algebraMap R M v *
      algebraMap R M (Polynomial.aeval r S.reverse)) * hl'
  have h2 := hRinj h1
  have h3 : g * π ^ ((e + 1) * (S.natDegree + 2)) * (-(u : R) ^ (S.natDegree + 2)) =
      π ^ e * (v * Polynomial.aeval r S.reverse) := by
    rw [← h2, hru]
    ring
  have h4 := le_of_mul_pow_mul_eq hπ hπ0 (v.isUnit.mul hw) h3
  nlinarith

end

end AbelianPetri.Rigidity
