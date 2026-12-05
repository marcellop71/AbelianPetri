/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The leaf lemma: a generic vector has `m` distinct roots

`K` algebraically closed of characteristic `0`, `N = [[a, b], [c, -a]]` a `2 × 2` matrix over
`K[X]` with entries of degree `≤ m`, `N² = f` with `f` not a square (this forces
`trace N = 0`, `trace_eq_zero_of_sq`, and `1 ≤ m`, `one_le_of_not_isSquare`), the coefficients
of `X^m` not all zero, and `N(l) ≠ 0` for every `l ∈ K`.  For `v : Fin 2 → K` put
`p_v = det [v | N v] = c v₀² - 2 a v₀ v₁ - b v₁²` (`pv`, `pv_eq`).

## What is proved

`exists_vector_roots`: for a finite `S ⊂ K` there is a finite `B ⊂ K` such that for every `v`
with `v₀ ≠ 0` and `v₁ / v₀ ∉ B` (all but finitely many directions: `p_{t v} = t² p_v`) the
polynomial `p_v` has `natDegree = m`, is separable (so has `m` distinct roots), and has no
root in `S`.  `exists_vector_roots_exists` is the existence form (`v ≠ 0`).

The proof: for `v = (1, s)`, `P(s, X) = c - 2 a s - b s²`.
* the `X^m` coefficient is a nonzero quadratic in `s` (the coefficients of `X^m` are not all
  zero), so it vanishes for finitely many `s`; likewise `P(s, l) = 0` for a given `l` (`hpt`);
* a double root at `l` forces `Rp(l) = 0` where `Rp = f'² - 4 f (a'² + b' c')` is the
  resultant in `s` of `P` and `∂_X P` (`Rp_eval_eq_zero`), and then `s` is one of the (at most
  two) zeros of `P(·, l)`, for each of the finitely many roots `l` of `Rp`;
* `Rp ≠ 0` (`Rp_ne_zero`): `b² Rp = Δ₁² - 4 f Δ₂²` with `Δ₂ = b a' - b' a`,
  `Δ₁ = b f' - 2 b' f`; if `Δ₂ ≠ 0`, `f = (Δ₁ / 2Δ₂)²`; if `Δ₂ = 0` then `a` and `c` are
  constant multiples of `b` (`exists_const_mul_of_ode`) and `f` is again a square.

## What is NOT proved

`f ≠ 0` is not a hypothesis: it follows from `¬ IsSquare f`.  Nothing is said about which
directions are bad beyond finiteness (no bound on `B`), nor about the direction `(0, 1)`.
-/

open Polynomial

namespace AbelianPetri.Spectral

variable {K : Type*} [Field K]

/-- The binary quadratic polynomial `c - 2 s a - s² b`: `p_v` for `v = (1, s)`. -/
noncomputable def ps (a b c : K[X]) (s : K) : K[X] :=
  c - C (2 * s) * a - C (s ^ 2) * b

/-- The resultant (in `s`) of `ps` and its `X`-derivative, in closed form. -/
noncomputable def Rp (a b c : K[X]) : K[X] :=
  derivative (a ^ 2 + b * c) ^ 2 -
    4 * (a ^ 2 + b * c) * (derivative a ^ 2 + derivative b * derivative c)

theorem quad_finite [CharZero K] (α β γ : K) (h : ¬(α = 0 ∧ β = 0 ∧ γ = 0)) :
    {s : K | γ - 2 * s * α - s ^ 2 * β = 0}.Finite := by
  have hne : (C γ - C (2 * α) * X - C β * X ^ 2 : K[X]) ≠ 0 := by
    intro h0
    apply h
    have c0 := congrArg (fun p => p.coeff 0) h0
    have c1 := congrArg (fun p => p.coeff 1) h0
    have c2 := congrArg (fun p => p.coeff 2) h0
    simp only [map_mul, coeff_sub, coeff_C, ↓reduceIte, mul_coeff_zero, coeff_X, one_ne_zero,
      mul_zero, sub_zero, coeff_X_pow, OfNat.zero_ne_ofNat, coeff_zero,
      coeff_mul_X, zero_sub, coeff_C_mul, OfNat.one_ne_ofNat, neg_eq_zero, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, coeff_mul_C, zero_mul, sub_self, mul_one] at c0 c1 c2
    exact ⟨by simpa using c1, c2, c0⟩
  refine (Polynomial.finite_setOfPred_isRoot hne).subset ?_
  intro s hs
  have hs : γ - 2 * s * α - s ^ 2 * β = 0 := hs
  change (C γ - C (2 * α) * X - C β * X ^ 2 : K[X]).IsRoot s
  simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination hs

theorem Rp_eval_eq_zero (a b c : K[X]) (s l : K) (h1 : (ps a b c s).eval l = 0)
    (h2 : (derivative (ps a b c s)).eval l = 0) : (Rp a b c).eval l = 0 := by
  simp only [ps, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, eval_sub,
    eval_mul, eval_C] at h1 h2
  have hc : c.eval l = 2 * s * a.eval l + s ^ 2 * b.eval l := by linear_combination h1
  have hc' : (derivative c).eval l =
      2 * s * (derivative a).eval l + s ^ 2 * (derivative b).eval l := by linear_combination h2
  simp only [Rp, derivative_add, derivative_mul, derivative_sq, C_ofNat, eval_sub, eval_add,
    eval_mul, eval_pow, eval_ofNat]
  rw [hc, hc']
  ring


theorem natDegree_eq_of_ode [CharZero K] {u w : K[X]} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : w * derivative u = derivative w * u)
    (hpos : 0 < u.natDegree + w.natDegree) :
    u.natDegree = w.natDegree := by
  have hu0 : u.natDegree ≠ 0 := by
    intro h0
    have hd : derivative u = 0 := by
      rw [eq_C_of_natDegree_eq_zero h0]; simp
    rw [hd, mul_zero] at h
    have hw' : derivative w = 0 := by
      rcases mul_eq_zero.1 h.symm with h1 | h1
      · exact h1
      · exact absurd h1 hu
    have := derivative_eq_zero.1 hw'
    omega
  have hw0 : w.natDegree ≠ 0 := by
    intro h0
    have hd : derivative w = 0 := by
      rw [eq_C_of_natDegree_eq_zero h0]; simp
    rw [hd, zero_mul] at h
    have hu' : derivative u = 0 := by
      rcases mul_eq_zero.1 h with h1 | h1
      · exact absurd h1 hw
      · exact h1
    have := derivative_eq_zero.1 hu'
    omega
  obtain ⟨du, hdu⟩ := Nat.exists_eq_succ_of_ne_zero hu0
  obtain ⟨dw, hdw⟩ := Nat.exists_eq_succ_of_ne_zero hw0
  have e1 : (w * derivative u).coeff (dw + 1 + du) =
      w.leadingCoeff * (u.leadingCoeff * (du + 1)) := by
    rw [coeff_mul_add_eq_of_natDegree_le (df := dw + 1) (dg := du)]
    · rw [coeff_derivative]; simp [leadingCoeff, hdu, hdw]
    · omega
    · refine (natDegree_derivative_le u).trans ?_; omega
  have e2 : (derivative w * u).coeff (dw + (du + 1)) =
      w.leadingCoeff * (dw + 1) * u.leadingCoeff := by
    rw [coeff_mul_add_eq_of_natDegree_le (df := dw) (dg := du + 1)]
    · rw [coeff_derivative]; simp [leadingCoeff, hdu, hdw]
    · refine (natDegree_derivative_le w).trans ?_; omega
    · omega
  have := congrArg (fun p => p.coeff (dw + 1 + du)) h
  rw [e1, show dw + 1 + du = dw + (du + 1) by omega, e2] at this
  have hl : w.leadingCoeff * u.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.2 hw) (leadingCoeff_ne_zero.2 hu)
  have h3 : ((du : K) + 1) = (dw : K) + 1 := by
    apply mul_left_cancel₀ hl
    linear_combination this
  have : du = dw := by exact_mod_cast add_right_cancel h3
  omega

theorem exists_const_mul_of_ode [CharZero K] (u w : K[X]) (hw : w ≠ 0)
    (h : w * derivative u = derivative w * u) : ∃ κ : K, u = C κ * w := by
  by_cases hu : u = 0
  · exact ⟨0, by simp [hu]⟩
  by_cases hs : u.natDegree + w.natDegree = 0
  · have hu0 : u.natDegree = 0 := by omega
    have hw0 : w.natDegree = 0 := by omega
    have hu' := eq_C_of_natDegree_eq_zero hu0
    have hw' := eq_C_of_natDegree_eq_zero hw0
    have hw1 : w.coeff 0 ≠ 0 := by
      intro h0; apply hw; rw [hw', h0]; simp
    refine ⟨u.coeff 0 / w.coeff 0, ?_⟩
    calc u = C (u.coeff 0) := hu'
      _ = C (u.coeff 0 / w.coeff 0) * C (w.coeff 0) := by
        rw [← C_mul]; congr 1; field_simp
      _ = C (u.coeff 0 / w.coeff 0) * w := by rw [← hw']
  · have hn := natDegree_eq_of_ode hu hw h (by omega)
    set κ := u.leadingCoeff / w.leadingCoeff with hκ
    refine ⟨κ, ?_⟩
    have hwl : w.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hw
    by_contra hne
    have hh : u - C κ * w ≠ 0 := sub_ne_zero.2 hne
    have hode : w * derivative (u - C κ * w) = derivative w * (u - C κ * w) := by
      simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
      linear_combination h
    have hpos : 0 < (u - C κ * w).natDegree + w.natDegree := by omega
    have := natDegree_eq_of_ode hh hw hode hpos
    have hc : (u - C κ * w).coeff w.natDegree = 0 := by
      rw [coeff_sub, coeff_C_mul]
      have : u.coeff w.natDegree = u.leadingCoeff := by rw [← hn]; rfl
      rw [this]
      have : w.coeff w.natDegree = w.leadingCoeff := rfl
      rw [this, hκ]; field_simp; ring
    rw [← this] at hc
    exact (leadingCoeff_ne_zero.2 hh) hc


theorem Rp_ne_zero [IsAlgClosed K] [CharZero K] (a b c : K[X])
    (hns : ¬ IsSquare (a ^ 2 + b * c)) : Rp a b c ≠ 0 := by
  intro hR
  have hb : b ≠ 0 := by
    rintro rfl; exact hns ⟨a, by ring⟩
  have key : b ^ 2 * Rp a b c =
      (b * derivative (a ^ 2 + b * c) - 2 * derivative b * (a ^ 2 + b * c)) ^ 2 -
        4 * (a ^ 2 + b * c) * (b * derivative a - derivative b * a) ^ 2 := by
    simp only [Rp, derivative_add, derivative_mul, derivative_sq, C_ofNat]
    ring
  rw [hR, mul_zero] at key
  by_cases h2 : b * derivative a - derivative b * a = 0
  · have hΔ1 : b * derivative (a ^ 2 + b * c) - 2 * derivative b * (a ^ 2 + b * c) = 0 := by
      have : (b * derivative (a ^ 2 + b * c) - 2 * derivative b * (a ^ 2 + b * c)) ^ 2 = 0 := by
        rw [h2] at key; linear_combination -key
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    obtain ⟨κ, hκ⟩ := exists_const_mul_of_ode a b hb (by linear_combination h2)
    subst hκ
    have e : b * (b * derivative c - derivative b * c) = 0 := by
      simp only [derivative_add, derivative_mul, derivative_sq, C_ofNat, derivative_C, zero_mul,
        zero_add] at hΔ1
      linear_combination hΔ1
    have e' : b * derivative c = derivative b * c := by
      have := (mul_eq_zero.1 e).resolve_left hb
      linear_combination this
    obtain ⟨l, hl⟩ := exists_const_mul_of_ode c b hb e'
    subst hl
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (κ ^ 2 + l) (n := 2) (by norm_num)
    apply hns
    refine ⟨C μ * b, ?_⟩
    have h' : (C μ * b) * (C μ * b) = C (μ ^ 2) * b ^ 2 := by rw [C_pow]; ring
    rw [h', hμ, C_add, C_pow]
    ring
  · have hsq : (b * derivative (a ^ 2 + b * c) - 2 * derivative b * (a ^ 2 + b * c)) ^ 2 =
        (b * derivative a - derivative b * a) ^ 2 * (4 * (a ^ 2 + b * c)) := by
      linear_combination (-1 : K[X]) * key
    have hd := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (two_ne_zero)).1 (⟨_, hsq⟩ :
      (b * derivative a - derivative b * a) ^ 2 ∣
        (b * derivative (a ^ 2 + b * c) - 2 * derivative b * (a ^ 2 + b * c)) ^ 2)
    obtain ⟨t, ht⟩ := hd
    rw [ht] at hsq
    have ht2 : t ^ 2 = 4 * (a ^ 2 + b * c) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 h2)
      linear_combination hsq
    apply hns
    refine ⟨C (1 / 2) * t, ?_⟩
    have h4 : (C (1 / 2 : K) * C (1 / 2 : K)) * 4 = 1 := by
      have := congrArg (C : K → K[X]) (show (1 / 2 : K) * (1 / 2) * 4 = 1 by norm_num)
      simpa only [map_mul, map_ofNat, map_one] using this
    linear_combination (-(C (1 / 2 : K) * C (1 / 2 : K))) * ht2 + (-(a ^ 2 + b * c)) * h4


/-- `p_v = det [v | N v]` for `v : Fin 2 → K`, as a polynomial in the variable of `N`. -/
noncomputable def pv (N : Matrix (Fin 2) (Fin 2) K[X]) (v : Fin 2 → K) : K[X] :=
  Matrix.det !![C (v 0), (N.mulVec fun i => C (v i)) 0; C (v 1), (N.mulVec fun i => C (v i)) 1]

theorem pv_eq (N : Matrix (Fin 2) (Fin 2) K[X]) (htr : N 1 1 = -N 0 0) (v : Fin 2 → K) :
    pv N v = C (v 0 ^ 2) * N 1 0 - C (2 * v 0 * v 1) * N 0 0 - C (v 1 ^ 2) * N 0 1 := by
  simp only [pv, Matrix.det_fin_two_of, Matrix.mulVec, dotProduct, Fin.sum_univ_two, htr, C_mul,
    C_pow, map_ofNat]
  ring

theorem pv_eq_ps (N : Matrix (Fin 2) (Fin 2) K[X]) (htr : N 1 1 = -N 0 0) (v : Fin 2 → K)
    (h0 : v 0 ≠ 0) : pv N v = C (v 0 ^ 2) * ps (N 0 0) (N 0 1) (N 1 0) (v 1 / v 0) := by
  rw [pv_eq N htr v, ps]
  have e1 : C (2 * v 0 * v 1) = C (v 0 ^ 2) * C (2 * (v 1 / v 0)) := by
    rw [← C_mul]; congr 1; field_simp
  have e2 : C (v 1 ^ 2) = C (v 0 ^ 2) * C ((v 1 / v 0) ^ 2) := by
    rw [← C_mul]; congr 1; field_simp
  rw [e1, e2]; ring


theorem coeff_ps (a b c : K[X]) (s : K) (n : ℕ) :
    (ps a b c s).coeff n = c.coeff n - 2 * s * a.coeff n - s ^ 2 * b.coeff n := by
  simp only [ps, coeff_sub, coeff_C_mul]

theorem eval_ps (a b c : K[X]) (s l : K) :
    (ps a b c s).eval l = c.eval l - 2 * s * a.eval l - s ^ 2 * b.eval l := by
  simp only [ps, eval_sub, eval_mul, eval_C]

theorem natDegree_ps_le (a b c : K[X]) (s : K) (m : ℕ) (ha : a.natDegree ≤ m)
    (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m) : (ps a b c s).natDegree ≤ m :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hc ((natDegree_C_mul_le _ _).trans ha)))
    ((natDegree_C_mul_le _ _).trans hb))

/-- The generic part: outside a finite set of `s`, the top coefficient is nonzero, `ps` has no
root in `S`, and no double root. -/
theorem exists_finite_bad [IsAlgClosed K] [CharZero K] (a b c : K[X]) (m : ℕ) (S : Finset K)
    (hns : ¬ IsSquare (a ^ 2 + b * c))
    (hm : ¬(a.coeff m = 0 ∧ b.coeff m = 0 ∧ c.coeff m = 0))
    (hpt : ∀ l : K, ¬(a.eval l = 0 ∧ b.eval l = 0 ∧ c.eval l = 0)) :
    ∃ B : Finset K, ∀ s ∉ B, (ps a b c s).coeff m ≠ 0 ∧ (∀ l ∈ S, (ps a b c s).eval l ≠ 0) ∧
      ∀ l, ¬((ps a b c s).eval l = 0 ∧ (derivative (ps a b c s)).eval l = 0) := by
  classical
  have hR := Rp_ne_zero a b c hns
  have h1 := quad_finite (a.coeff m) (b.coeff m) (c.coeff m) hm
  have h2 : (⋃ l ∈ S, {s : K | c.eval l - 2 * s * a.eval l - s ^ 2 * b.eval l = 0}).Finite :=
    Set.Finite.biUnion S.finite_toSet fun l _ =>
      quad_finite (a.eval l) (b.eval l) (c.eval l) (hpt l)
  have h3 : (⋃ l ∈ (Rp a b c).roots.toFinset,
      {s : K | c.eval l - 2 * s * a.eval l - s ^ 2 * b.eval l = 0}).Finite :=
    Set.Finite.biUnion (Rp a b c).roots.toFinset.finite_toSet fun l _ =>
      quad_finite (a.eval l) (b.eval l) (c.eval l) (hpt l)
  refine ⟨((h1.union h2).union h3).toFinset, fun s hs => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hs
  obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_ps]; exact fun h => hs1 h
  · intro l hl h0
    rw [eval_ps] at h0
    exact hs2 (Set.mem_biUnion hl h0)
  · rintro l ⟨e1, e2⟩
    have hRl := Rp_eval_eq_zero a b c s l e1 e2
    apply hs3
    refine Set.mem_biUnion (x := l) ?_ ?_
    · simpa [Multiset.mem_toFinset, mem_roots hR] using hRl
    · rw [eval_ps] at e1; exact e1


/-- A matrix with `N * N = f • 1`, `f` not a square, is traceless. -/
theorem trace_eq_zero_of_sq (N : Matrix (Fin 2) (Fin 2) K[X]) (f : K[X])
    (hsq : N * N = Matrix.scalar (Fin 2) f) (hns : ¬ IsSquare f) :
    N 1 1 = -N 0 0 ∧ N 0 0 ^ 2 + N 0 1 * N 1 0 = f := by
  have h00 := congrFun (congrFun hsq 0) 0
  have h01 := congrFun (congrFun hsq 0) 1
  have h10 := congrFun (congrFun hsq 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    one_ne_zero] at h00 h01 h10
  have hf : N 0 0 ^ 2 + N 0 1 * N 1 0 = f := by rw [← h00]; ring
  refine ⟨?_, hf⟩
  by_cases hb : N 0 1 = 0
  · by_cases hc : N 1 0 = 0
    · exact absurd ⟨N 0 0, by rw [← hf, hb]; ring⟩ hns
    · have : N 1 0 * (N 0 0 + N 1 1) = 0 := by linear_combination h10
      have := (mul_eq_zero.1 this).resolve_left hc
      linear_combination this
  · have : N 0 1 * (N 0 0 + N 1 1) = 0 := by linear_combination h01
    have := (mul_eq_zero.1 this).resolve_left hb
    linear_combination this

open scoped Classical in
/-- **Leaf lemma.** `N = [[a, b], [c, -a]]` a `2 × 2` matrix over `K[X]`, `K` algebraically closed
of characteristic `0`, `N² = f` with `f` not a square, entries of degree `≤ m`, the coefficients
of `X^m` not all zero, `N(l) ≠ 0` for every `l ∈ K`, `S` finite.  For all but finitely many
directions `v = (v₀, v₁)` (here: `v₀ ≠ 0` and `v₁ / v₀` outside a finite set `B`) the polynomial
`p_v = det [v | N v]` has degree exactly `m`, `m` distinct roots (it is separable), and no
root in `S`. -/
theorem exists_vector_roots [IsAlgClosed K] [CharZero K] (N : Matrix (Fin 2) (Fin 2) K[X])
    (f : K[X]) (m : ℕ) (hsq : N * N = Matrix.scalar (Fin 2) f) (hns : ¬ IsSquare f)
    (hdeg : ∀ i j, (N i j).natDegree ≤ m) (hlead : N.map (fun p => p.coeff m) ≠ 0)
    (hpt : ∀ l : K, N.map (Polynomial.eval l) ≠ 0) (S : Finset K) :
    ∃ B : Finset K, ∀ v : Fin 2 → K, v 0 ≠ 0 → v 1 / v 0 ∉ B →
      (pv N v).natDegree = m ∧ (pv N v).roots.Nodup ∧ (pv N v).roots.toFinset.card = m ∧
        (pv N v).Separable ∧ ∀ l ∈ S, (pv N v).eval l ≠ 0 := by
  obtain ⟨htr, hf⟩ := trace_eq_zero_of_sq N f hsq hns
  rw [← hf] at hns
  have hm : ¬((N 0 0).coeff m = 0 ∧ (N 0 1).coeff m = 0 ∧ (N 1 0).coeff m = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hlead
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, htr]
  have hp : ∀ l : K, ¬((N 0 0).eval l = 0 ∧ (N 0 1).eval l = 0 ∧ (N 1 0).eval l = 0) := by
    intro l ⟨h1, h2, h3⟩
    apply hpt l
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, htr]
  obtain ⟨B, hB⟩ := exists_finite_bad (N 0 0) (N 0 1) (N 1 0) m S hns hm hp
  refine ⟨B, fun v h0 hv => ?_⟩
  obtain ⟨hc, hS, hd⟩ := hB _ hv
  have hv2 : v 0 ^ 2 ≠ 0 := pow_ne_zero 2 h0
  rw [pv_eq_ps N htr v h0]
  set p := ps (N 0 0) (N 0 1) (N 1 0) (v 1 / v 0) with hpdef
  have hp0 : p ≠ 0 := fun h => hc (by rw [h]; simp)
  have hdegp : p.natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_ps_le _ _ _ _ m (hdeg 0 0) (hdeg 0 1) (hdeg 1 0)) hc
  have hnodup : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra hlt
    obtain ⟨r1, r2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp0).1 (not_le.1 hlt)
    exact hd x ⟨r1, r2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul (by simpa using hv2), hdegp]
  · rw [roots_C_mul _ hv2]; exact hnodup
  · rw [roots_C_mul _ hv2, Multiset.toFinset_card_of_nodup hnodup,
      IsAlgClosed.card_roots_eq_natDegree, hdegp]
  · refine (nodup_roots_iff_of_splits ?_ (IsAlgClosed.splits _)).1 ?_
    · exact mul_ne_zero (by simpa using hv2) hp0
    · rw [roots_C_mul _ hv2]; exact hnodup
  · intro l hl
    rw [eval_mul, eval_C]
    exact mul_ne_zero hv2 (hS l hl)


theorem one_le_of_not_isSquare [IsAlgClosed K] [CharZero K] (N : Matrix (Fin 2) (Fin 2) K[X])
    (f : K[X]) (m : ℕ) (hsq : N * N = Matrix.scalar (Fin 2) f) (hns : ¬ IsSquare f)
    (hdeg : ∀ i j, (N i j).natDegree ≤ m) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨-, hf⟩ := trace_eq_zero_of_sq N f hsq hns
  have e : ∀ i j, N i j = C ((N i j).coeff 0) := fun i j =>
    eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hdeg i j))
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((N 0 0).coeff 0 ^ 2 + (N 0 1).coeff 0 * (N 1 0).coeff 0) (n := 2) (by norm_num)
  apply hns
  refine ⟨C μ, ?_⟩
  rw [← hf, e 0 0, e 0 1, e 1 0, ← C_mul, ← C_pow, ← C_mul, ← C_add, ← hμ]
  simp [sq]

/-- The leaf lemma, existence form: for every finite `S ⊂ K` there is `v ≠ 0` with `p_v` of
degree exactly `m`, separable (`m` distinct roots) and with no root in `S`. -/
theorem exists_vector_roots_exists [IsAlgClosed K] [CharZero K] (N : Matrix (Fin 2) (Fin 2) K[X])
    (f : K[X]) (m : ℕ) (hsq : N * N = Matrix.scalar (Fin 2) f) (hns : ¬ IsSquare f)
    (hdeg : ∀ i j, (N i j).natDegree ≤ m) (hlead : N.map (fun p => p.coeff m) ≠ 0)
    (hpt : ∀ l : K, N.map (Polynomial.eval l) ≠ 0) (S : Finset K) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ (pv N v).natDegree = m ∧ (pv N v).roots.Nodup ∧
      (pv N v).Separable ∧ ∀ l ∈ S, (pv N v).eval l ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_vector_roots N f m hsq hns hdeg hlead hpt S
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset B
  have h1 : (![1, s] : Fin 2 → K) 0 ≠ 0 := by simp
  obtain ⟨a1, a2, -, a4, a5⟩ := hB ![1, s] h1 (by simpa using hs)
  exact ⟨![1, s], fun h => h1 (by rw [h]; rfl), a1, a2, a4, a5⟩

end AbelianPetri.Spectral
