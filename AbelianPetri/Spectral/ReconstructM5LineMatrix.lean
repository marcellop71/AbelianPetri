/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Plan

/-!
# M5, input (3d): a line matrix has rank one on both charts

## Proved here

* `rankOneOn_of_sq`: a `2 × 2` polynomial matrix `M` with `M * M = g`, trace zero and
  `M(l) ≠ 0` for every `l` has rank one at every `ℂ`-point `(l, y)` of `y² = g`:
  `M(l) ≠ y` (trace) and `det (M(l) - y) = y² - g(l) = 0`.
* `reflect_mul_self`, `reflect_trace`, `reflect_ne_zero_at`: the entrywise reflection
  `N.map (reflect d)` of a line matrix (the chart `l'`) satisfies the same with
  `f.reflect (2 d)` (`Polynomial.reflect_mul`, `Polynomial.eval₂_reflect_eq_zero_iff`, and the
  coefficient of degree `d` at `l' = 0`).
* `lineMatrixRankOne : LineMatrixRankOne`.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open SpecLocus FibreMatrix Polynomial EigenQuotient

/-- A traceless matrix squaring to `g`, nowhere zero, has rank one at every point of `y² = g`. -/
theorem rankOneOn_of_sq (g : ℂ[X]) (M : Matrix (Fin 2) (Fin 2) ℂ[X])
    (hsq : M * M = Matrix.scalar (Fin 2) g) (htr : M.trace = 0)
    (hne : ∀ l : ℂ, M.map (Polynomial.eval l) ≠ 0) : RankOneOn g M := by
  intro τ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hy : ptY τ * ptY τ = g.eval (ptL τ) := ptY_mul_self τ
  have e00 := congrArg (fun A => (A 0 0).eval (ptL τ)) hsq
  have et := congrArg (Polynomial.eval (ptL τ)) htr
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    eval_add, eval_mul] at e00
  simp only [Matrix.trace_fin_two, eval_add, eval_zero] at et
  refine ⟨fun h => hne (ptL τ) ?_, ?_⟩
  · have k00 := congrFun (congrFun h 0) 0
    have k11 := congrFun (congrFun h 1) 1
    have k01 := congrFun (congrFun h 0) 1
    have k10 := congrFun (congrFun h 1) 0
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01,
      Matrix.one_apply_ne h10, smul_eq_mul, mul_one, mul_zero] at k00 k11 k01 k10
    have hy0 : ptY τ = 0 := by linear_combination (et - k00 - k11) / 2
    rw [hy0] at k00 k11
    ext i j
    fin_cases i <;> fin_cases j
    · exact k00
    · exact k01
    · exact k10
    · exact k11
  · rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne h01, Matrix.one_apply_ne h10, smul_eq_mul, mul_one, mul_zero, sub_zero]
    have hs : (M 1 1).eval (ptL τ) = -(M 0 0).eval (ptL τ) := by linear_combination et
    rw [hs]
    linear_combination hy - e00

variable {f : ℂ[X]} {d : ℕ} {N : Matrix (Fin 2) (Fin 2) ℂ[X]}

/-- The reflection of a matrix squaring to `f` squares to `f.reflect (2 d)`. -/
theorem reflect_mul_self (hsq : N * N = Matrix.scalar (Fin 2) f)
    (hdeg : ∀ i j, (N i j).natDegree ≤ d) :
    N.map (reflect d) * N.map (reflect d) = Matrix.scalar (Fin 2) (f.reflect (2 * d)) := by
  ext i j
  have h := congrFun (congrFun hsq i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h ⊢
  rw [← reflect_mul _ _ (hdeg i 0) (hdeg 0 j), ← reflect_mul _ _ (hdeg i 1) (hdeg 1 j),
    ← reflect_add, h, two_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- The reflection of a traceless matrix is traceless. -/
theorem reflect_trace (htr : N.trace = 0) : (N.map (reflect d)).trace = 0 := by
  rw [Matrix.trace_fin_two] at htr ⊢
  rw [Matrix.map_apply, Matrix.map_apply, ← reflect_add, htr, reflect_zero]

/-- The reflection of a line matrix vanishes at no point of the chart `l'`. -/
theorem reflect_ne_zero_at (hdeg : ∀ i j, (N i j).natDegree ≤ d)
    (hev : ∀ l : ℂ, N.map (Polynomial.eval l) ≠ 0) (hco : N.map (fun r => r.coeff d) ≠ 0)
    (l : ℂ) : (N.map (reflect d)).map (Polynomial.eval l) ≠ 0 := by
  intro h
  by_cases hl : l = 0
  · refine hco ?_
    ext i j
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply, Matrix.map_apply, hl, ← coeff_zero_eq_eval_zero, coeff_reflect,
      revAt_le (Nat.zero_le d), Nat.sub_zero] at this
    rw [Matrix.map_apply, this, Matrix.zero_apply]
  · refine hev l⁻¹ ?_
    let : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero hl)
    ext i j
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.zero_apply] at this
    have h2 := (eval₂_reflect_eq_zero_iff (RingHom.id ℂ) l⁻¹ d (N i j) (hdeg i j)).1
      (by rw [invOf_eq_inv, inv_inv]; exact this)
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact h2

/-- **(3d)** A line matrix has rank one at every `ℂ`-point of both charts. -/
theorem lineMatrixRankOne : LineMatrixRankOne := by
  rintro f d N ⟨-, hsq, hdeg, htr, -, hev, hco⟩
  rw [matInf_eq_reflect, mat_coeffs d N hdeg]
  exact ⟨rankOneOn_of_sq f N hsq htr hev, rankOneOn_of_sq _ _ (reflect_mul_self hsq hdeg)
    (reflect_trace htr) (reflect_ne_zero_at hdeg hev hco)⟩

end AbelianPetri.Spectral.Reconstruct
