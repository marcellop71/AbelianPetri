/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-!
# A cyclic vector for a traceless endomorphism of a rank two free module

Let `R` be a commutative local ring in which `2` is invertible, `N` a free `R`-module of rank
two and `Y : N →ₗ[R] N` of trace zero, not zero modulo the maximal ideal `𝔪` (that is, `Y` does
not map `N` into `𝔪 • N`). Then:

* `Y ∘ Y = f • id` with `f = -det Y` (`comp_self_eq_smul_id`);
* there is `v` such that `(v, Y v)` is an `R`-basis of `N` (`exists_basis_cyclic`);
* the map `R × R → N`, `(r, s) ↦ r • v + s • Y v`, is bijective and intertwines
  `(r, s) ↦ (f s, r)` with `Y`, i.e. `N` is free of rank one over `R[y]/(y² - f)`
  (`exists_cyclic_equiv`);
* the matrix form (`exists_isUnit_det_mulVec`): for a traceless `2 × 2` matrix `M` with a unit
  entry there is `v : Fin 2 → R` such that the matrix with rows `v` and `M.mulVec v` has unit
  determinant.
-/

namespace AbelianPetri.Spectral

open Module

section Matrix

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Matrix form of the cyclic vector: the rows of `Matrix.of ![v, M.mulVec v]` are `v` and
`M v`. -/
theorem exists_isUnit_det_mulVec (h2 : IsUnit (2 : R)) (M : Matrix (Fin 2) (Fin 2) R)
    (htr : M.trace = 0) (hM : ∃ i j, IsUnit (M i j)) :
    ∃ v : Fin 2 → R, IsUnit (Matrix.det (Matrix.of ![v, M.mulVec v])) := by
  have hd : M 1 1 = -M 0 0 := by
    rw [Matrix.trace_fin_two] at htr
    exact eq_neg_of_add_eq_zero_right htr
  have key : ∀ v : Fin 2 → R, Matrix.det (Matrix.of ![v, M.mulVec v]) =
      M 1 0 * v 0 ^ 2 - 2 * M 0 0 * v 0 * v 1 - M 0 1 * v 1 ^ 2 := by
    intro v
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, hd]
    ring
  by_cases hb : IsUnit (M 0 1)
  · refine ⟨![0, 1], ?_⟩
    rw [key]
    simpa using hb.neg
  by_cases hc : IsUnit (M 1 0)
  · refine ⟨![1, 0], ?_⟩
    rw [key]
    simpa using hc
  have ha : IsUnit (M 0 0) := by
    obtain ⟨i, j, hij⟩ := hM
    fin_cases i <;> fin_cases j
    · exact hij
    · exact absurd hij hb
    · exact absurd hij hc
    · simpa [hd] using hij
  refine ⟨![1, 1], ?_⟩
  rw [key]
  by_contra hu
  have h2a : IsUnit (2 * M 0 0) := h2.mul ha
  have e : 2 * M 0 0 = (M 1 0 + -M 0 1) + -(M 1 0 - M 0 1 - 2 * M 0 0) := by ring
  have hx : M 1 0 * 1 ^ 2 - 2 * M 0 0 * 1 * 1 - M 0 1 * 1 ^ 2 =
      M 1 0 - M 0 1 - 2 * M 0 0 := by ring
  rw [e] at h2a
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h2a with h | h
  · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h | h
    · exact hc h
    · exact hb (by simpa using h)
  · apply hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx]
    exact (IsUnit.neg_iff _).mp h

end Matrix

section Module

variable {R : Type*} [CommRing R] [IsLocalRing R]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- `Y` is not zero modulo `𝔪`: it does not map `N` into `𝔪 • N`. -/
def NonzeroModMax (Y : N →ₗ[R] N) : Prop :=
  ¬ ∀ n : N, Y n ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R N)

/-- If `Y` is not zero modulo `𝔪`, some entry of its matrix in any finite basis is a unit. -/
theorem exists_isUnit_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R N)
    (Y : N →ₗ[R] N) (hY : NonzeroModMax Y) :
    ∃ i j, IsUnit (LinearMap.toMatrix b b Y i j) := by
  by_contra hcon
  push Not at hcon
  apply hY
  intro n
  have hmem : ∀ i j, LinearMap.toMatrix b b Y i j • b i ∈
      (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R N) := fun i j =>
    Submodule.smul_mem_smul (by simpa using hcon i j) Submodule.mem_top
  have hYb : ∀ j, Y (b j) ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R N) := by
    intro j
    have : Y (b j) = ∑ i, LinearMap.toMatrix b b Y i j • b i := by
      simp only [LinearMap.toMatrix_apply]
      exact (b.sum_repr _).symm
    rw [this]
    exact Submodule.sum_mem _ fun i _ => hmem i j
  have hn : Y n = ∑ j, b.repr n j • Y (b j) := by
    conv_lhs => rw [← b.sum_repr n]
    simp only [map_sum, map_smul]
  rw [hn]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.smul_of_tower_mem _ _ (hYb j)

variable [Module.Free R N] [Module.Finite R N]

/-- Cayley--Hamilton for a traceless endomorphism of a free module of rank two. -/
theorem comp_self_eq_smul_id (hN : finrank R N = 2) (Y : N →ₗ[R] N)
    (htr : LinearMap.trace R N Y = 0) :
    Y ∘ₗ Y = (-LinearMap.det Y) • (LinearMap.id : N →ₗ[R] N) := by
  let b := Module.finBasisOfFinrankEq R N hN
  have hM : (LinearMap.toMatrix b b Y).trace = 0 := by
    rw [← LinearMap.trace_eq_matrix_trace R b Y]; exact htr
  have hdet : LinearMap.det Y = (LinearMap.toMatrix b b Y).det :=
    (LinearMap.det_toMatrix b Y).symm
  apply (LinearMap.toMatrix b b).injective
  rw [LinearMap.toMatrix_comp b b b, map_smul, LinearMap.toMatrix_id, hdet]
  generalize LinearMap.toMatrix b b Y = M at hM ⊢
  have hd : M 1 1 = -M 0 0 := by
    rw [Matrix.trace_fin_two] at hM
    exact eq_neg_of_add_eq_zero_right hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hd] <;> ring

/-- **Cyclic vector.** There is `v` such that `(v, Y v)` is an `R`-basis of `N`. -/
theorem exists_basis_cyclic (h2 : IsUnit (2 : R)) (hN : finrank R N = 2) (Y : N →ₗ[R] N)
    (htr : LinearMap.trace R N Y = 0) (hY : NonzeroModMax Y) :
    ∃ (v : N) (B : Basis (Fin 2) R N), ∀ i, B i = ![v, Y v] i := by
  let b := Module.finBasisOfFinrankEq R N hN
  have hM : (LinearMap.toMatrix b b Y).trace = 0 := by
    rw [← LinearMap.trace_eq_matrix_trace R b Y]; exact htr
  obtain ⟨vv, hvv⟩ := exists_isUnit_det_mulVec h2 _ hM (exists_isUnit_entry b Y hY)
  set v : N := b.equivFun.symm vv with hv
  have hrepr : ⇑(b.repr v) = vv := by
    change b.equivFun v = vv
    rw [hv]
    exact b.equivFun.apply_symm_apply vv
  have hYv : b.repr (Y v) = (LinearMap.toMatrix b b Y).mulVec vv := by
    rw [← LinearMap.toMatrix_mulVec_repr b b Y v, hrepr]
  have hdet : IsUnit (b.det ![v, Y v]) := by
    rw [Basis.det_apply]
    have : b.toMatrix ![v, Y v] = 
        (Matrix.of ![vv, (LinearMap.toMatrix b b Y).mulVec vv]).transpose := by
      ext i j
      fin_cases j <;> simp [Basis.toMatrix_apply, hrepr, hYv]
    rw [this, Matrix.det_transpose]
    exact hvv
  have hb := (Basis.is_basis_iff_det b).mpr hdet
  exact ⟨v, Basis.mk hb.1 hb.2.ge, fun i => by simp⟩

/-- **Rank one over the quadratic algebra.** `(r, s) ↦ r • v + s • Y v` is a linear
isomorphism `R × R ≃ N` intertwining `(r, s) ↦ (f s, r)` with `Y`, where `f = -det Y`;
that is, `N` is free of rank one over `R[y]/(y² - f)`, `y` acting as `Y`. -/
theorem exists_cyclic_equiv (h2 : IsUnit (2 : R)) (hN : finrank R N = 2) (Y : N →ₗ[R] N)
    (htr : LinearMap.trace R N Y = 0) (hY : NonzeroModMax Y) :
    ∃ (v : N) (Φ : (R × R) ≃ₗ[R] N), (∀ r s, Φ (r, s) = r • v + s • Y v) ∧
      ∀ x : R × R, Y (Φ x) = Φ (-LinearMap.det Y * x.2, x.1) := by
  obtain ⟨v, B, hB⟩ := exists_basis_cyclic h2 hN Y htr hY
  have hB0 : B 0 = v := by simpa using hB 0
  have hB1 : B 1 = Y v := by simpa using hB 1
  let Φ : (R × R) ≃ₗ[R] N := (LinearEquiv.finTwoArrow R R).symm.trans B.equivFun.symm
  have hΦ : ∀ r s, Φ (r, s) = r • v + s • Y v := by
    intro r s
    simp [Φ, Basis.equivFun_symm_apply, Fin.sum_univ_two, hB0, hB1]
  have hYY : Y (Y v) = (-LinearMap.det Y) • v :=
    LinearMap.congr_fun (comp_self_eq_smul_id hN Y htr) v
  refine ⟨v, Φ, hΦ, fun x => ?_⟩
  obtain ⟨r, s⟩ := x
  rw [hΦ, hΦ, map_add, map_smul, map_smul, hYY]
  simp only [smul_smul, mul_comm s]
  abel

end Module

end AbelianPetri.Spectral
