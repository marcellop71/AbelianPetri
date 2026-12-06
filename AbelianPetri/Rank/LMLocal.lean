/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-!
# A local lemma for the sheaf side of the tensor rank: the relation `Σ aᵢ ψ(evᵢ) = 0`

Let `R` be a commutative ring, `h ∈ R` a nonzerodivisor and `a : Fin m → R`. Put

* `Edual a h := {f : Fin m → R | Σ aᵢ fᵢ ∈ R ∙ h}`, a submodule of `Fin m → R`;
* `E a h := Edual a h →ₗ[R] R`, its dual;
* `ev a h i ∈ E a h`, the `i`-th coordinate `f ↦ fᵢ`.

In the application (`Rank.HomToPetri`) `R` is the local ring of the curve at a point, `Edual` the
stalk of the dual of the kernel of evaluation, `E` the stalk of the (reflexive) bundle itself,
and `ψ` the stalk of `E → Q` with `Q` supported on the divisor of `h`.

## Proved here

* `exists_lambda₀`: there is `λ₀ ∈ E a h` with `h • λ₀ = Σ aᵢ • evᵢ` (namely
  `λ₀ f = (Σ aᵢ fᵢ) / h`, well defined because `h` is a nonzerodivisor);
* `sum_smul_ev_eq_zero_of_smul_eq_zero`: for every `R`-module `M` killed by `h` and every
  `R`-linear `ψ : E a h → M`, `Σ aᵢ • ψ(evᵢ) = 0`;
* `sum_smul_ev_eq_zero`: the case `M = R ⧸ (h)`; `sum_mk_mul_ev_eq_zero`: the same written as
  `Σ [aᵢ] * ψ(evᵢ) = 0` in the ring `R ⧸ (h)`.

## Not proved here

Nothing about sheaves: the identification of stalks with `Edual` / `E` is `Rank.HomToPetri`'s.
The brief asked for `R` local; locality is not used, so the statements are for any commutative
ring.
-/

namespace AbelianPetri.Rank.LMLocal

open Finset

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The pairing `f ↦ Σ aᵢ fᵢ`. -/
def pairing (a : Fin m → R) : (Fin m → R) →ₗ[R] R where
  toFun f := ∑ i, a i * f i
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' r f := by simp [mul_sum, mul_left_comm]

@[simp]
theorem pairing_apply (a : Fin m → R) (f : Fin m → R) : pairing a f = ∑ i, a i * f i := rfl

/-- `Edual a h = {f : Fin m → R | Σ aᵢ fᵢ ∈ R ∙ h}`. -/
def Edual (a : Fin m → R) (h : R) : Submodule R (Fin m → R) :=
  (R ∙ h).comap (pairing a)

theorem mem_Edual {a : Fin m → R} {h : R} {f : Fin m → R} :
    f ∈ Edual a h ↔ ∑ i, a i * f i ∈ R ∙ h := Iff.rfl

/-- `E a h`, the dual of `Edual a h`. -/
abbrev E (a : Fin m → R) (h : R) : Type _ := Edual a h →ₗ[R] R

/-- The `i`-th coordinate `f ↦ fᵢ`, as an element of `E a h`. -/
def ev (a : Fin m → R) (h : R) (i : Fin m) : E a h :=
  (LinearMap.proj i).comp (Edual a h).subtype

@[simp]
theorem ev_apply (a : Fin m → R) (h : R) (i : Fin m) (f : Edual a h) :
    ev a h i f = (f : Fin m → R) i := rfl

/-- There is `λ₀ ∈ E a h` with `h • λ₀ = Σ aᵢ • evᵢ`. -/
theorem exists_lambda₀ (a : Fin m → R) {h : R} (hh : h ∈ nonZeroDivisors R) :
    ∃ lam₀ : E a h, h • lam₀ = ∑ i, a i • ev a h i := by
  have key : ∀ f : Edual a h, ∃ c : R, h * c = ∑ i, a i * (f : Fin m → R) i := fun f => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem_Edual.mp f.2)
    exact ⟨c, by rw [mul_comm]; exact hc⟩
  choose c hc using key
  have cancel : ∀ x y : R, h * x = h * y → x = y := fun x y hxy =>
    (mul_cancel_left_mem_nonZeroDivisors hh).mp hxy
  let lam₀ : E a h :=
    { toFun := c
      map_add' := fun f g => cancel _ _ (by
        rw [mul_add, hc, hc, hc, ← sum_add_distrib]
        simp [mul_add])
      map_smul' := fun r f => cancel _ _ (by
        rw [hc, smul_eq_mul, mul_left_comm, hc, mul_sum]
        simp [mul_left_comm]) }
  refine ⟨lam₀, LinearMap.ext fun f => ?_⟩
  simp [lam₀, hc, LinearMap.sum_apply]

/-- For every `R`-module `M` killed by `h` and every `R`-linear `ψ : E a h → M`,
`Σ aᵢ • ψ(evᵢ) = 0`. -/
theorem sum_smul_ev_eq_zero_of_smul_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (a : Fin m → R) {h : R} (hh : h ∈ nonZeroDivisors R) (hM : ∀ x : M, h • x = 0)
    (ψ : E a h →ₗ[R] M) : ∑ i, a i • ψ (ev a h i) = 0 := by
  obtain ⟨lam₀, hlam⟩ := exists_lambda₀ a hh
  simp_rw [← map_smul, ← map_sum, ← hlam, map_smul, hM]

/-- In `R ⧸ (h)` every element is killed by `h`. -/
theorem smul_eq_zero_quotient (h : R) (x : R ⧸ Ideal.span {h}) : h • x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self h)

/-- For every `R`-linear `ψ : E a h → R ⧸ (h)`, `Σ aᵢ • ψ(evᵢ) = 0`. -/
theorem sum_smul_ev_eq_zero (a : Fin m → R) {h : R} (hh : h ∈ nonZeroDivisors R)
    (ψ : E a h →ₗ[R] R ⧸ Ideal.span {h}) : ∑ i, a i • ψ (ev a h i) = 0 :=
  sum_smul_ev_eq_zero_of_smul_eq_zero a hh (smul_eq_zero_quotient h) ψ

/-- `sum_smul_ev_eq_zero` written in the ring `R ⧸ (h)`: `Σ [aᵢ] * ψ(evᵢ) = 0`. -/
theorem sum_mk_mul_ev_eq_zero (a : Fin m → R) {h : R} (hh : h ∈ nonZeroDivisors R)
    (ψ : E a h →ₗ[R] R ⧸ Ideal.span {h}) :
    ∑ i, Ideal.Quotient.mk (Ideal.span {h}) (a i) * ψ (ev a h i) = 0 := by
  simpa [Algebra.smul_def] using sum_smul_ev_eq_zero a hh ψ

end AbelianPetri.Rank.LMLocal
