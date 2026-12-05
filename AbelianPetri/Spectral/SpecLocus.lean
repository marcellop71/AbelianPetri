/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.RelH1Finite
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# The `N`-twisted chart data (plan J v3, H3, algebra)

## The definition (referee of plan J v3, correction 1: the cokernel form)

`m : ℕ`, `M := dim m = 4 (m + 1)`. A point `c ∈ R^M` (`R` any commutative ring; `R = ℂ` for a
`ℂ`-point, `R = A ⊗ ℂ[x_1, …, x_M]` with `c = x` for the universal family) is a `2 × 2` matrix of
polynomials of degree `≤ m`, `N_{ij}(l) = ∑_{k ≤ m} c(i, j, k) l^k` (`mat`, `matEquiv`), written
on the chart `l' = 1 / l` of `ℙ¹` as `N^∞ = l'^m N(1 / l')` (`matInf`, the entrywise
`reflect m`) and on the overlap as `matGm`.

A reference configuration is chart data `G` on `ℙ¹_R` (`LineGluing R P₀ P₁ P₀₁`) with an
endomorphism `Y` with a pole of order `m` at `∞` (`LineGluing.SpecEnd`: `Y₀`, `Y₁`, `Y₀₁`,
`Y₁ = T^{-m} Y₀₁` on the overlap; the shape of `PencilEnd.exists_normalForms_lmE`). Then
`F^N := coker(N ⊗ 1 - 1 ⊗ Y)` on `𝒪² ⊗ G`, chart by chart (`LineGluing.specTwist`):

* on the chart `l`: `P₀² ⧸ range (v ↦ (∑_j N_{ij} v_j - Y₀ v_i)_i)` (`TwQuot (mat m c) Y₀`),
* on the chart `l'`: the same with `N^∞`, `Y₁`; on the overlap with `matGm`, `Y₀₁`,
* restrictions induced by those of `G` (`N^∞ = T^{-m} N` and `Y₁ = T^{-m} Y₀₁` on the overlap,
  so the image of the relations is again in the relations).

It is defined for every `c`: no condition `N² = f`, no cyclicity. The locus is the support of
the relative `H¹` of `F^N(d)` (`d = -1` in the plan): `H¹ = M₀₁ ⧸ (res₀ M₀ + res₁ M₁)`, Čech on
the two charts (`LineCharts.lean`). `SpecLocusLine.lean` takes for `G` the restriction to a line
of a reference configuration on `X × ℙ¹` and defines `C_j(N)` from it.

## Proved here

* `twMap`, `TwQuot`, and what the cokernel inherits from a semilinear map: `twQuotMap`,
  `twQuotMap_exists`, `twQuotMap_eq_zero`, `span_twQuotMap`.
* Coordinates: `dim`, `idx`, `mat`, `matInf`, `matGm`, `coeffs`, `matEquiv` (`R^M` is the set of
  `2 × 2` matrices over `R[l]` with entries of degree `≤ m`), `matInf_eq_reflect`, compatibility
  with ring maps (`mat_map`, `matInf_map`), with the charts (`chartZero_mat`,
  `chartInf_matInf`).
* `LineGluing.specTwist` (the definition above), `specTwist_isLocalizing` (quasi-coherence is
  inherited), `IsSpanning` (the part of `IsLocalizing` used for finiteness),
  `specTwist_isSpanning`, `finite_H1_specTwist`: **`H¹(F^N(d))` is a finite `R`-module** if `G`
  is spanning with `P₀` finite over `R[l]`; `isClosed_support_H1_specTwist`: **its support is
  closed in `Spec R`**.
* `LineGluing.BaseChange.EndCompat` (a base change of chart data respecting `Y`),
  `EndCompat.specTwist`: **`F^N` commutes with base change** (cokernels do), and
  `EndCompat.nontrivial_H1_specTwist_iff`: for a field `K` over `R` (a `K`-point `x` of
  `Spec R`), `H¹` of the twisted fibre at `x` is not zero iff `x ∈ supp H¹(F^N(d))`.

## Not proved here

Nothing geometric: no sheaf on `X × ℙ¹`; see `SpecLocusLine.lean`.
-/

noncomputable section

namespace AbelianPetri.Spectral

open Polynomial LaurentPolynomial Module TensorProduct

namespace SpecLocus

/-! ### The cokernel of `N ⊗ 1 - 1 ⊗ y` -/

section Tw

variable {B : Type*} [CommRing B] {P : Type*} [AddCommGroup P] [Module B P]

/-- `N ⊗ 1 - 1 ⊗ y` on `B² ⊗ P = P²`, for a `2 × 2` matrix `N` over `B` and an endomorphism `y`
of the `B`-module `P`: `v ↦ (∑ j, N i j • v j - y (v i))_i`. -/
def twMap (N : Matrix (Fin 2) (Fin 2) B) (y : P →ₗ[B] P) : (Fin 2 → P) →ₗ[B] (Fin 2 → P) :=
  LinearMap.pi fun i => (∑ j, N i j • LinearMap.proj j) - y ∘ₗ LinearMap.proj i

theorem twMap_apply (N : Matrix (Fin 2) (Fin 2) B) (y : P →ₗ[B] P) (v : Fin 2 → P) (i : Fin 2) :
    twMap N y v i = ∑ j, N i j • v j - y (v i) := by
  simp [twMap]

/-- The cokernel of `N ⊗ 1 - 1 ⊗ y` on `B² ⊗ P`. -/
abbrev TwQuot (N : Matrix (Fin 2) (Fin 2) B) (y : P →ₗ[B] P) : Type _ :=
  (Fin 2 → P) ⧸ LinearMap.range (twMap N y)

variable {B' : Type*} [CommRing B'] {P' : Type*} [AddCommGroup P'] [Module B' P'] {σ : B →+* B'}

/-- A semilinear map, componentwise on pairs. -/
def piMap (f : P →ₛₗ[σ] P') : (Fin 2 → P) →ₛₗ[σ] (Fin 2 → P') where
  toFun v i := f (v i)
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => map_smulₛₗ f _ _

@[simp] theorem piMap_apply (f : P →ₛₗ[σ] P') (v : Fin 2 → P) (i : Fin 2) :
    piMap f v i = f (v i) := rfl

theorem piMap_single (f : P →ₛₗ[σ] P') (i : Fin 2) (a : P) :
    piMap f (Pi.single i a) = Pi.single i (f a) := by
  funext j
  rw [piMap_apply]
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

variable {N : Matrix (Fin 2) (Fin 2) B} {y : P →ₗ[B] P} {N' : Matrix (Fin 2) (Fin 2) B'}
  {y' : P' →ₗ[B'] P'}

/-- A semilinear map `f` that carries `(N, y)` to `u • (N', y')` carries `N ⊗ 1 - 1 ⊗ y` to
`u • (N' ⊗ 1 - 1 ⊗ y')`. -/
theorem piMap_twMap (f : P →ₛₗ[σ] P') (u : B') (hN : ∀ i j, σ (N i j) = u * N' i j)
    (hy : ∀ a, f (y a) = u • y' (f a)) (v : Fin 2 → P) :
    piMap f (twMap N y v) = u • twMap N' y' (piMap f v) := by
  funext i
  simp only [piMap_apply, Pi.smul_apply, twMap_apply, map_sub, map_sum, map_smulₛₗ, hN, hy,
    smul_sub, Finset.smul_sum, mul_smul]

/-- The map induced on the cokernels. -/
def twQuotMap (f : P →ₛₗ[σ] P') (u : B') (hN : ∀ i j, σ (N i j) = u * N' i j)
    (hy : ∀ a, f (y a) = u • y' (f a)) : TwQuot N y →ₛₗ[σ] TwQuot N' y' :=
  Submodule.mapQ _ _ (piMap f) (by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_comap, piMap_twMap f u hN hy]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩)

@[simp] theorem twQuotMap_mk (f : P →ₛₗ[σ] P') (u : B') (hN : ∀ i j, σ (N i j) = u * N' i j)
    (hy : ∀ a, f (y a) = u • y' (f a)) (v : Fin 2 → P) :
    twQuotMap f u hN hy (Submodule.Quotient.mk v) = Submodule.Quotient.mk (piMap f v) := rfl

/-- If every element of `P'` is `f a` up to a power of the image of `x`, the same holds for
pairs, with a common power. -/
theorem exists_common (f : P →ₛₗ[σ] P') (x : B) (τ : ℕ → B') (hτ : ∀ n, σ (x ^ n) = τ n)
    (hex : ∀ z : P', ∃ (n : ℕ) (a : P), f a = τ n • z) (w : Fin 2 → P') :
    ∃ (n : ℕ) (a : Fin 2 → P), piMap f a = τ n • w := by
  choose n a ha using fun j => hex (w j)
  refine ⟨n 0 + n 1, fun j => x ^ (n 0 + n 1 - n j) • a j, funext fun j => ?_⟩
  have hj : n j ≤ n 0 + n 1 := by fin_cases j <;> simp
  have key : τ (n 0 + n 1 - n j) * τ (n j) = τ (n 0 + n 1) :=
    calc τ (n 0 + n 1 - n j) * τ (n j) = σ (x ^ (n 0 + n 1 - n j)) * σ (x ^ n j) := by
          rw [hτ, hτ]
      _ = σ (x ^ (n 0 + n 1)) := by rw [← map_mul, ← pow_add, Nat.sub_add_cancel hj]
      _ = τ (n 0 + n 1) := hτ _
  rw [piMap_apply, map_smulₛₗ, ha, hτ, smul_smul, key, Pi.smul_apply]

/-- The cokernel inherits "every element of the target is in the image up to a power". -/
theorem twQuotMap_exists (f : P →ₛₗ[σ] P') (x : B) (τ : ℕ → B') (hτ : ∀ n, σ (x ^ n) = τ n)
    (hex : ∀ z : P', ∃ (n : ℕ) (a : P), f a = τ n • z) (u : B')
    (hN : ∀ i j, σ (N i j) = u * N' i j) (hy : ∀ a, f (y a) = u • y' (f a))
    (z : TwQuot N' y') : ∃ (n : ℕ) (a : TwQuot N y), twQuotMap f u hN hy a = τ n • z := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨n, a, ha⟩ := exists_common f x τ hτ hex w
  exact ⟨n, Submodule.Quotient.mk a, by rw [twQuotMap_mk, ha]; rfl⟩

/-- The cokernel inherits "the kernel is the torsion for the powers of `x`". -/
theorem twQuotMap_eq_zero (f : P →ₛₗ[σ] P') (x : B) (τ : ℕ → B') (hτ : ∀ n, σ (x ^ n) = τ n)
    (hex : ∀ z : P', ∃ (n : ℕ) (a : P), f a = τ n • z)
    (hz : ∀ a : P, f a = 0 → ∃ n : ℕ, x ^ n • a = 0) (u u' : B') (hu : u * u' = 1)
    (hN : ∀ i j, σ (N i j) = u * N' i j) (hy : ∀ a, f (y a) = u • y' (f a))
    (a : TwQuot N y) (ha : twQuotMap f u hN hy a = 0) : ∃ n : ℕ, x ^ n • a = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [twQuotMap_mk, Submodule.Quotient.mk_eq_zero] at ha
  obtain ⟨w, hw⟩ := ha
  obtain ⟨n, w', hw'⟩ := exists_common f x τ hτ hex (u' • w)
  have h1 : piMap f (x ^ n • v - twMap N y w') = 0 := by
    rw [map_sub, map_smulₛₗ, hτ, piMap_twMap f u hN hy, hw', ← hw, map_smul, map_smul,
      smul_comm u, smul_smul u, hu, one_smul, sub_self]
  choose k hk using fun i => hz _ (congrFun h1 i)
  have h2 : x ^ (k 0 + k 1) • (x ^ n • v - twMap N y w') = 0 := by
    funext i
    have hi : k i ≤ k 0 + k 1 := by fin_cases i <;> simp
    rw [Pi.smul_apply, ← Nat.sub_add_cancel hi, pow_add, mul_smul, hk, smul_zero]
    rfl
  refine ⟨k 0 + k 1 + n, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨x ^ (k 0 + k 1) • w', ?_⟩
  rw [smul_sub, sub_eq_zero] at h2
  rw [map_smul, ← h2, smul_smul, ← pow_add]

/-- The cokernel inherits "the image generates". -/
theorem span_twQuotMap {S : Type*} [CommRing S] [Module S P'] [SMul S B'] [IsScalarTower S B' P']
    (f : P →ₛₗ[σ] P') (u : B') (hN : ∀ i j, σ (N i j) = u * N' i j)
    (hy : ∀ a, f (y a) = u • y' (f a)) (hspan : Submodule.span S (Set.range f) = ⊤) :
    Submodule.span S (Set.range (twQuotMap f u hN hy)) = ⊤ := by
  have key : ∀ (i : Fin 2) (n : P'), (Submodule.Quotient.mk (Pi.single i n) : TwQuot N' y') ∈
      Submodule.span S (Set.range (twQuotMap f u hN hy)) := by
    intro i n
    have hn : n ∈ Submodule.span S (Set.range f) := hspan ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨a, rfl⟩ := hn
      exact Submodule.subset_span ⟨Submodule.Quotient.mk (Pi.single i a), by
        rw [twQuotMap_mk, piMap_single]⟩
    | zero =>
      rw [Pi.single_zero, Submodule.Quotient.mk_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [Pi.single_add, Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hx hy
    | smul s x _ hx =>
      rw [Pi.single_smul, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ s hx
  rw [eq_top_iff]
  rintro z -
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hw : w = Pi.single 0 (w 0) + Pi.single 1 (w 1) := by
    funext i
    fin_cases i <;> simp
  rw [hw, Submodule.Quotient.mk_add]
  exact Submodule.add_mem _ (key 0 _) (key 1 _)

end Tw

/-! ### Coordinates: `2 × 2` matrices of polynomials of degree `≤ m` -/

section Coordinates

variable {R : Type*} [CommRing R] (m : ℕ)

/-- The number of coefficients of a `2 × 2` matrix of polynomials of degree `≤ m`:
`4 (m + 1)`. -/
def dim : ℕ := 2 * 2 * (m + 1)

/-- The coordinate of the coefficient of `l ^ k` of the entry `(i, j)`. -/
def idx : (Fin 2 × Fin 2) × Fin (m + 1) ≃ Fin (dim m) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The matrix with coefficients `c`, on the chart `l`:
entry `(i, j)` is `∑ k ≤ m, c (i, j, k) l ^ k`. -/
def mat (c : Fin (dim m) → R) : Matrix (Fin 2) (Fin 2) R[X] :=
  Matrix.of fun i j =>
    ∑ k : Fin (m + 1), Polynomial.C (c (idx m ((i, j), k))) * Polynomial.X ^ (k : ℕ)

/-- The same matrix on the chart `l' = 1 / l`, multiplied by `l' ^ m`:
entry `(i, j)` is `∑ k ≤ m, c (i, j, k) l' ^ (m - k)`. -/
def matInf (c : Fin (dim m) → R) : Matrix (Fin 2) (Fin 2) R[X] :=
  Matrix.of fun i j =>
    ∑ k : Fin (m + 1), Polynomial.C (c (idx m ((i, j), k))) * Polynomial.X ^ (m - (k : ℕ))

/-- The same matrix on the overlap. -/
def matGm (c : Fin (dim m) → R) : Matrix (Fin 2) (Fin 2) R[T;T⁻¹] :=
  Matrix.of fun i j =>
    ∑ k : Fin (m + 1), LaurentPolynomial.C (c (idx m ((i, j), k))) * T ((k : ℕ) : ℤ)

theorem chartZero_mat (c : Fin (dim m) → R) (i j : Fin 2) :
    chartZero R (mat m c i j) = 1 * matGm m c i j := by
  simp only [mat, matGm, Matrix.of_apply, chartZero_apply, map_sum,
    Polynomial.toLaurent_C_mul_X_pow, one_mul]

theorem chartInf_matInf (c : Fin (dim m) → R) (i j : Fin 2) :
    chartInf R (matInf m c i j) = T (-(m : ℤ)) * matGm m c i j := by
  simp only [matInf, matGm, Matrix.of_apply, chartInf_apply, map_sum,
    Polynomial.toLaurent_C_mul_X_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, invert_C, invert_T, mul_left_comm, ← T_add, Nat.cast_sub (Fin.is_le k)]
  congr 2
  ring

theorem coeff_mat (c : Fin (dim m) → R) (i j : Fin 2) (k : Fin (m + 1)) :
    (mat m c i j).coeff k = c (idx m ((i, j), k)) := by
  simp only [mat, Matrix.of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    have hne : ¬ ((k : ℕ) = (b : ℕ)) := fun h => hb (Fin.ext h).symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem natDegree_mat_le (c : Fin (dim m) → R) (i j : Fin 2) : (mat m c i j).natDegree ≤ m := by
  simp only [mat, Matrix.of_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Fin.is_le k)

/-- The coefficients of a matrix of polynomials, up to degree `m`. -/
def coeffs (N : Matrix (Fin 2) (Fin 2) R[X]) : Fin (dim m) → R := fun t =>
  (N ((idx m).symm t).1.1 ((idx m).symm t).1.2).coeff ((idx m).symm t).2

theorem coeffs_mat (c : Fin (dim m) → R) : coeffs m (mat m c) = c := by
  funext t
  rw [coeffs, coeff_mat]
  simp

theorem mat_coeffs (N : Matrix (Fin 2) (Fin 2) R[X]) (hN : ∀ i j, (N i j).natDegree ≤ m) :
    mat m (coeffs m N) = N := by
  ext1 i j
  have h := Polynomial.as_sum_range' (N i j) (m + 1) (Nat.lt_succ_of_le (hN i j))
  rw [← Fin.sum_univ_eq_sum_range (fun k => Polynomial.monomial k ((N i j).coeff k))] at h
  rw [h]
  simp only [mat, Matrix.of_apply, coeffs, Equiv.symm_apply_apply,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- **The coordinates.** `ℂ^M`, `M = 4 (m + 1)`, is the set of `2 × 2` matrices of polynomials
of degree `≤ m`. -/
def matEquiv : (Fin (dim m) → R) ≃
    {N : Matrix (Fin 2) (Fin 2) R[X] // ∀ i j, (N i j).natDegree ≤ m} where
  toFun c := ⟨mat m c, natDegree_mat_le m c⟩
  invFun N := coeffs m N.1
  left_inv c := coeffs_mat m c
  right_inv N := Subtype.ext (mat_coeffs m N.1 N.2)

/-- On the chart at infinity the matrix is the entrywise reflection. -/
theorem matInf_eq_reflect (c : Fin (dim m) → R) :
    matInf m c = (mat m c).map (Polynomial.reflect m) := by
  ext1 i j
  classical
  have hr : ∀ (s : Finset (Fin (m + 1))) (g : Fin (m + 1) → R[X]),
      Polynomial.reflect m (∑ k ∈ s, g k) = ∑ k ∈ s, Polynomial.reflect m (g k) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]
  simp only [matInf, mat, Matrix.of_apply, Matrix.map_apply]
  rw [hr]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (Fin.is_le k)]

theorem mat_map {S : Type*} [CommRing S] (f : R →+* S) (c : Fin (dim m) → R) (i j : Fin 2) :
    (mat m c i j).map f = mat m (f ∘ c) i j := by
  simp [mat, Polynomial.map_sum]

theorem matInf_map {S : Type*} [CommRing S] (f : R →+* S) (c : Fin (dim m) → R) (i j : Fin 2) :
    (matInf m c i j).map f = matInf m (f ∘ c) i j := by
  simp [matInf, Polynomial.map_sum]

theorem mapRingHom_mat {S : Type*} [CommRing S] (f : R →+* S) (c : Fin (dim m) → R)
    (i j : Fin 2) : Polynomial.mapRingHom f (mat m c i j) = 1 * mat m (f ∘ c) i j := by
  rw [one_mul]
  exact mat_map m f c i j

theorem mapRingHom_matInf {S : Type*} [CommRing S] (f : R →+* S) (c : Fin (dim m) → R)
    (i j : Fin 2) : Polynomial.mapRingHom f (matInf m c i j) = 1 * matInf m (f ∘ c) i j := by
  rw [one_mul]
  exact matInf_map m f c i j

end Coordinates

end SpecLocus

namespace LineGluing

open SpecLocus

/-! ### Chart data with an endomorphism, and its twist by a matrix -/

section Twist

variable {R : Type*} [CommRing R]
variable {P₀ P₁ P₀₁ : Type*} [AddCommGroup P₀] [Module R[X] P₀]
  [AddCommGroup P₁] [Module R[X] P₁] [AddCommGroup P₀₁] [Module R[T;T⁻¹] P₀₁]

/-- An endomorphism `Y` of chart data on `ℙ¹_R` "with a pole of order `m` at infinity": an
endomorphism on each chart and on the overlap, with `Y₁ = T ^ (-m) Y₀` on the overlap. This is
the shape of `PencilEnd.exists_normalForms_lmE`. -/
structure SpecEnd (G : LineGluing R P₀ P₁ P₀₁) (m : ℕ) where
  /-- The endomorphism on the chart at `0`. -/
  y₀ : P₀ →ₗ[R[X]] P₀
  /-- The endomorphism on the chart at `∞`. -/
  y₁ : P₁ →ₗ[R[X]] P₁
  /-- The endomorphism on the overlap. -/
  y₀₁ : P₀₁ →ₗ[R[T;T⁻¹]] P₀₁
  res₀_y : ∀ a, G.res₀ (y₀ a) = y₀₁ (G.res₀ a)
  res₁_y : ∀ b, G.res₁ (y₁ b) = (T (-(m : ℤ)) : R[T;T⁻¹]) • y₀₁ (G.res₁ b)

variable {G : LineGluing R P₀ P₁ P₀₁} {m : ℕ}

theorem SpecEnd.res₀_y' (E : G.SpecEnd m) (a : P₀) :
    G.res₀ (E.y₀ a) = (1 : R[T;T⁻¹]) • E.y₀₁ (G.res₀ a) := by
  rw [one_smul, E.res₀_y]

/-- **The `N`-twisted chart data** `F^N`: on each chart and on the overlap the cokernel of
`N ⊗ 1 - 1 ⊗ Y` on `𝒪² ⊗ G`, for the matrix `N` with coefficients `c` (`SpecLocus.mat` on the
chart `l`, `SpecLocus.matInf` on the chart `l'`: `N₁ = l' ^ m N`, as `Y₁ = l' ^ m Y₀`). It is
defined for every `c`: no condition `N² = f`, no cyclicity. -/
def specTwist (G : LineGluing R P₀ P₁ P₀₁) (E : G.SpecEnd m) (c : Fin (dim m) → R) :
    LineGluing R (TwQuot (mat m c) E.y₀) (TwQuot (matInf m c) E.y₁)
      (TwQuot (matGm m c) E.y₀₁) where
  res₀ := twQuotMap G.res₀ 1 (chartZero_mat m c) E.res₀_y'
  res₁ := twQuotMap G.res₁ (T (-(m : ℤ))) (chartInf_matInf m c) E.res₁_y

@[simp] theorem specTwist_res₀_mk (E : G.SpecEnd m) (c : Fin (dim m) → R) (v : Fin 2 → P₀) :
    (G.specTwist E c).res₀ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (piMap G.res₀ v) := rfl

@[simp] theorem specTwist_res₁_mk (E : G.SpecEnd m) (c : Fin (dim m) → R) (v : Fin 2 → P₁) :
    (G.specTwist E c).res₁ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (piMap G.res₁ v) := rfl

/-- The twisted chart data are quasi-coherent if `G` is. -/
theorem specTwist_isLocalizing (hG : G.IsLocalizing) (E : G.SpecEnd m) (c : Fin (dim m) → R) :
    (G.specTwist E c).IsLocalizing := by
  have h₀ : ∀ n : ℕ, chartZero R (Polynomial.X ^ n) = T (n : ℤ) := fun n => by
    rw [chartZero_apply, toLaurent_X_pow]
  have h₁ : ∀ n : ℕ, chartInf R (Polynomial.X ^ n) = T (-(n : ℤ)) := fun n => by
    rw [chartInf_apply, toLaurent_X_pow, invert_T]
  exact
    { exists_res₀ := twQuotMap_exists G.res₀ Polynomial.X (fun n => T (n : ℤ)) h₀
        hG.exists_res₀ 1 (chartZero_mat m c) E.res₀_y'
      eq_zero₀ := twQuotMap_eq_zero G.res₀ Polynomial.X (fun n => T (n : ℤ)) h₀
        hG.exists_res₀ hG.eq_zero₀ 1 1 (mul_one 1) (chartZero_mat m c) E.res₀_y'
      exists_res₁ := twQuotMap_exists G.res₁ Polynomial.X (fun n => T (-(n : ℤ))) h₁
        hG.exists_res₁ (T (-(m : ℤ))) (chartInf_matInf m c) E.res₁_y
      eq_zero₁ := twQuotMap_eq_zero G.res₁ Polynomial.X (fun n => T (-(n : ℤ))) h₁
        hG.exists_res₁ hG.eq_zero₁ (T (-(m : ℤ))) (T (m : ℤ))
        (by rw [← T_add, neg_add_cancel, T_zero]) (chartInf_matInf m c) E.res₁_y }

/-- The part of `IsLocalizing` that the finiteness of `H¹` uses: every section over the overlap
is a section over either chart up to a power of the coordinate. -/
structure IsSpanning (G : LineGluing R P₀ P₁ P₀₁) : Prop where
  exists_res₀ : ∀ z : P₀₁, ∃ (n : ℕ) (a : P₀), G.res₀ a = (T (n : ℤ) : R[T;T⁻¹]) • z
  exists_res₁ : ∀ z : P₀₁, ∃ (n : ℕ) (b : P₁), G.res₁ b = (T (-(n : ℤ)) : R[T;T⁻¹]) • z

theorem IsLocalizing.isSpanning (hG : G.IsLocalizing) : G.IsSpanning :=
  ⟨hG.exists_res₀, hG.exists_res₁⟩

theorem IsSpanning.twist (hG : G.IsSpanning) (d : ℤ) : (G.twist d).IsSpanning where
  exists_res₀ := hG.exists_res₀
  exists_res₁ z := by
    obtain ⟨n, b, hb⟩ := hG.exists_res₁ ((T (-d) : R[T;T⁻¹]) • z)
    refine ⟨n, b, ?_⟩
    rw [twist_res₁_apply, hb, smul_smul, smul_smul, ← T_add, ← T_add]
    congr 2
    ring

/-- The twisted chart data are generated on the overlap by either chart if `G` is. -/
theorem specTwist_isSpanning (hG : G.IsSpanning) (E : G.SpecEnd m) (c : Fin (dim m) → R) :
    (G.specTwist E c).IsSpanning where
  exists_res₀ := twQuotMap_exists G.res₀ Polynomial.X (fun n => T (n : ℤ))
    (fun n => by rw [chartZero_apply, toLaurent_X_pow]) hG.exists_res₀ 1 (chartZero_mat m c)
    E.res₀_y'
  exists_res₁ := twQuotMap_exists G.res₁ Polynomial.X (fun n => T (-(n : ℤ)))
    (fun n => by rw [chartInf_apply, toLaurent_X_pow, invert_T]) hG.exists_res₁ (T (-(m : ℤ)))
    (chartInf_matInf m c) E.res₁_y

variable [Module R P₀] [IsScalarTower R R[X] P₀] [Module R P₁] [IsScalarTower R R[X] P₁]
  [Module R P₀₁] [IsScalarTower R R[T;T⁻¹] P₀₁]

/-- `H¹` is a finite `R`-module as soon as the overlap is generated by either chart and the
module on the chart at `0` is finite (`finite_H1_of_span`). -/
theorem IsSpanning.finite_H1 (hG : G.IsSpanning) [Module.Finite R[X] P₀] :
    Module.Finite R G.H1 := by
  obtain ⟨s, hs⟩ := (Module.finite_def (R := R[X]) (M := P₀)).1 inferInstance
  exact G.finite_H1_of_span hG.exists_res₀ s hs fun a _ => hG.exists_res₁ _

/-- **The relative `H¹` of every twist of `F^N` is a finite `R`-module**, if the overlap of `G`
is generated by either chart and the module of `G` on the chart at `0` is finite. -/
theorem finite_H1_specTwist (hG : G.IsSpanning) [Module.Finite R[X] P₀] (E : G.SpecEnd m)
    (c : Fin (dim m) → R) (d : ℤ) : Module.Finite R ((G.specTwist E c).twist d).H1 :=
  ((specTwist_isSpanning hG E c).twist d).finite_H1

/-- **The support of the relative `H¹` of `F^N(d)` is closed in `Spec R`.** -/
theorem isClosed_support_H1_specTwist (hG : G.IsSpanning) [Module.Finite R[X] P₀]
    (E : G.SpecEnd m) (c : Fin (dim m) → R) (d : ℤ) :
    IsClosed (Module.support R ((G.specTwist E c).twist d).H1) :=
  have := finite_H1_specTwist hG E c d
  Module.isClosed_support

end Twist

/-! ### Base change of the twisted chart data -/

section BaseChange

universe v₀₁ w₀₁ w

variable {R : Type*} {S : Type w} [CommRing R] [CommRing S] [Algebra R S]
variable {M₀ M₁ : Type*} {M₀₁ : Type v₀₁} [AddCommGroup M₀] [Module R[X] M₀]
  [AddCommGroup M₁] [Module R[X] M₁] [AddCommGroup M₀₁] [Module R[T;T⁻¹] M₀₁]
  [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [Module R M₀₁] [IsScalarTower R R[T;T⁻¹] M₀₁]
variable {N₀ N₁ : Type*} {N₀₁ : Type w₀₁} [AddCommGroup N₀] [Module S[X] N₀]
  [AddCommGroup N₁] [Module S[X] N₁] [AddCommGroup N₀₁] [Module S[T;T⁻¹] N₀₁]
  [Module S N₀] [IsScalarTower S S[X] N₀] [Module S N₁] [IsScalarTower S S[X] N₁]
  [Module S N₀₁] [IsScalarTower S S[T;T⁻¹] N₀₁]
  [Module R N₀₁] [IsScalarTower R S N₀₁]
variable {G : LineGluing R M₀ M₁ M₀₁} {G' : LineGluing S N₀ N₁ N₀₁} {m : ℕ}

namespace BaseChange

/-- A base change of chart data that respects the endomorphisms: the maps on the charts are
semilinear over `R[l] → S[l]` and all three commute with `Y`. -/
structure EndCompat (bc : G.BaseChange G') (E : G.SpecEnd m) (E' : G'.SpecEnd m) : Prop where
  map_smul₀ : ∀ (p : R[X]) (a : M₀), bc.φ₀ (p • a) = p.map (algebraMap R S) • bc.φ₀ a
  map_smul₁ : ∀ (p : R[X]) (b : M₁), bc.φ₁ (p • b) = p.map (algebraMap R S) • bc.φ₁ b
  map_y₀ : ∀ a, bc.φ₀ (E.y₀ a) = E'.y₀ (bc.φ₀ a)
  map_y₁ : ∀ b, bc.φ₁ (E.y₁ b) = E'.y₁ (bc.φ₁ b)
  map_y₀₁ : ∀ z, bc.φ₀₁ (E.y₀₁ z) = E'.y₀₁ (bc.φ₀₁ z)

variable {bc : G.BaseChange G'} {E : G.SpecEnd m} {E' : G'.SpecEnd m}

/-- The map on the chart at `0`, as a semilinear map. -/
def EndCompat.semi₀ (h : bc.EndCompat E E') :
    M₀ →ₛₗ[Polynomial.mapRingHom (algebraMap R S)] N₀ where
  toFun := bc.φ₀
  map_add' := map_add _
  map_smul' := h.map_smul₀

/-- The map on the chart at `∞`, as a semilinear map. -/
def EndCompat.semi₁ (h : bc.EndCompat E E') :
    M₁ →ₛₗ[Polynomial.mapRingHom (algebraMap R S)] N₁ where
  toFun := bc.φ₁
  map_add' := map_add _
  map_smul' := h.map_smul₁

omit [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [IsScalarTower R R[T;T⁻¹] M₀₁] [IsScalarTower S S[X] N₀] [IsScalarTower S S[X] N₁]
  [IsScalarTower S S[T;T⁻¹] N₀₁] in
theorem EndCompat.semi₀_y (h : bc.EndCompat E E') (a : M₀) :
    h.semi₀ (E.y₀ a) = (1 : S[X]) • E'.y₀ (h.semi₀ a) := by
  rw [one_smul]
  exact h.map_y₀ a

omit [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [IsScalarTower R R[T;T⁻¹] M₀₁] [IsScalarTower S S[X] N₀] [IsScalarTower S S[X] N₁]
  [IsScalarTower S S[T;T⁻¹] N₀₁] in
theorem EndCompat.semi₁_y (h : bc.EndCompat E E') (b : M₁) :
    h.semi₁ (E.y₁ b) = (1 : S[X]) • E'.y₁ (h.semi₁ b) := by
  rw [one_smul]
  exact h.map_y₁ b

omit [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [IsScalarTower S S[X] N₀] [IsScalarTower S S[X] N₁] in
theorem map_matGm_smul (bc : G.BaseChange G') (c : Fin (dim m) → R) (i j : Fin 2) (z : M₀₁) :
    bc.φ₀₁ (matGm m c i j • z) = matGm m (algebraMap R S ∘ c) i j • bc.φ₀₁ z := by
  simp only [matGm, Matrix.of_apply, Finset.sum_smul, map_sum, mul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LaurentPolynomial.C_eq_algebraMap, algebraMap_smul, map_smul, bc.map_T_smul,
    LaurentPolynomial.C_eq_algebraMap, algebraMap_smul, Function.comp_apply, algebraMap_smul]

omit [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [IsScalarTower S S[X] N₀] [IsScalarTower S S[X] N₁] in
theorem EndCompat.compLeft_twMap (h : bc.EndCompat E E') (c : Fin (dim m) → R)
    (v : Fin 2 → M₀₁) :
    bc.φ₀₁.compLeft (Fin 2) (twMap (matGm m c) E.y₀₁ v) =
      twMap (matGm m (algebraMap R S ∘ c)) E'.y₀₁ (bc.φ₀₁.compLeft (Fin 2) v) := by
  funext i
  simp only [LinearMap.compLeft_apply, Function.comp_apply, twMap_apply, map_sub, map_sum,
    h.map_y₀₁, map_matGm_smul]

variable (bc) in
/-- The map on the overlap of the twisted chart data. -/
def twφ₀₁ (h : bc.EndCompat E E') (c : Fin (dim m) → R)
    [Module R (TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁)]
    [IsScalarTower R S (TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁)] :
    TwQuot (matGm m c) E.y₀₁ →ₗ[R] TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁ :=
  ((Submodule.Quotient.restrictScalarsEquiv S
      (LinearMap.range (twMap (matGm m (algebraMap R S ∘ c)) E'.y₀₁))).toLinearMap.restrictScalars
        R) ∘ₗ
    quotientMap (bc.φ₀₁.compLeft (Fin 2))
      ((LinearMap.range (twMap (matGm m c) E.y₀₁)).restrictScalars R)
      ((LinearMap.range (twMap (matGm m (algebraMap R S ∘ c)) E'.y₀₁)).restrictScalars S)
      (by
        rintro _ ⟨v, rfl⟩
        exact ⟨_, (h.compLeft_twMap c v).symm⟩) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R
      (LinearMap.range (twMap (matGm m c) E.y₀₁))).symm.toLinearMap

omit [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [IsScalarTower S S[X] N₀] [IsScalarTower S S[X] N₁] in
theorem twφ₀₁_mk (h : bc.EndCompat E E') (c : Fin (dim m) → R)
    [Module R (TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁)]
    [IsScalarTower R S (TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁)] (v : Fin 2 → M₀₁) :
    bc.twφ₀₁ h c (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (bc.φ₀₁.compLeft (Fin 2) v) := rfl

omit [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [IsScalarTower S S[X] N₀] [IsScalarTower S S[X] N₁] in
theorem isBaseChange_twφ₀₁ (h : bc.EndCompat E E') (c : Fin (dim m) → R)
    [Module R (TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁)]
    [IsScalarTower R S (TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁)] :
    IsBaseChange S (bc.twφ₀₁ h c) := by
  have hf : IsBaseChange S (bc.φ₀₁.compLeft (Fin 2)) :=
    IsBaseChange.finitePow (Fin 2) bc.isBaseChange
  have h1 := isBaseChange_quotientMap hf
    ((LinearMap.range (twMap (matGm m c) E.y₀₁)).restrictScalars R)
    ((LinearMap.range (twMap (matGm m (algebraMap R S ∘ c)) E'.y₀₁)).restrictScalars S)
    (by
      rintro _ ⟨v, rfl⟩
      exact ⟨_, (h.compLeft_twMap c v).symm⟩)
    (by
      rintro _ ⟨w, rfl⟩
      refine hf.inductionOn w (motive := fun w =>
        twMap (matGm m (algebraMap R S ∘ c)) E'.y₀₁ w ∈
          Submodule.span S (bc.φ₀₁.compLeft (Fin 2) ''
            ((LinearMap.range (twMap (matGm m c) E.y₀₁)).restrictScalars R))) ?_ ?_ ?_
      · intro v
        rw [← h.compLeft_twMap c v]
        exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, rfl⟩
      · intro s w hw
        rw [← algebraMap_smul S[T;T⁻¹] s w, map_smul, algebraMap_smul]
        exact Submodule.smul_mem _ s hw
      · intro w w' hw hw'
        rw [map_add]
        exact Submodule.add_mem _ hw hw')
  have h2 := IsBaseChange.comp (IsBaseChange.ofEquiv (Submodule.Quotient.restrictScalarsEquiv R
      (LinearMap.range (twMap (matGm m c) E.y₀₁))).symm) h1
  exact IsBaseChange.comp h2 (IsBaseChange.ofEquiv (Submodule.Quotient.restrictScalarsEquiv S
      (LinearMap.range (twMap (matGm m (algebraMap R S ∘ c)) E'.y₀₁))))

/-- **The twisted chart data commute with base change**: if `G'` is a base change of `G`
respecting the endomorphisms, `F'^{N'}` is a base change of `F^N`, for `N'` the image of `N`.
(Cokernels commute with base change.) -/
def EndCompat.specTwist (h : bc.EndCompat E E') (c : Fin (dim m) → R)
    [Module R (TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁)]
    [IsScalarTower R S (TwQuot (matGm m (algebraMap R S ∘ c)) E'.y₀₁)] :
    (G.specTwist E c).BaseChange (G'.specTwist E' (algebraMap R S ∘ c)) where
  φ₀ := (twQuotMap h.semi₀ 1 (mapRingHom_mat m _ c) h.semi₀_y).toAddMonoidHom
  φ₁ := (twQuotMap h.semi₁ 1 (mapRingHom_matInf m _ c) h.semi₁_y).toAddMonoidHom
  φ₀₁ := bc.twφ₀₁ h c
  res₀_comm a := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact congrArg Submodule.Quotient.mk (funext fun i => bc.res₀_comm (v i))
  res₁_comm b := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact congrArg Submodule.Quotient.mk (funext fun i => bc.res₁_comm (v i))
  map_T_smul d z := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact congrArg Submodule.Quotient.mk (funext fun i => bc.map_T_smul d (v i))
  span₀ := span_twQuotMap h.semi₀ 1 (mapRingHom_mat m _ c) h.semi₀_y bc.span₀
  span₁ := span_twQuotMap h.semi₁ 1 (mapRingHom_matInf m _ c) h.semi₁_y bc.span₁
  isBaseChange := isBaseChange_twφ₀₁ h c

end BaseChange

end BaseChange

/-! ### The fibre at a point: where `H¹` of the twisted data is not zero -/

section Fibre

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module R[X] M₀]
  [AddCommGroup M₁] [Module R[X] M₁] [AddCommGroup M₀₁] [Module R[T;T⁻¹] M₀₁]
  [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [Module R M₀₁] [IsScalarTower R R[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module K[X] N₀]
  [AddCommGroup N₁] [Module K[X] N₁] [AddCommGroup N₀₁] [Module K[T;T⁻¹] N₀₁]
  [Module K N₀] [IsScalarTower K K[X] N₀] [Module K N₁] [IsScalarTower K K[X] N₁]
  [Module K N₀₁] [IsScalarTower K K[T;T⁻¹] N₀₁]
  [Module R N₀₁] [IsScalarTower R K N₀₁]

/-- **The locus, pointwise.** `G` chart data over `R` with an endomorphism, quasi-coherent, with
a finite module on the chart at `0`; `K` a field over `R` (a `K`-point `x` of `Spec R`), `G'`
the fibre of `G` at `x` with its endomorphism; `c` the coefficients of a matrix `N` over `R`.
Then `H¹` of the twist by `𝒪(d)` of the `N(x)`-twisted fibre is not zero if and only if `x` is in
the support of the finite `R`-module `H¹(F^N(d))`, a closed subset of `Spec R`
(`isClosed_support_H1_specTwist`). -/
theorem BaseChange.EndCompat.nontrivial_H1_specTwist_iff {G : LineGluing R M₀ M₁ M₀₁}
    {G' : LineGluing K N₀ N₁ N₀₁} {m : ℕ} {bc : G.BaseChange G'} {E : G.SpecEnd m}
    {E' : G'.SpecEnd m} (h : bc.EndCompat E E') (hG : G.IsSpanning) [Module.Finite R[X] M₀]
    (c : Fin (dim m) → R) (d : ℤ) :
    Nontrivial ((G'.specTwist E' (algebraMap R K ∘ c)).twist d).H1 ↔
      (⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Module.support R ((G.specTwist E c).twist d).H1 := by
  let : Module R (TwQuot (matGm m (algebraMap R K ∘ c)) E'.y₀₁) :=
    Module.compHom _ (algebraMap R K)
  have : IsScalarTower R K (TwQuot (matGm m (algebraMap R K ∘ c)) E'.y₀₁) :=
    IsScalarTower.of_compHom R K _
  have := finite_H1_specTwist hG E c d
  exact ((h.specTwist c).twist d).nontrivial_H1_iff

end Fibre

end LineGluing

end AbelianPetri.Spectral
