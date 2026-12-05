/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Nilpotent.Defs
import AbelianPetri.Spectral.LineCharts

/-!
# The double cover `y² = f(l)` of the projective line, by charts

For `m : ℕ` and `f : k[X]` with `deg f ≤ 2m` (repeated roots and `deg f < 2m` allowed), the curve
`Σ = Σ_{m,f} = Spec (𝒪 ⊕ 𝒪(-m) y)`, `y² = f`, over the projective line. It is realised by its
two affine charts and their overlap, in the vocabulary of `Spectral/LineCharts.lean`; no glued
scheme is constructed (see "Not proved here").

## The realisation

* `Chart₀ f = k[l][y]/(y² - f)`, `Chart₁ m f = k[l'][y']/(y'² - l'^{2m} f(1/l'))` (the
  polynomial is `f.reflect (2 * m)`), `Overlap f = k[T, T⁻¹][y]/(y² - f(T))`; all three are
  Mathlib's `QuadraticAlgebra _ _ 0`, so each is free of rank two over its base, with basis
  `1, y` (`QuadraticAlgebra.basis`, `QuadraticAlgebra.finrank_eq_two`).
* `toOverlap₀ f` (`l ↦ T`, `y ↦ y`) and `toOverlap₁ m hf` (`l' ↦ T⁻¹`, `y' ↦ T⁻ᵐ y`): ring
  homomorphisms, injective, and localisations away from `l`, resp. `l'`
  (`isLocalization_away₀`, `isLocalization_away₁`).
* `structureGluing m hf : LineGluing k (Chart₀ f) (Chart₁ m f) (Overlap f)`: `π_* 𝒪_Σ` as a
  sheaf on the line; `structureGluing_isLocalizing`.
* `tau`: the involution `y ↦ -y` of `R[y]/(y² - a)`, an `R`-algebra automorphism;
  `tau_tau`, `tau_omega`, `tau_eq_self_iff` (the invariants are `R`), and it commutes with the
  restrictions (`toOverlap₀_tau`, `toOverlap₁_tau`).

## Reduced, integral

* `isReduced`: `R[y]/(y² - a)` is reduced for `R` a domain, `2 ≠ 0`, `a ≠ 0`;
  `isReduced_chart₀`, `isReduced_chart₁`.
* `isDomain_iff`: for `R` an integrally closed domain, `R[y]/(y² - a)` is a domain if and only
  if `a` is not a square; `isDomain_chart₀_iff`, `isDomain_chart₁_iff` (both charts are domains
  if and only if `f` is not a square; `isSquare_reflect_iff`).

## Sheaves on `Σ`

* `moduleOfEnd Y hY`: an `R`-module with `Y² = a` is a module over `R[y]/(y² - a)`;
  `omegaEnd`, `omegaEnd_comp_self`, `smul_eq_re_add_im`, `omegaEnd_moduleOfEnd`: the converse,
  and the two constructions are inverse to each other.
* `nonempty_linearEquiv_of_cyclic`: with a cyclic vector (the conclusion of
  `exists_cyclic_equiv` of `Spectral/CyclicVector.lean`) the module is free of rank one over
  `R[y]/(y² - a)`.
* `SheafData m f G`: a sheaf `G` on the line with `Y : G → G(m)`, `Y² = f`, by charts;
  `SheafData.res₀_smul`, `SheafData.res₁_smul`: the restrictions are then semilinear along
  `toOverlap₀`, `toOverlap₁`, i.e. the datum is a sheaf of modules over `π_* 𝒪_Σ`;
  `SheafData.twist` (the twist by `π^* 𝒪(d)`); `structureSheafData`.
  The global sections on `Σ` of such a sheaf are `G.sections`, and those of its twist by
  `π^* 𝒪(-1)` are `(G.twist (-1)).sections`.

## Cohomology of `𝒪_Σ`

* `sectionsEquiv`, `H1Equiv`: `π_* 𝒪_Σ = 𝒪 ⊕ 𝒪(-m)` on sections and on `H¹`;
* `finrank_sections : h⁰(𝒪_Σ) = 1 + (1 - m).toNat` (`= 1` for `m ≥ 1`:
  `finrank_sections_of_pos`), `finrank_H1 : h¹(𝒪_Σ) = m - 1`,
  `chi_structureGluing : χ(𝒪_Σ) = 2 - m`.

## Not proved here

* `Σ` is not constructed as a scheme: no glued scheme, no morphism `π` to a scheme `ℙ¹`, hence
  no statement "`π` is finite locally free of rank two", "`Σ` is proper over `k`" or
  "`dim Σ = 1`" in the language of schemes. What is proved instead: the chart rings are free of
  rank two over `k[l]`, `k[l']`, they glue along localisations, and the Čech cohomology of the
  two charts is finite-dimensional with `χ = 2 - m`.
* The cohomology is the Čech cohomology of the cover by the two charts, by definition; no
  comparison with the project's `chi` of a sheaf on a scheme.
* "`Σ` integral" is proved as: both charts are domains. That the overlap ring is a domain (it is
  a localisation of one) is not stated.
* The reducedness statements need `2 ≠ 0` in `k`; in characteristic two they are false in
  general.
* The dictionary is chartwise: no equivalence of categories between quasi-coherent sheaves on a
  scheme `Σ` and pairs `(F, Y)`; no statement on `X × Σ`.
-/

noncomputable section

namespace AbelianPetri.Spectral.DoubleCover

open Polynomial LaurentPolynomial Module QuadraticAlgebra

/-! ### The algebra `R[y]/(y² - a)` -/

section Quadratic

variable {R : Type*} [CommRing R] {a : R}

theorem sq_eq (z : QuadraticAlgebra R a 0) :
    z ^ 2 = ⟨z.re ^ 2 + a * z.im ^ 2, 2 * z.re * z.im⟩ := by
  ext <;> simp [pow_two] <;> ring

/-- `R[y]/(y² - a)` is reduced when `R` is a domain in which `2 ≠ 0` and `a ≠ 0`. -/
theorem isReduced [IsDomain R] (h2 : (2 : R) ≠ 0) (ha : a ≠ 0) :
    IsReduced (QuadraticAlgebra R a 0) := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro z hz
  rw [sq_eq, QuadraticAlgebra.ext_iff] at hz
  obtain ⟨h1, h3⟩ := hz
  simp only [re_zero, im_zero] at h1 h3
  rcases mul_eq_zero.1 h3 with h | h
  · have hre : z.re = 0 := (mul_eq_zero.1 h).resolve_left h2
    rw [hre, zero_pow two_ne_zero, zero_add] at h1
    have him : z.im = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_left ha)
    exact QuadraticAlgebra.ext hre him
  · rw [h, zero_pow two_ne_zero, mul_zero, add_zero] at h1
    exact QuadraticAlgebra.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) h

theorem norm_eq_zero_iff [IsDomain R] [IsIntegrallyClosed R] (ha : ¬ IsSquare a)
    (z : QuadraticAlgebra R a 0) : QuadraticAlgebra.norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [norm_def] at h
    have h1 : z.re ^ 2 = a * z.im ^ 2 := by linear_combination h
    by_cases him : z.im = 0
    · rw [him, zero_pow two_ne_zero, mul_zero] at h1
      exact QuadraticAlgebra.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) him
    · exfalso
      have hdvd : z.im ^ 2 ∣ z.re ^ 2 := ⟨a, by rw [h1]; ring⟩
      obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 hdvd
      apply ha
      refine ⟨c, ?_⟩
      have h2 : z.im ^ 2 * a = z.im ^ 2 * (c * c) := by rw [hc] at h1; linear_combination -h1
      exact mul_left_cancel₀ (pow_ne_zero 2 him) h2
  · rintro rfl
    exact QuadraticAlgebra.norm_zero

/-- `R[y]/(y² - a)` is a domain if and only if `a` is not a square, for `R` an integrally
closed domain. -/
theorem isDomain_iff [IsDomain R] [IsIntegrallyClosed R] :
    IsDomain (QuadraticAlgebra R a 0) ↔ ¬ IsSquare a := by
  constructor
  · rintro h ⟨c, hc⟩
    have h0 : (⟨c, 1⟩ : QuadraticAlgebra R a 0) * ⟨-c, 1⟩ = 0 := by
      ext <;> simp [hc]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact one_ne_zero (congrArg QuadraticAlgebra.im h1)
    · exact one_ne_zero (congrArg QuadraticAlgebra.im h1)
  · intro ha
    have : NoZeroDivisors (QuadraticAlgebra R a 0) := ⟨fun {x y} h => by
      have h1 : QuadraticAlgebra.norm x * QuadraticAlgebra.norm y = 0 := by
        rw [← map_mul, h, QuadraticAlgebra.norm_zero]
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl ((norm_eq_zero_iff ha x).1 h2)
      · exact Or.inr ((norm_eq_zero_iff ha y).1 h2)⟩
    exact NoZeroDivisors.to_isDomain _

/-- The involution `y ↦ -y`, as an automorphism of the `R`-algebra. -/
def tau : QuadraticAlgebra R a 0 ≃ₐ[R] QuadraticAlgebra R a 0 where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z w := QuadraticAlgebra.ext (by simp) (by simp; ring)
  map_add' z w := QuadraticAlgebra.ext (by simp) (by simp; ring)
  commutes' r := by ext <;> simp

@[simp] theorem tau_re (z : QuadraticAlgebra R a 0) : (tau z).re = z.re := rfl

@[simp] theorem tau_im (z : QuadraticAlgebra R a 0) : (tau z).im = -z.im := rfl

theorem tau_tau (z : QuadraticAlgebra R a 0) : tau (tau z) = z := by ext <;> simp

theorem tau_omega : tau (ω : QuadraticAlgebra R a 0) = -ω := by ext <;> simp

theorem tau_eq_star (z : QuadraticAlgebra R a 0) : tau z = star z := by ext <;> simp

/-- The invariants of the involution are the base ring, when `2` is not a zero divisor. -/
theorem tau_eq_self_iff (h2 : ∀ r : R, 2 * r = 0 → r = 0) (z : QuadraticAlgebra R a 0) :
    tau z = z ↔ ∃ r : R, algebraMap R _ r = z := by
  constructor
  · intro h
    have him : z.im = 0 := h2 _ (by
      have := congrArg QuadraticAlgebra.im h
      rw [tau_im] at this
      linear_combination -this)
    exact ⟨z.re, QuadraticAlgebra.ext rfl him.symm⟩
  · rintro ⟨r, rfl⟩
    ext <;> simp

end Quadratic

/-! ### Modules over `R[y]/(y² - a)` are modules with an endomorphism of square `a` -/

section Dictionary

variable {R : Type*} [CommRing R] {a : R} {M : Type*} [AddCommGroup M] [Module R M]

/-- An `R`-module with an endomorphism `Y` with `Y² = a` is a module over `R[y]/(y² - a)`,
with `y` acting as `Y`. Not an instance: use it with `letI`. -/
abbrev moduleOfEnd (Y : M →ₗ[R] M) (hY : Y ∘ₗ Y = a • LinearMap.id) :
    Module (QuadraticAlgebra R a 0) M :=
  Module.compHom M ((QuadraticAlgebra.lift (A := Module.End R M) ⟨Y, by
    rw [zero_smul, add_zero]; exact hY⟩ : QuadraticAlgebra R a 0 →ₐ[R] Module.End R M) :
      QuadraticAlgebra R a 0 →+* Module.End R M)

theorem moduleOfEnd_smul (Y : M →ₗ[R] M) (hY : Y ∘ₗ Y = a • LinearMap.id)
    (z : QuadraticAlgebra R a 0) (x : M) :
    letI := moduleOfEnd Y hY
    z • x = z.re • x + z.im • Y x := rfl

theorem isScalarTower_moduleOfEnd (Y : M →ₗ[R] M) (hY : Y ∘ₗ Y = a • LinearMap.id) :
    letI := moduleOfEnd Y hY
    IsScalarTower R (QuadraticAlgebra R a 0) M := by
  let _ := moduleOfEnd Y hY
  refine ⟨fun r z x => ?_⟩
  rw [moduleOfEnd_smul, moduleOfEnd_smul, re_smul, im_smul, smul_add, smul_smul, smul_smul,
    smul_eq_mul, smul_eq_mul]

section Converse

variable (a) (N : Type*) [AddCommGroup N] [Module R N] [Module (QuadraticAlgebra R a 0) N]
  [IsScalarTower R (QuadraticAlgebra R a 0) N]

/-- The action of `y` on a module over `R[y]/(y² - a)`, as an `R`-linear endomorphism. -/
def omegaEnd : N →ₗ[R] N where
  toFun x := (ω : QuadraticAlgebra R a 0) • x
  map_add' := smul_add _
  map_smul' r x := by
    rw [RingHom.id_apply, ← algebraMap_smul (QuadraticAlgebra R a 0) r x,
      ← algebraMap_smul (QuadraticAlgebra R a 0) r ((ω : QuadraticAlgebra R a 0) • x),
      smul_smul, smul_smul, mul_comm]

@[simp] theorem omegaEnd_apply (x : N) : omegaEnd a N x = (ω : QuadraticAlgebra R a 0) • x := rfl

theorem omegaEnd_comp_self : omegaEnd a N ∘ₗ omegaEnd a N = a • LinearMap.id := by
  ext x
  rw [LinearMap.comp_apply, omegaEnd_apply, omegaEnd_apply, smul_smul, omega_mul_omega_eq_mk,
    LinearMap.smul_apply, LinearMap.id_apply, ← algebraMap_smul (QuadraticAlgebra R a 0) a x]
  rfl

/-- The action of `R[y]/(y² - a)` is determined by the `R`-module and the action of `y`. -/
theorem smul_eq_re_add_im (z : QuadraticAlgebra R a 0) (x : N) :
    z • x = z.re • x + z.im • omegaEnd a N x := by
  conv_lhs => rw [← re_smul_add_im_smul z]
  rw [add_smul, smul_assoc, smul_assoc, one_smul, omegaEnd_apply]

end Converse

theorem omegaEnd_moduleOfEnd (Y : M →ₗ[R] M) (hY : Y ∘ₗ Y = a • LinearMap.id) :
    letI := moduleOfEnd Y hY
    haveI := isScalarTower_moduleOfEnd Y hY
    omegaEnd a M = Y := by
  let _ := moduleOfEnd Y hY
  have := isScalarTower_moduleOfEnd Y hY
  ext x
  rw [omegaEnd_apply, moduleOfEnd_smul, re_omega, im_omega, zero_smul, zero_add, one_smul]

/-- A module with `Y² = a` that has a cyclic vector (`(v, Y v)` is a basis: this is the form of
`AbelianPetri.Spectral.exists_cyclic_equiv`) is free of rank one over `R[y]/(y² - a)`. -/
theorem nonempty_linearEquiv_of_cyclic (Y : M →ₗ[R] M) (hY : Y ∘ₗ Y = a • LinearMap.id)
    (Φ : (R × R) ≃ₗ[R] M) (hΦ : ∀ x : R × R, Y (Φ x) = Φ (a * x.2, x.1)) :
    letI := moduleOfEnd Y hY
    Nonempty (QuadraticAlgebra R a 0 ≃ₗ[QuadraticAlgebra R a 0] M) := by
  let _ := moduleOfEnd Y hY
  refine ⟨{ toFun := fun z => Φ (z.re, z.im)
            map_add' := fun z w => by rw [← map_add]; rfl
            map_smul' := fun w z => ?_
            invFun := fun x => ⟨(Φ.symm x).1, (Φ.symm x).2⟩
            left_inv := fun z => by simp
            right_inv := fun x => by simp }⟩
  rw [RingHom.id_apply, moduleOfEnd_smul, hΦ, ← map_smul, ← map_smul, ← map_add]
  congr 1
  exact Prod.ext (by simp; ring) (by simp)

end Dictionary

/-! ### The two charts of the double cover `y² = f(l)` of the line -/

section Charts

variable {k : Type*} [Field k] (m : ℕ) (f : k[X])

/-- The chart over `l ≠ ∞`: `k[l][y]/(y² - f(l))`. -/
abbrev Chart₀ : Type _ := QuadraticAlgebra k[X] f 0

/-- The chart over `l ≠ 0`: `k[l'][y']/(y'² - l'^{2m} f(1/l'))`. -/
abbrev Chart₁ : Type _ := QuadraticAlgebra k[X] (f.reflect (2 * m)) 0

/-- The overlap: `k[T, T⁻¹][y]/(y² - f(T))`. -/
abbrev Overlap : Type _ := QuadraticAlgebra k[T;T⁻¹] (toLaurent f) 0

variable {f} in
theorem invert_toLaurent_reflect {N : ℕ} (hf : f.natDegree ≤ N) :
    invert (toLaurent (f.reflect N)) = T (-(N : ℤ)) * toLaurent f := by
  ext j
  rw [invert_apply, coeff_T_mul]
  by_cases hj : 0 < j
  · rw [coeff_toLaurent_neg _ (by lia)]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - -(N : ℤ) by lia)
    rw [hn, coeff_toLaurent_natCast, coeff_eq_zero_of_natDegree_lt (by lia)]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by lia)
    rw [hn, coeff_toLaurent_natCast, coeff_reflect]
    by_cases hnN : n ≤ N
    · rw [revAt_le hnN, ← coeff_toLaurent_natCast]
      congr 1
      lia
    · have h1 : revAt N n = n := by
        change (if n ≤ N then N - n else n) = n
        rw [ite_eq_right_iff]
        exact fun h => absurd h hnN
      rw [h1, coeff_eq_zero_of_natDegree_lt (by lia), coeff_toLaurent_neg _ (by lia)]

/-- The restriction from the chart at `0` to the overlap: `l ↦ T`, `y ↦ y`. -/
def toOverlap₀ : Chart₀ f →+* Overlap f where
  toFun z := ⟨toLaurent z.re, toLaurent z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem toOverlap₀_re (z : Chart₀ f) : (toOverlap₀ f z).re = toLaurent z.re := rfl

@[simp] theorem toOverlap₀_im (z : Chart₀ f) : (toOverlap₀ f z).im = toLaurent z.im := rfl

variable {f}

/-- The restriction from the chart at `∞` to the overlap: `l' ↦ T⁻¹`, `y' ↦ T⁻ᵐ y`. It needs
`deg f ≤ 2m`. -/
def toOverlap₁ (hf : f.natDegree ≤ 2 * m) : Chart₁ m f →+* Overlap f where
  toFun z := ⟨invert (toLaurent z.re), T (-(m : ℤ)) * invert (toLaurent z.im)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' z w := by
    have hT : (T (-((2 * m : ℕ) : ℤ)) : k[T;T⁻¹]) = T (-(m : ℤ)) * T (-(m : ℤ)) := by
      rw [← T_add]
      congr 1
      push_cast
      ring
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [re_mul, map_add, map_mul, invert_toLaurent_reflect hf, hT]
      ring
    · simp only [im_mul, map_add, map_mul, zero_mul, add_zero]
      ring
  map_add' z w := by ext <;> simp [mul_add]

@[simp] theorem toOverlap₁_re (hf : f.natDegree ≤ 2 * m) (z : Chart₁ m f) :
    (toOverlap₁ m hf z).re = invert (toLaurent z.re) := rfl

@[simp] theorem toOverlap₁_im (hf : f.natDegree ≤ 2 * m) (z : Chart₁ m f) :
    (toOverlap₁ m hf z).im = T (-(m : ℤ)) * invert (toLaurent z.im) := rfl

end Charts

/-! ### Reduced, integral -/

section Integral

variable {k : Type*} [Field k] (m : ℕ) {f : k[X]}

theorem two_ne_zero_polynomial (h2 : (2 : k) ≠ 0) : (2 : k[X]) ≠ 0 := by
  intro h
  apply h2
  have h1 : Polynomial.C (2 : k) = 0 := by rw [← h]; rfl
  exact Polynomial.C_eq_zero.1 h1

/-- The chart at `0` is reduced for `f ≠ 0` (characteristic not `2`). -/
theorem isReduced_chart₀ (h2 : (2 : k) ≠ 0) (hf0 : f ≠ 0) : IsReduced (Chart₀ f) :=
  isReduced (two_ne_zero_polynomial h2) hf0

/-- The chart at `∞` is reduced for `f ≠ 0` (characteristic not `2`). -/
theorem isReduced_chart₁ (h2 : (2 : k) ≠ 0) (hf0 : f ≠ 0) : IsReduced (Chart₁ m f) :=
  isReduced (two_ne_zero_polynomial h2) (fun h => hf0 (reflect_eq_zero_iff.1 h))

/-- The chart at `0` is a domain if and only if `f` is not a square. -/
theorem isDomain_chart₀_iff : IsDomain (Chart₀ f) ↔ ¬ IsSquare f := isDomain_iff

theorem isSquare_reflect {g : k[X]} (hg : g.natDegree ≤ 2 * m) (h : IsSquare g) :
    IsSquare (g.reflect (2 * m)) := by
  obtain ⟨h, rfl⟩ := h
  by_cases h0 : h = 0
  · subst h0
    rw [mul_zero, reflect_zero]
    exact ⟨0, (mul_zero 0).symm⟩
  · have hm : h.natDegree ≤ m := by
      rw [natDegree_mul h0 h0] at hg
      lia
    exact ⟨h.reflect m, by rw [two_mul, reflect_mul h h hm hm]⟩

theorem isSquare_reflect_iff (hf : f.natDegree ≤ 2 * m) :
    IsSquare (f.reflect (2 * m)) ↔ IsSquare f := by
  refine ⟨fun h => ?_, isSquare_reflect m hf⟩
  have h1 : (f.reflect (2 * m)).natDegree ≤ 2 * m :=
    natDegree_reflect_le.trans (max_le le_rfl hf)
  simpa using isSquare_reflect m h1 h

/-- The chart at `∞` is a domain if and only if `f` is not a square. -/
theorem isDomain_chart₁_iff (hf : f.natDegree ≤ 2 * m) :
    IsDomain (Chart₁ m f) ↔ ¬ IsSquare f :=
  isDomain_iff.trans (not_congr (isSquare_reflect_iff m hf))

end Integral

/-! ### The double cover as a sheaf of algebras on the line, by charts -/

section Gluing

variable {k : Type*} [Field k] (m : ℕ) {f : k[X]} (hf : f.natDegree ≤ 2 * m)

/-- `π_* 𝒪_Σ`, as a sheaf on the line by charts: the two chart rings, the overlap ring, and
the two restrictions, which are ring homomorphisms. -/
def structureGluing : LineGluing k (Chart₀ f) (Chart₁ m f) (Overlap f) where
  res₀ :=
    { toFun := toOverlap₀ f
      map_add' := map_add _
      map_smul' := fun r z => QuadraticAlgebra.ext (by simp) (by simp) }
  res₁ :=
    { toFun := toOverlap₁ m hf
      map_add' := map_add _
      map_smul' := fun r z => QuadraticAlgebra.ext (by simp) (by simp [mul_assoc]) }

@[simp] theorem structureGluing_res₀ (z : Chart₀ f) :
    (structureGluing m hf).res₀ z = toOverlap₀ f z := rfl

@[simp] theorem structureGluing_res₁ (z : Chart₁ m f) :
    (structureGluing m hf).res₁ z = toOverlap₁ m hf z := rfl

theorem toOverlap₀_injective : Function.Injective (toOverlap₀ f) := fun _ _ h =>
  QuadraticAlgebra.ext (toLaurent_injective (congrArg QuadraticAlgebra.re h))
    (toLaurent_injective (congrArg QuadraticAlgebra.im h))

theorem toOverlap₁_injective : Function.Injective (toOverlap₁ m hf) := fun z w h => by
  refine QuadraticAlgebra.ext
    (toLaurent_injective (invert.injective (congrArg QuadraticAlgebra.re h)))
    (toLaurent_injective (invert.injective ?_))
  have h1 := congrArg (fun p => T (m : ℤ) * QuadraticAlgebra.im p) h
  simpa [← mul_assoc, ← T_add] using h1

/-- The involution commutes with the restrictions. -/
theorem toOverlap₀_tau (z : Chart₀ f) : toOverlap₀ f (tau z) = tau (toOverlap₀ f z) :=
  QuadraticAlgebra.ext rfl (by simp)

theorem toOverlap₁_tau (z : Chart₁ m f) : toOverlap₁ m hf (tau z) = tau (toOverlap₁ m hf z) :=
  QuadraticAlgebra.ext rfl (by simp)

theorem T_mul_T {a b c : ℤ} (h : a + b = c) : (T a * T b : k[T;T⁻¹]) = T c := by
  rw [← T_add, h]

/-- The overlap is the localisation of the chart at `0` at `l`, and of the chart at `∞` at
`l'`. -/
theorem structureGluing_isLocalizing : (structureGluing m hf).IsLocalizing where
  exists_res₀ z := by
    obtain ⟨n₁, p₁, h₁⟩ := exists_T_pow z.re
    obtain ⟨n₂, p₂, h₂⟩ := exists_T_pow z.im
    refine ⟨n₁ + n₂, ⟨p₁ * Polynomial.X ^ n₂, p₂ * Polynomial.X ^ n₁⟩, ?_⟩
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [structureGluing_res₀, toOverlap₀_re, map_mul, h₁, toLaurent_X_pow, re_smul,
        smul_eq_mul]
      rw [mul_assoc, T_mul_T (c := ((n₁ + n₂ : ℕ) : ℤ)) (by push_cast; ring), mul_comm]
    · simp only [structureGluing_res₀, toOverlap₀_im, map_mul, h₂, toLaurent_X_pow, im_smul,
        smul_eq_mul]
      rw [mul_assoc, T_mul_T (c := ((n₁ + n₂ : ℕ) : ℤ)) (by push_cast; ring), mul_comm]
  eq_zero₀ a ha := ⟨0, by
    rw [pow_zero, one_smul]
    exact toOverlap₀_injective (ha.trans (map_zero _).symm)⟩
  exists_res₁ z := by
    obtain ⟨n₁, p₁, h₁⟩ := exists_T_pow (invert z.re)
    obtain ⟨n₂, p₂, h₂⟩ := exists_T_pow (invert z.im)
    refine ⟨n₁ + n₂ + m, ⟨p₁ * Polynomial.X ^ (n₂ + m), p₂ * Polynomial.X ^ n₁⟩, ?_⟩
    have e₁ : invert (invert z.re) = z.re := involutive_invert _
    have e₂ : invert (invert z.im) = z.im := involutive_invert _
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [structureGluing_res₁, toOverlap₁_re, map_mul, h₁, toLaurent_X_pow, re_smul,
        smul_eq_mul, invert_T, e₁]
      rw [mul_assoc, T_mul_T (c := -((n₁ + n₂ + m : ℕ) : ℤ)) (by push_cast; ring), mul_comm]
    · simp only [structureGluing_res₁, toOverlap₁_im, map_mul, h₂, toLaurent_X_pow, im_smul,
        smul_eq_mul, invert_T, e₂]
      rw [mul_assoc, T_mul_T (c := -((n₂ + n₁ : ℕ) : ℤ)) (by push_cast; ring), mul_left_comm,
        T_mul_T (c := -((n₁ + n₂ + m : ℕ) : ℤ)) (by push_cast; ring), mul_comm]
  eq_zero₁ b hb := ⟨0, by
    rw [pow_zero, one_smul]
    exact toOverlap₁_injective m hf (hb.trans (map_zero _).symm)⟩

theorem toOverlap₀_X_pow (n : ℕ) :
    toOverlap₀ f (algebraMap k[X] (Chart₀ f) Polynomial.X ^ n) =
      algebraMap k[T;T⁻¹] (Overlap f) (T (n : ℤ)) := by
  rw [← map_pow (algebraMap k[X] (Chart₀ f))]
  exact QuadraticAlgebra.ext (by simp [-map_pow]) (by simp [-map_pow])

theorem toOverlap₁_X_pow (n : ℕ) :
    toOverlap₁ m hf (algebraMap k[X] (Chart₁ m f) Polynomial.X ^ n) =
      algebraMap k[T;T⁻¹] (Overlap f) (T (-(n : ℤ))) := by
  rw [← map_pow (algebraMap k[X] (Chart₁ m f))]
  exact QuadraticAlgebra.ext (by simp [-map_pow]) (by simp [-map_pow])

include hf in
/-- The overlap ring is the localisation of the chart ring at `0` away from `l`: the overlap is
the basic open set `l ≠ 0` of the chart. -/
theorem isLocalization_away₀ :
    letI := (toOverlap₀ f).toAlgebra
    IsLocalization.Away (algebraMap k[X] (Chart₀ f) Polynomial.X) (Overlap f) := by
  let _ := (toOverlap₀ f).toAlgebra
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, by rw [toOverlap₀_injective h]⟩⟩
  · rintro ⟨y, n, rfl⟩
    change IsUnit (toOverlap₀ f _)
    rw [toOverlap₀_X_pow]
    exact (isUnit_T _).map _
  · obtain ⟨n, a, ha⟩ := (structureGluing_isLocalizing m hf).exists_res₀ z
    refine ⟨(a, ⟨_, n, rfl⟩), ?_⟩
    change z * toOverlap₀ f _ = toOverlap₀ f a
    rw [toOverlap₀_X_pow, mul_comm, ← Algebra.smul_def]
    exact ha.symm

/-- The overlap ring is the localisation of the chart ring at `∞` away from `l'`. -/
theorem isLocalization_away₁ :
    letI := (toOverlap₁ m hf).toAlgebra
    IsLocalization.Away (algebraMap k[X] (Chart₁ m f) Polynomial.X) (Overlap f) := by
  let _ := (toOverlap₁ m hf).toAlgebra
  refine ⟨?_, fun z => ?_, fun {x y} h => ⟨1, by rw [toOverlap₁_injective m hf h]⟩⟩
  · rintro ⟨y, n, rfl⟩
    change IsUnit (toOverlap₁ m hf _)
    rw [toOverlap₁_X_pow]
    exact (isUnit_T _).map _
  · obtain ⟨n, a, ha⟩ := (structureGluing_isLocalizing m hf).exists_res₁ z
    refine ⟨(a, ⟨_, n, rfl⟩), ?_⟩
    change z * toOverlap₁ m hf _ = toOverlap₁ m hf a
    rw [toOverlap₁_X_pow, mul_comm, ← Algebra.smul_def]
    exact ha.symm

end Gluing

/-! ### Sheaves on the double cover, as sheaves on the line with an endomorphism -/

section Sheaves

variable {k : Type*} [Field k] (m : ℕ) (f : k[X])
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]

/-- A sheaf on the double cover `Σ`, by charts: a sheaf `F` on the line with `Y : F → F(m)`,
`Y² = f`. In the charts, `Y₀` is `Y` on the chart at `0`, `Y₁` is `l'ᵐ Y` on the chart at `∞`
and `Y₀₁` is `Y₀` on the overlap, so that `Y₁ = T⁻ᵐ Y₀₁` there. -/
structure SheafData (G : LineGluing k M₀ M₁ M₀₁) where
  /-- The endomorphism on the chart at `0`. -/
  Y₀ : M₀ →ₗ[k[X]] M₀
  /-- The endomorphism on the chart at `∞`. -/
  Y₁ : M₁ →ₗ[k[X]] M₁
  /-- The endomorphism on the overlap. -/
  Y₀₁ : M₀₁ →ₗ[k[T;T⁻¹]] M₀₁
  sq₀ : Y₀ ∘ₗ Y₀ = f • LinearMap.id
  sq₁ : Y₁ ∘ₗ Y₁ = f.reflect (2 * m) • LinearMap.id
  sq₀₁ : Y₀₁ ∘ₗ Y₀₁ = toLaurent f • LinearMap.id
  res₀_Y : ∀ a : M₀, G.res₀ (Y₀ a) = Y₀₁ (G.res₀ a)
  res₁_Y : ∀ b : M₁, G.res₁ (Y₁ b) = (T (-(m : ℤ)) : k[T;T⁻¹]) • Y₀₁ (G.res₁ b)

namespace SheafData

variable {m f} {G : LineGluing k M₀ M₁ M₀₁} (D : SheafData m f G)

/-- The restriction to the overlap is semilinear for the restriction of the chart rings: the
chart at `0`. -/
theorem res₀_smul (z : Chart₀ f) (a : M₀) :
    letI := moduleOfEnd D.Y₀ D.sq₀
    letI := moduleOfEnd D.Y₀₁ D.sq₀₁
    G.res₀ (z • a) = toOverlap₀ f z • G.res₀ a := by
  rw [moduleOfEnd_smul, moduleOfEnd_smul, map_add, map_smulₛₗ, map_smulₛₗ, D.res₀_Y]
  rfl

/-- The restriction to the overlap is semilinear for the restriction of the chart rings: the
chart at `∞`. -/
theorem res₁_smul (hf : f.natDegree ≤ 2 * m) (z : Chart₁ m f) (b : M₁) :
    letI := moduleOfEnd D.Y₁ D.sq₁
    letI := moduleOfEnd D.Y₀₁ D.sq₀₁
    G.res₁ (z • b) = toOverlap₁ m hf z • G.res₁ b := by
  rw [moduleOfEnd_smul, moduleOfEnd_smul, map_add, map_smulₛₗ, map_smulₛₗ, D.res₁_Y, smul_smul]
  rw [mul_comm ((chartInf k) z.im)]
  rfl

/-- The twist by `𝒪(d)` of the line, i.e. by `π^* 𝒪(d)`: the same endomorphisms. -/
def twist (d : ℤ) : SheafData m f (G.twist d) where
  Y₀ := D.Y₀
  Y₁ := D.Y₁
  Y₀₁ := D.Y₀₁
  sq₀ := D.sq₀
  sq₁ := D.sq₁
  sq₀₁ := D.sq₀₁
  res₀_Y := D.res₀_Y
  res₁_Y b := by
    rw [LineGluing.twist_res₁_apply, LineGluing.twist_res₁_apply, D.res₁_Y, map_smul,
      smul_comm]

end SheafData

/-- The structure sheaf of the double cover: `y` acts by multiplication. -/
def structureSheafData {m : ℕ} {f : k[X]} (hf : f.natDegree ≤ 2 * m) :
    SheafData m f (structureGluing m hf) where
  Y₀ := omegaEnd f (Chart₀ f)
  Y₁ := omegaEnd (f.reflect (2 * m)) (Chart₁ m f)
  Y₀₁ := omegaEnd (toLaurent f) (Overlap f)
  sq₀ := omegaEnd_comp_self _ _
  sq₁ := omegaEnd_comp_self _ _
  sq₀₁ := omegaEnd_comp_self _ _
  res₀_Y a := by
    simp only [omegaEnd_apply, structureGluing_res₀, smul_eq_mul, map_mul]
    congr 1
    ext <;> simp
  res₁_Y b := by
    simp only [omegaEnd_apply, structureGluing_res₁, smul_eq_mul, map_mul]
    have h : toOverlap₁ m hf ω = (T (-(m : ℤ)) : k[T;T⁻¹]) • (ω : Overlap f) :=
      QuadraticAlgebra.ext (by simp) (by simp)
    rw [h, smul_mul_assoc]

end Sheaves

/-! ### Cohomology of the structure sheaf -/

section Cohomology

variable {k : Type*} [Field k] (m : ℕ) {f : k[X]} (hf : f.natDegree ≤ 2 * m)

/-- `R[y]/(y² - a) = R ⊕ R y`, linearly over any ring acting on `R`. -/
def prodLinearEquiv (S : Type*) {R : Type*} [CommRing S] [CommRing R] [Module S R] (a : R) :
    QuadraticAlgebra R a 0 ≃ₗ[S] R × R :=
  { QuadraticAlgebra.equivProd a 0 with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- `π_* 𝒪_Σ = 𝒪 ⊕ 𝒪(-m)`: global sections. -/
def sectionsEquiv : (structureGluing m hf).sections ≃ₗ[k]
    (LineGluing.O k 0).sections × (LineGluing.O k (-(m : ℤ))).sections :=
  (LineGluing.sectionsCongr (G' := (LineGluing.O k 0).prod (LineGluing.O k (-(m : ℤ))))
    (prodLinearEquiv k f) (prodLinearEquiv k _) (prodLinearEquiv k _)
    (fun _ => rfl) (fun b => Prod.ext (by simp [prodLinearEquiv]; rfl) rfl)).trans
    (LineGluing.sectionsProd _ _)

/-- `π_* 𝒪_Σ = 𝒪 ⊕ 𝒪(-m)`: first cohomology. -/
def H1Equiv : (structureGluing m hf).H1 ≃ₗ[k]
    (LineGluing.O k 0).H1 × (LineGluing.O k (-(m : ℤ))).H1 :=
  (LineGluing.H1Congr (G' := (LineGluing.O k 0).prod (LineGluing.O k (-(m : ℤ))))
    (prodLinearEquiv k f) (prodLinearEquiv k _) (prodLinearEquiv k _)
    (fun _ => rfl) (fun b => Prod.ext (by simp [prodLinearEquiv]; rfl) rfl)).trans
    (LineGluing.H1Prod _ _)

instance : Module.Finite k (structureGluing m hf).sections :=
  Module.Finite.equiv (sectionsEquiv m hf).symm

instance : Module.Finite k (structureGluing m hf).H1 :=
  Module.Finite.equiv (H1Equiv m hf).symm

/-- `h⁰(𝒪_Σ) = 1 + max (1 - m) 0`. -/
theorem finrank_sections : finrank k (structureGluing m hf).sections = 1 + (1 - (m : ℤ)).toNat := by
  rw [(sectionsEquiv m hf).finrank_eq, Module.finrank_prod, LineGluing.finrank_sections_O,
    LineGluing.finrank_sections_O]
  lia

/-- `h⁰(𝒪_Σ) = 1` for `m ≥ 1`: the only global functions are the constants. -/
theorem finrank_sections_of_pos (hm : 1 ≤ m) : finrank k (structureGluing m hf).sections = 1 := by
  rw [finrank_sections]
  lia

/-- `h¹(𝒪_Σ) = m - 1`: the arithmetic genus. -/
theorem finrank_H1 : finrank k (structureGluing m hf).H1 = m - 1 := by
  rw [(H1Equiv m hf).finrank_eq, Module.finrank_prod, LineGluing.finrank_H1_O,
    LineGluing.finrank_H1_O]
  lia

/-- `χ(𝒪_Σ) = 2 - m`. -/
theorem chi_structureGluing : (structureGluing m hf).chi = 2 - (m : ℤ) := by
  rw [LineGluing.chi, finrank_sections, finrank_H1]
  lia

end Cohomology

end AbelianPetri.Spectral.DoubleCover
