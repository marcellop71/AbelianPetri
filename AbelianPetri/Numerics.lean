/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
module

public import Mathlib.Tactic

/-!
# The arithmetic of chapters 1 and 2

M. Paris, *La proprietà di Petri per curve su superfici abeliane* (Roma, 2000).

`C ∈ |H|` is a smooth curve of genus `g` on an abelian surface `X`, `A` a
base-point-free line bundle on `C` of degree `d` with `h = h⁰(C, A)`, and
`E = E_{C,A}` its Lazarsfeld–Mukai bundle (Costruzione, p. 8):

* `rk E = h`, `c₁(E) = [C]`, so `c₁(E)² = C² = 2g - 2` (`K_X = 𝒪_X`, adjunction);
* `c₂(E) = d`, `ch₂(E) = ½ c₁² - c₂ = (g - 1) - d`;
* `χ(E) = ch₂(E)`, the Todd class of an abelian surface being trivial;
* Mukai's `λ(E) = ½ c₁(E)² - rk(E) ch₂(E)` (Notazione 1.2), `= ½ Δ(E)`.

Everything below is a statement about these integers. The geometry that
produces them is elsewhere; here the thesis's computations are checked.
-/

@[expose] public section

namespace AbelianPetri

/-- The Brill–Noether number `ρ(g, r, d) = g - (r + 1)(g - d + r)`. -/
def rho (g r d : ℤ) : ℤ := g - (r + 1) * (g - d + r)

/-- `ch₂(E_{C,A}) = (g - 1) - d`, which is also `χ_X(E_{C,A})`. -/
def lmCh2 (g d : ℤ) : ℤ := g - 1 - d

/-- Mukai's `λ(E_{C,A}) = ½ c₁² - rk · ch₂ = (g - 1) - h ((g - 1) - d)`. -/
def lmLam (g h d : ℤ) : ℤ := (g - 1) - h * lmCh2 g d

/-- The other form of `λ` in Notazione 1.2: `rk · c₂ - ½ (rk - 1) c₁²`. -/
theorem lmLam_eq_c2 (g h d : ℤ) : lmLam g h d = h * d - (h - 1) * (g - 1) := by
  unfold lmLam lmCh2; ring

/-- **Osservazione 1.5.** `λ(E_{C,A}) = ρ(A) + (rk(E_{C,A})² - 1)`, where
`ρ(A) = ρ(g, h - 1, d)`. -/
theorem lmLam_eq_rho (g h d : ℤ) : lmLam g h d = rho g (h - 1) d + (h ^ 2 - 1) := by
  unfold lmLam lmCh2 rho; ring

/-- `h² - 1 = r (r + 2)` for `h = r + 1`; the thesis writes
`-(h⁰² - 1) = dim|A| (dim|A| + 2)` in Cor. 2.2, which lacks a minus sign. -/
theorem sq_sub_one_eq (r : ℤ) : (r + 1) ^ 2 - 1 = r * (r + 2) := by ring

/-- **Corollario 2.2**, numerical part. Bogomolov's `λ(E_{C,A}) ≥ 0` is
equivalent to `ρ(A) ≥ -(h² - 1)`, and to `h · d ≥ (h - 1)(g - 1)`, i.e.
`deg A ≥ (1 - 1/h⁰(C,A)) (g - 1)`. -/
theorem lmLam_nonneg_iff_rho (g h d : ℤ) :
    0 ≤ lmLam g h d ↔ -(h ^ 2 - 1) ≤ rho g (h - 1) d := by
  rw [lmLam_eq_rho]; constructor <;> intro h <;> linarith

theorem lmLam_nonneg_iff_deg (g h d : ℤ) :
    0 ≤ lmLam g h d ↔ (h - 1) * (g - 1) ≤ h * d := by
  rw [lmLam_eq_c2]; constructor <;> intro h <;> linarith

/-- **Proposizione 2.3**, numerical part. An extension `F` of `E_{C,A}` by
`N_J = ⊕_{i ∈ J} αᵢ` (`αᵢ ∈ Pic⁰`) has `rk F = h + |J|`, the same `c₁` and the
same `ch₂`, hence `λ(F) = λ(E) - |J| χ(E)`. -/
theorem lam_extension (g h d j : ℤ) :
    (g - 1) - (h + j) * lmCh2 g d = lmLam g h d - j * lmCh2 g d := by
  unfold lmLam; ring

/-- **Proposizione 2.3**, the bound. If `χ(E) > 0` and the extension is
`μ_H`-stable (so `λ(F) ≥ 0` by Bogomolov), then `|J| ≤ ⌊λ(E) / χ(E)⌋`. -/
theorem card_le_of_extension_stable {g h d j : ℤ} (hχ : 0 < lmCh2 g d)
    (hF : 0 ≤ lmLam g h d - j * lmCh2 g d) : j ≤ lmLam g h d / lmCh2 g d := by
  rw [Int.le_ediv_iff_mul_le hχ]; linarith

/-- **Corollario 2.4**, the equivalence in its proof. For `d < g - 1` (that is,
`χ(E) > 0`) and `λ(E) ≥ 0`: `⌊λ(E)/χ(E)⌋ < 1` iff
`deg A < (1 - 1/(h⁰(C,A) + 1)) (g - 1)`, i.e. `(h + 1) d < h (g - 1)`. -/
theorem lam_div_chi_lt_one_iff {g h d : ℤ} (hχ : 0 < lmCh2 g d) :
    lmLam g h d / lmCh2 g d < 1 ↔ (h + 1) * d < h * (g - 1) := by
  rw [Int.ediv_lt_iff_lt_mul hχ, one_mul, lmLam_eq_c2]
  unfold lmCh2
  constructor <;> intro h <;> linarith

/-- Petri's map `H⁰(A) ⊗ H⁰(K_C - A) → H⁰(K_C)` can only be injective when
`(r + 1)(g - d + r) ≤ g` (Riemann–Roch gives `h¹(A) = g - d + r`), i.e.
`ρ ≥ 0`: the Petri condition refines Brill–Noether non-existence. -/
theorem rho_nonneg_iff (g r d : ℤ) : 0 ≤ rho g r d ↔ (r + 1) * (g - d + r) ≤ g := by
  unfold rho; constructor <;> intro h <;> linarith

/-- `ρ` is invariant under `A ↦ K_C ⊗ A^∨` (`h⁰ = g - d + r`, degree
`2g - 2 - d`). This is the symmetry that the thesis leaves implicit to cover
`d > g - 1`. -/
theorem rho_serre (g r d : ℤ) : rho g (g - d + r - 1) (2 * g - 2 - d) = rho g r d := by
  unfold rho; ring

/-- Under the same symmetry `χ(E)` changes sign: `d < g - 1` for `A` iff
`2g - 2 - d > g - 1` for `K_C ⊗ A^∨`. -/
theorem lmCh2_serre (g d : ℤ) : lmCh2 g (2 * g - 2 - d) = -lmCh2 g d := by
  unfold lmCh2; ring

/-- **Proposizione 2.6**, numerical part. If `g ≥ (r + 1)((r + 1)(r + 2) - 1)`
and `ρ(g, r, d) < 0`, then `d` is in the range of Cor. 2.5:
`d < (1 - 1/(r + 2)) (g - 1)`, i.e. `(r + 2) d < (r + 1)(g - 1)`. In particular
`d < g - 1`, so the cases `d = g - 1` and `d > g - 1` do not arise. -/
theorem prop_2_6 {g r d : ℤ} (hr : 0 ≤ r) (hg : (r + 1) * ((r + 1) * (r + 2) - 1) ≤ g)
    (hρ : rho g r d < 0) : (r + 2) * d < (r + 1) * (g - 1) := by
  unfold rho at hρ
  have h1 : (r + 2) * (g + 1) ≤ (r + 2) * ((r + 1) * (g - d + r)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (r + 1) * ((r + 2) * d) < (r + 1) * ((r + 1) * (g - 1)) := by
    nlinarith
  exact lt_of_mul_lt_mul_left h2 (by linarith)

theorem prop_2_6_lt {g r d : ℤ} (hr : 0 ≤ r) (hg : (r + 1) * ((r + 1) * (r + 2) - 1) ≤ g)
    (hρ : rho g r d < 0) : d < g - 1 := by
  have key := prop_2_6 hr hg hρ
  have hpos : 0 ≤ r * (r * r + 4 * r + 4) := by positivity
  have hg1 : 0 ≤ g - 1 := by nlinarith
  by_contra h
  have h' : (r + 2) * (g - 1) ≤ (r + 2) * d :=
    mul_le_mul_of_nonneg_left (not_lt.mp h) (by linarith)
  nlinarith

/-- At `d = g - 1`, `ρ = g - (r + 1)²`, nonnegative under the bound of Prop. 2.6. -/
theorem rho_at_g_sub_one (g r : ℤ) : rho g r (g - 1) = g - (r + 1) ^ 2 := by
  unfold rho; ring

end AbelianPetri

end
