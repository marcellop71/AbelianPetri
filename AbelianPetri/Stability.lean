/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Sheaves

/-!
# Stability arguments of chapter 3

* `DegreeDivisible`: `NS(X) = ℤ c₁(H)` as it is used, `c₁(G) · H ∈ H² ℤ = 2χ(H) ℤ` for every
  coherent `G` (a named statement: it follows from `NS(X) = ℤ c₁(H)` and Riemann–Roch);
* `isMuSemistable_of_sub_stable`, **the Lemma on p. 20**, proved: a full-rank subsheaf `K`
  of a μ_H-stable `F` with `c₁(F) = c₁(H)` and `c₁(K) · H = 0` is μ_H-semistable. In the
  thesis `F = E_{C,A}` and `K = ker φ` for `φ : E_{C,A} → i_* L` onto, where
  `c₁(i_* L) = [C] = c₁(E_{C,A})` gives `c₁(ker φ) = 0`.
-/

open AlgebraicGeometry CategoryTheory

namespace AbelianPetri

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`NS(X) = ℤ c₁(H)`**, in the form the slope arguments use: `c₁(G) · H` is a multiple of
`H² = 2χ(H)` for every coherent `G`. -/
def DegreeDivisible : Prop :=
  ∀ G : X.left.Modules, G.IsCoherent → 2 * chi X L ∣ degH X L G

/-- **Lemma, p. 20.** Let `F` be μ_H-stable with `c₁(F) · H = H²` (as `E_{C,A}`: `c₁ = [C]`)
and `K ⊆ F` a coherent torsion-free subsheaf of the same rank with `c₁(K) · H = 0` (as
`ker φ`). Then `K` is μ_H-semistable: a subsheaf `G ⊆ K` of smaller rank is a subsheaf of `F`,
so `μ(G) < μ(F) = H²/rk F`; with `c₁(G) · H = m H²` this is `m < rk G / rk F < 1`, so `m ≤ 0`
and `μ(G) ≤ 0 = μ(K)`. -/
theorem isMuSemistable_of_sub_stable (hdiv : DegreeDivisible X L) (hχ : 0 < chi X L)
    {F K : X.left.Modules} (hF : IsMuStable X L F) (hFdeg : degH X L F = 2 * chi X L)
    (ι : K ⟶ F) [Mono ι] (hKc : K.IsCoherent)
    (hKtf : Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree K)
    (hrk : rk X K = rk X F) (hKdeg : degH X L K = 0) :
    IsMuSemistable X L K := by
  obtain ⟨-, -, hFpos, hFsub⟩ := hF
  refine ⟨hKc, hKtf, hrk ▸ hFpos, ?_⟩
  rintro G j ⟨hj, hGc, hGpos, hGlt⟩
  have hlt := hFsub G (j ≫ ι) ⟨mono_comp j ι, hGc, hGpos, hrk ▸ hGlt⟩
  obtain ⟨m, hm⟩ := hdiv G hGc
  have ha : (0 : ℚ) < rk X G := by exact_mod_cast hGpos
  have hb : (0 : ℚ) < rk X F := by exact_mod_cast hFpos
  have hc : (0 : ℚ) < chi X L := by exact_mod_cast hχ
  have hab : (rk X G : ℚ) < rk X F := by exact_mod_cast (hrk ▸ hGlt)
  unfold slope at hlt ⊢
  rw [hm, hFdeg, div_lt_div_iff₀ ha hb] at hlt
  push_cast at hlt
  -- `2χ m · rk F < 2χ · rk G < 2χ · rk F`, so `m < 1`.
  have hm1 : (m : ℚ) < 1 := by
    by_contra h
    have h := not_lt.mp h
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℚ) ≤ 2 * chi X L * rk X F)]
  have hm0 : (m : ℚ) ≤ 0 := by
    have : m < 1 := by exact_mod_cast hm1
    exact_mod_cast (show m ≤ 0 by omega)
  rw [hm, hKdeg]
  push_cast
  rw [zero_div, div_le_iff₀ ha, zero_mul]
  nlinarith

end AbelianPetri
