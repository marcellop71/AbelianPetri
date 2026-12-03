/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.GenericPetri
import AbelianPetri.Stability

/-!
# Maps from the Lazarsfeld–Mukai bundle to the curve, and their kernels (thesis, chapter 3)

`E_{C,A} = (E^∨_{C,A})^∨` (`lmE`, the dual sheaf `𝓗om(-, 𝒪_X)` of Stacks), and the Lemma on
p. 20 applied to it: for `φ : E_{C,A} → i_* L` onto, `ker φ` is μ_H-semistable
(`kernel_isMuSemistable`, proved from `AbelianPetri.isMuSemistable_of_sub_stable`).

Named statements used:
* `LMStableE`: `E_{C,A}` is μ_H-stable (Proposizione 2.1) with `c₁ · H = H² = 2χ(H)`,
  rank `h⁰(A)` and `χ = (g - 1) - deg A` (p. 9);
* `ElementaryKernel`: for `φ : E_{C,A} → i_* L` onto, `ker φ` is coherent and torsion free
  (a subsheaf of a locally free sheaf), of the same rank (`i_* L` has rank `0`),
  `c₁(ker φ) · H = c₁(E) · H - [C] · H` (`c₁(i_* L) = [C]`, [F] Cap. 2 Lemma 16), and
  `χ(ker φ) = χ(E) - χ(C, L)` with `χ(C, L) = deg L - (g - 1)` (Riemann–Roch on `C`);
* `ImageOnCurve`: the image of a nonzero `φ : E_{C,A} → i_*(A^∨ ⊗ K_C)` is
  `i_*(A^∨ ⊗ K_C(-P))` for an effective `P` (proof of Proposizione 3.1: a torsion-free
  subsheaf of a line bundle on the integral curve `C`).

**Proposizione 3.1** (`prop_3_1`, proved from these): every nonzero
`φ : E_{C,A} → i_*(A^∨ ⊗ K_C)` is onto.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri

/-- **`E_{C,A}`**, the dual of `E^∨_{C,A}` (Costruzione, p. 8). -/
noncomputable def lmE {X : Over (Spec (.of ℂ))} (M : X.left.Modules) {h : ℕ}
    (s : Fin h → M.sections) : X.left.Modules :=
  Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (lmDual M s)

section

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

variable (n : ℕ)

/-- **Proposizione 2.1 and p. 9, for `E_{C,A}`.** -/
def LMStableE : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    IsMuStable X L (lmE _ s) ∧ degH X L (lmE _ s) = 2 * chi X L ∧
      rk X (lmE _ s) = h0 (curveOf X L t) D ∧ chi X (lmE _ s) = n - divDeg D

/-- **Elementary transformations** of `E_{C,A}` along `C` ([F], Cap. 2, Lemma 16). -/
def ElementaryKernel : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t D', Epi φ →
      (kernel φ).IsCoherent ∧
      Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree (kernel φ) ∧
      rk X (kernel φ) = rk X (lmE _ s) ∧
      degH X L (kernel φ) = degH X L (lmE _ s) - 2 * chi X L ∧
      chi X (kernel φ) = chi X (lmE _ s) - (divDeg D' - n)

/-- **Lemma, p. 20**: for `φ : E_{C,A} → i_* L` onto, `ker φ` is μ_H-semistable. -/
theorem kernel_isMuSemistable (hdiv : DegreeDivisible X L) (hχ : 0 < chi X L)
    (hE : LMStableE X L n) (hK : ElementaryKernel X L n)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (φ : lmE _ s ⟶ pushedLineBundle L t D') (hφ : Epi φ) :
    IsMuSemistable X L (kernel φ) := by
  obtain ⟨hst, hdeg, -, -⟩ := hE t D s hD hs
  obtain ⟨hc, htf, hrk, hkdeg, -⟩ := hK t D D' s hD hs φ hφ
  exact isMuSemistable_of_sub_stable X L hdiv hχ hst hdeg (kernel.ι φ) hc htf hrk
    (by rw [hkdeg, hdeg, sub_self])

/-- **The image of a nonzero `φ : E_{C,A} → i_*(A^∨ ⊗ K_C)`** is `i_*(A^∨ ⊗ K_C(-P))` for an
effective `P`, and `φ` is onto when `P = 0`. -/
def ImageOnCurve : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s →
    ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), φ ≠ 0 →
    ∃ P, 0 ≤ P ∧ ∃ φ' : lmE _ s ⟶ pushedLineBundle L t (K - D - P), Epi φ' ∧
      (divDeg P = 0 → Epi φ)

/-- **Proposizione 3.1.** Every nonzero `φ : E_{C,A} → i_*(A^∨ ⊗ K_C)` is onto. With
`φ' : E → i_*(A^∨ ⊗ K_C(-P))` onto, `ker φ'` is μ_H-semistable (Lemma, p. 20), has
`c₁ = 0` and `χ(ker φ') = deg P`; Bogomolov gives `0 ≤ λ(ker φ') = -rk · deg P`, so
`deg P = 0`. -/
theorem prop_3_1 (hdiv : DegreeDivisible X L) (hχ : 0 < chi X L)
    (hE : LMStableE X L n) (hK : ElementaryKernel X L n) (hBog : BogomolovSemistable X L)
    (hImg : ImageOnCurve X L)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (hg : genus (curveOf X L t) = n + 1)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : φ ≠ 0) : Epi φ := by
  obtain ⟨P, hP, φ', hφ', hP0⟩ := hImg t D K s hD hs φ hφ
  have hss := kernel_isMuSemistable X L n hdiv hχ hE hK t D (K - D - P) s hD hs φ' hφ'
  have hlam := hBog _ hss
  obtain ⟨hst, hdeg, -, hchiE⟩ := hE t D s hD hs
  obtain ⟨-, -, hrk, hkdeg, hkchi⟩ := hK t D (K - D - P) s hD hs φ' hφ'
  have hrkpos : (0 : ℚ) < rk X (kernel φ') := by rw [hrk]; exact_mod_cast hst.2.2.1
  have hKdeg : divDeg K = 2 * (n : ℤ) := by rw [hKc.1, hg]; push_cast; ring
  have hℓ : chi X (kernel φ') = divDeg P := by
    rw [hkchi, hchiE, divDeg_sub, divDeg_sub, hKdeg]; ring
  have hPnn : 0 ≤ divDeg P := by
    have := divDeg_mono hP
    simpa [divDeg] using this
  unfold lam at hlam
  rw [hkdeg, hdeg, sub_self, hℓ] at hlam
  push_cast at hlam
  rw [zero_pow two_ne_zero, zero_div, zero_sub] at hlam
  have hle : (divDeg P : ℚ) ≤ 0 := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hrkpos h]
  exact hP0 (le_antisymm (by exact_mod_cast hle) hPnn)

end

end AbelianPetri
