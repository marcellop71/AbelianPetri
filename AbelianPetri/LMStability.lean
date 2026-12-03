/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.HomFromKernels

/-!
# Proposizione 2.1: `E_{C,A}` is μ_H-stable

`LazarsfeldMukaiStable` is derived (`lazarsfeldMukaiStable_of`) from

* `LMConstruction`: the Costruzione of p. 8 and the invariants of p. 9, without stability;
* `DegreeDivisible` (`NS(X) = ℤ c₁(H)`) and `χ(H) = n`;
* `LMNoFlatSubsheaf`: a nonzero subsheaf of `E^∨_{C,A}` has `c₁ · H < 0`.

The formal statement is about `E^∨ ⊆ H⁰(C, A) ⊗ 𝒪_X`, so the proof is the dual of the thesis's
(which takes a destabilising stable quotient `Q` of `E` and shows it homogeneous, via 4.13 and
4.15). Here: a subsheaf `G ⊆ E^∨` of rank `0 < r < h` has `c₁(G)·H = m H²`, `m < 0`, so
`μ(G) ≤ -H²/r < -H²/h = μ(E^∨)`. Nothing about homogeneous sheaves is used.

`LMNoFlatSubsheaf` is the geometric input. Proof sketch (not formalised): `𝒪_X^h` is
μ_H-semistable, so the saturation `G'` of `G` in `V ⊗ 𝒪_X` (`V = H⁰(C, A)`) has
`c₁(G')·H ≤ 0`. If `c₁(G)·H ≥ 0` then `c₁(G')·H = 0` and `G' = W ⊗ 𝒪_X` for a subspace
`W ⊆ V`: `det G'` is a degree-0 line bundle with a nonzero map to `𝒪_X`, hence `𝒪_X`, so the
Plücker vector of `G'` is a nowhere-vanishing constant. Since `s` is a basis, `W ⊗ 𝒪_X → i_* A`
is nonzero, its image is `i_*` of a nonzero subsheaf of `A` (`C` irreducible), of
`c₁ · H = C · H = H²`, so its kernel `K ⊇ G` has `c₁(K)·H = -H²` and the same rank as `G`;
then `c₁(G)·H ≤ -H² < 0`, a contradiction.
-/

open AlgebraicGeometry CategoryTheory Stacks.Zeta

namespace AbelianPetri

section Statements

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- **Costruzione p. 8, p. 9.** For base-point-free `A = 𝒪_C(D)` on a smooth `C ∈ |H|` there is
a basis `s` of `H⁰(C, A)` with `ℂ^h ⊗ 𝒪_X → i_* A` onto; `E^∨ = ker` is coherent, torsion free,
of rank `h = h⁰(A) > 0`, `c₁ · H = -H² = -2n` and `χ = n - deg A`. -/
def LMConstruction : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsBasePointFree (curveOf X L t) D →
    ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections,
      IsLMData L t D s ∧
      (lmDual _ s).IsCoherent ∧
      Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree (lmDual _ s) ∧
      0 < h0 (curveOf X L t) D ∧
      rk X (lmDual _ s) = h0 (curveOf X L t) D ∧
      degH X L (lmDual _ s) = -(2 * n : ℤ) ∧
      chi X (lmDual _ s) = n - divDeg D

/-- **No flat subsheaf.** Every nonzero coherent subsheaf of `E^∨_{C,A}` (for `s` a basis of
`H⁰(C, A)`) has `c₁ · H < 0`. Sketch in the module docstring. -/
def LMNoFlatSubsheaf : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsLMData L t D s → (lmDual _ s).IsCoherent →
    ∀ (G : X.left.Modules) (ι : G ⟶ lmDual _ s), Mono ι → G.IsCoherent → 0 < rk X G →
      degH X L G < 0

end Statements

/-- The slope arithmetic of Proposizione 2.1: `c₁(G)·H` a negative multiple of `2n` and
`0 < r < h` give `μ(G) < -2n/h`. -/
theorem slope_lt_of_neg_multiple {n : ℕ} {d m : ℤ} {r h : ℕ} (hd : d = 2 * n * m) (hneg : d < 0)
    (hr : 0 < r) (hrh : r < h) : (d : ℚ) / r < ((-(2 * n : ℤ) : ℤ) : ℚ) / h := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hd; omega
    · exact h0
  have hm : m ≤ -1 := by
    by_contra hc
    have : 0 ≤ m := by omega
    have : 0 ≤ d := by rw [hd]; positivity
    omega
  have hd' : d * h < -(2 * n) * r := by
    have h1 : d ≤ -(2 * n) := by rw [hd]; nlinarith
    have h2 : (r : ℤ) < h := by exact_mod_cast hrh
    have h3 : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hh' : (0 : ℚ) < h := by exact_mod_cast hr.trans hrh
  rw [div_lt_div_iff₀ hr' hh']
  push_cast
  exact_mod_cast hd'

/-- **Proposizione 2.1**, from the named statements. -/
theorem lazarsfeldMukaiStable_of {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
    (hχ : chi X L = n) (hdiv : DegreeDivisible X L) (hcon : LMConstruction X L n)
    (hflat : LMNoFlatSubsheaf X L) : LazarsfeldMukaiStable X L n := by
  intro t _ _ _ _ D hbpf
  obtain ⟨s, hLM, hcoh, htf, hpos, hrk, hdegH, hchi⟩ := hcon t D hbpf
  refine ⟨s, hLM.1, ⟨hcoh, htf, hrk.symm ▸ hpos, fun G ι hG => ?_⟩, hrk, hdegH, hchi⟩
  obtain ⟨hmono, hGcoh, hGpos, hGlt⟩ := hG
  obtain ⟨m, hm⟩ := hdiv G hGcoh
  rw [hχ] at hm
  have hneg := hflat t D s hLM hcoh G ι hmono hGcoh hGpos
  unfold slope
  rw [hdegH]
  exact slope_lt_of_neg_multiple hm hneg hGpos hGlt

/-- `SurfaceBackgroundFiner` with Proposizione 2.1 split. -/
def SurfaceBackgroundFinest (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ LMNoFlatSubsheaf X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, Proposizione 2.1 derived. -/
theorem mainTheorem_of_finest
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackgroundFinest X L n) :
    MainTheorem :=
  mainTheorem_of_finer fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hflat, hE, hK, hImg, hM, hcan, h314, hext, h315,
      hsimple, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hAdj, hχ, hdiv, hBog, lazarsfeldMukaiStable_of hχ hdiv hcon hflat, hE, hK, hImg, hM,
      hcan, h314, hext, h315, hsimple, hcount, h1⟩

end AbelianPetri
