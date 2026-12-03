/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.DegDual
import AbelianPetri.ImageOnCurveProof

/-!
# `LMStableE` from the stability of `E_{C,A}` alone; `ImageOnCurve` dropped

`LMStableE` (Prop 2.1 for `E = (E^∨)^∨`) asserts μ_H-stability of `E_{C,A}` and three
invariants: `c₁(E)·H = 2χ(L)`, `rk E = h⁰(A)`, `χ(E) = n - deg A`. The invariants are proved:
`E^∨` is a vector bundle (`isFiniteLocallyFree_lmDual_of_isLMData`) with known invariants
(`lmDual_invariants`), and dualising preserves rank and χ and negates `c₁·H`
(`lmE_invariants`). So `LMStableE` follows from `LMStability` (`lmStableE_of`), stability alone.

`SurfaceBackground41`, `mainTheorem_of_41`: the theorem from 11 named statements, with
`LMStableE` replaced by `LMStability` and `ImageOnCurve` proved (`imageOnCurve`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

/-- **Prop 2.1, stability part**: `E_{C,A}` is μ_H-stable for every base-point-free `A` on a
smooth `C ∈ |L|` and every LM data. -/
def LMStability (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsBasePointFree (curveOf X L t) D → IsLMData L t D s → IsMuStable X L (lmE _ s)

/-- **`LMStableE` from `LMStability`**: the invariants of `E_{C,A}` are proved. -/
theorem lmStableE_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hχ : chi X L = n) (hS : LMStability X L) : LMStableE X L n := by
  intro t _ _ _ _ D s hD hs
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hF := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  obtain ⟨hr, hd, hc⟩ := lmDual_invariants X hdim L hamp n hχ t D s hs.1
  obtain ⟨hr', hd', hc'⟩ := lmE_invariants X hdim L hamp (chiStructureZero X hdim L hamp) t s hF
  refine ⟨hS t D s hD hs, ?_, ?_, ?_⟩
  · rw [hd', hd, hχ]
    ring
  · rw [hr', hr]
  · rw [hc', hc]

/-- The 11 named statements left: `SurfaceBackground40` with `LMStableE` replaced by
`LMStability` and `ImageOnCurve` proved. -/
def SurfaceBackground41 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧ FlatInTrivial X L ∧
    LMStability X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧
    Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from 11 named statements.** -/
theorem mainTheorem_of_41
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground41 X L n) :
    MainTheorem :=
  mainTheorem_of_40 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hF, hS, hM, hcan, h314, hext, h315, hcount, h1⟩ :=
      hX X hdim L hamp n hn hh0 hNS
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
    exact ⟨hdiv, hBog, hF, lmStableE_of X hdim L hamp n hχ hS, imageOnCurve X L, hM, hcan,
      h314, hext, h315, hcount, h1⟩

end AbelianPetri
