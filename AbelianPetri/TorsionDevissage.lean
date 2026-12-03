/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.StableSimple
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealPushforwardCriterion
import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Devissage

/-!
# Rank-zero sheaves by dévissage

`TorsionDegreeNonneg` (a coherent sheaf of rank `0` has `c₁ · H ≥ 0`) derived
(`torsionDegreeNonneg_of`) from the same statement for one kind of sheaf:

* `PushedIdealDegreeNonneg`: for an integral closed subscheme `i : Z → X` and a quasi-coherent
  ideal `I ⊆ 𝒪_Z` with `i_* I` coherent of rank `0`, `c₁(i_* I) · H ≥ 0`. Rank `0` means
  `Z ≠ X` (or `I = 0`), so `Z` is a point or an integral curve. For a point `c₁ · H = 0`; on a
  curve `c₁(i_* I) · H = deg(L|_Z) · rk_Z I ≥ 0` because `L` is ample.

The proof is the dévissage of coherent sheaves on a Noetherian scheme (Stacks 01YG,
`CoherentDevissage.property_of_isCoherent`): every coherent sheaf has a filtration whose quotients
are such `i_* I`, and the property "rank `0` implies `c₁ · H ≥ 0`" passes to extensions, because
rank and `c₁ · H` are additive and a rank-`0` extension has rank-`0` ends.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

/-- `c₁(i_* I) · H ≥ 0` for an ideal `I` on an integral closed subscheme `Z ≠ X`. -/
def PushedIdealDegreeNonneg (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ {Z : Scheme.{0}} (i : Z ⟶ X.left) [IsClosedImmersion i] [IsIntegral Z]
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule), I.toSheafOfModules.IsQuasicoherent →
    ((Scheme.Modules.pushforward i).obj I.toSheafOfModules).IsCoherent →
    rk X ((Scheme.Modules.pushforward i).obj I.toSheafOfModules) = 0 →
    0 ≤ degH X L ((Scheme.Modules.pushforward i).obj I.toSheafOfModules)

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`TorsionDegreeNonneg`** from `PushedIdealDegreeNonneg`, by dévissage. -/
theorem torsionDegreeNonneg_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hP : PushedIdealDegreeNonneg X L) : TorsionDegreeNonneg X L := by
  have : IsNoetherian X.left :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field ℂ X.hom
  intro Q hQ hr
  refine Stacks.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent X.left
    (fun F => F.IsCoherent → rk X F = 0 → 0 ≤ degH X L F) ?_ ?_ ?_ Q hQ hQ hr
  · intro hc _
    rw [degH_eq_zero_of_isZero L (IsTerminal.isZero terminalIsTerminal) hc]
  · intro S hS h1 h2 h3 hp1 hp3 _ hr2
    have hrk := rankAdditive X S hS h1 h2 h3
    have hdeg := degH_add_of_shortExact L hS h1 h2 h3 hrk
    have e1 := hp1 h1 (by omega)
    have e3 := hp3 h3 (by omega)
    omega
  · intro Z i _ _ I hI hc hr0
    exact hP i I hI hc hr0

/-- `SurfaceBackground28` with `TorsionDegreeNonneg` replaced by `PushedIdealDegreeNonneg`. -/
def SurfaceBackground29 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ PushedDegree X L ∧ CurveQuotientZeroDim X L ∧
    PushedIdealDegreeNonneg X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ MonoEndIsIso X ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `TorsionDegreeNonneg` reduced by
dévissage. -/
theorem mainTheorem_of_29
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground29 X L n) :
    MainTheorem :=
  mainTheorem_of_28 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD, hZ, hPI, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hME, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD, hZ, torsionDegreeNonneg_of L hPI, hE, hKer,
      hImg, hM, hcan, h314, hext, h315, hME, hcount, h1⟩

end AbelianPetri
