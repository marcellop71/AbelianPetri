/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CurveGenus
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.PointDivisorClass
import StacksFrontier.AlgebraicGeometry.Divisors.TorsionFree.Submodule

/-!
# The kernel of `E → i_* A'`: an elementary modification

`ElementaryKernel` is **proved** from `LMStableE` (`elementaryKernel_of`), given `χ(𝒪_X) = 0`
and `χ(L) = n`. Its numerical content is additivity on `0 → ker φ → E → i_* A' → 0`, together
with the invariants of `i_* A'`: rank `0` (`pushedRankZero_of`), `c₁ · H = C · H = 2 χ(L)`
(`pushedDegree_of`, `curveDegree_of`) and `χ(i_* A') = deg A' + 1 - g` (`chi_pushedLineBundle`:
Riemann–Roch on `C`, with `g = n + 1` from `adjunction_of`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [IsIntegral X.left] in
/-- **`χ(i_* 𝒪_C(D)) = deg D + 1 - g`**: `χ` of a closed pushforward is `χ` on `C`, and
Riemann–Roch on the curve (Stacks 0BS6), with `deg 𝒪_C(D) = deg D`. -/
theorem chi_pushedLineBundle [IsProper X.hom] [IsLocallyNoetherian X.left] (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    chi X (pushedLineBundle L t D) = divDeg D + 1 - genus (curveOf X L t) := by
  let A := Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)
  have hAst : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      A.obj := A.property
  have hAag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 A.obj :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A.obj).1 hAst
  have hAc := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ A.obj
  have hpush := pushedCoherent X L t D
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (curveOf X L t).appTop) :=
    isIso_globalSections_of_isAlgClosed ℂ (curveOf X L t)
  have hp := eulerCharacteristic_pushforward_of_isClosedImmersion ℂ (curveι L t) X.hom A.obj hAc
    hpush
  have hrr := @eulerCharacteristic_eq_invertibleCurveDegree_add_one_sub_genus ℂ _ _
    (curveOf X L t) _ hdimC _ A.obj hAag hAc
  have hdeg := picardDegree_divisorClass (curveOf X L t) D
  have e1 : chi X (pushedLineBundle L t D) =
      eulerCharacteristic ℂ (curveOf X L t) A.obj := hp
  have e2 : invertibleCurveDegree ℂ (curveOf X L t) hdimC A.obj = divDeg D := hdeg
  rw [e1, hrr, e2]

/-- **`ElementaryKernel` from `LMStableE`**, given `χ(𝒪_X) = 0` and `χ(L) = n`: for an epimorphism
`φ : E → i_* A'` the kernel is a subsheaf of the torsion-free `E`, and rank, `c₁ · H` and `χ` are
additive on `0 → ker φ → E → i_* A' → 0`, with `rk(i_* A') = 0`, `c₁(i_* A') · H = 2χ(L)` and
`χ(i_* A') = deg A' + 1 - g = deg A' - n`. -/
theorem elementaryKernel_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hO : ChiStructureZero X) (hχ : chi X L = n) (hE : LMStableE X L n) :
    ElementaryKernel X L n := by
  intro t _ _ _ _ D D' s hD hs φ hφ
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨⟨hEc, hEtf, -, -⟩, -, -, -⟩ := hE t D s hD hs
  have hM := pushedCoherent X L t D'
  have hKc : (kernel φ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hEc hM φ
  let S : ShortComplex X.left.Modules := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel φ)
    inferInstance hφ
  have hrk := rankAdditive X S hS hKc hEc hM
  have hdeg := degH_add_of_shortExact L hS hKc hEc hM hrk
  have hchi := chi_add_of_shortExact hS hKc hEc hM
  change rk X (lmE _ s) = rk X (kernel φ) + rk X (pushedLineBundle L t D') at hrk
  change degH X L (lmE _ s) = degH X L (kernel φ) + degH X L (pushedLineBundle L t D') at hdeg
  change chi X (lmE _ s) = chi X (kernel φ) + chi X (pushedLineBundle L t D') at hchi
  have hR := pushedRankZero_of L hdim t D'
  have hPD := pushedDegree_of L (pushedRankZero_of L hdim) (curveDegree_of X hdim L hamp hO) t D'
  have hg : genus (curveOf X L t) = n + 1 :=
    (adjunction_of X hdim L hamp n hO hχ t (ne_zero_of_isCurve X L hdim t) inferInstance).2
  have hPc := chi_pushedLineBundle L t D'
  rw [hg] at hPc
  refine ⟨hKc, Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_injective_app
    (kernel.ι φ) (fun U => Scheme.Modules.injective_app_of_mono _ U) hEtf, by omega, by omega, ?_⟩
  push_cast at hPc
  linarith

/-- `SurfaceBackground36` without `ElementaryKernel`. -/
def SurfaceBackground37 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧ ChiStructureZero X ∧
    LMStableE X L n ∧ ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧
    Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `ElementaryKernel` proved. -/
theorem mainTheorem_of_37
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground37 X L n) :
    MainTheorem :=
  mainTheorem_of_36 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hcon, hF, hO, hE, hImg, hM,
      hcan, h314, hext, h315, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
    exact ⟨hdiv, hBog, hcon, hF, hO, hE, elementaryKernel_of X hdim L hamp n hO hχ hE, hImg, hM,
      hcan, h314, hext, h315, hcount, h1⟩

end AbelianPetri
