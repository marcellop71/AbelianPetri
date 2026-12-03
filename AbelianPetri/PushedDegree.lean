/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.TorsionDegree
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic

/-!
# The degree of `i_* 𝒪_C(D)`

`PushedDegree` (`c₁(i_* 𝒪_C(D)) · H = 2 χ(H)`) derived (`pushedDegree_of`) from a statement
about the curve alone, independent of `D`:

* `CurveDegree`: `deg(L|_C) = χ(C, L|_C) - χ(C, 𝒪_C) = 2 χ(L)`. (From
  `0 → L^∨ → 𝒪_X → 𝒪_C → 0`: `deg(L|_C) = χ(L) + χ(L^∨) - 2 χ(𝒪_X)`, with `χ(𝒪_X) = 0` and
  `χ(L^∨) = χ(L)` by Serre duality, `K_X` being trivial.)

Proved here (`degH_pushforward_rankOne`): for a closed curve `i : Z → X` and `A` locally free of
rank `1` on `Z`, `c₁(i_* A) · H = deg(L|_Z)`, by the projection formula
(`χ(X, i_* A ⊗ L) = χ(Z, A ⊗ L|_Z)`), `χ(X, i_* A) = χ(Z, A)`, and
`deg(A ⊗ L|_Z) = deg A + deg(L|_Z)` (Stacks 0AYX).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri

/-- `χ(Y, M)` for a scheme `Y` over `ℂ`, with no coherence hypothesis. -/
noncomputable def chiOn {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) (M : Y.Modules) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank ℂ (cohomologyOverField ℂ g M i) : ℤ)

/-- `χ` on a scheme over `ℂ` is invariant under isomorphism. -/
theorem chiOn_congr {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) {M N : Y.Modules} (e : M ≅ N) :
    chiOn g M = chiOn g N :=
  finsum_congr fun n => by rw [finrank_cohomologyOverField_eq_of_iso ℂ g e n]

/-- `chiOn` is the Euler characteristic. -/
theorem eulerCharacteristic_eq_chiOn {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) [IsProper g]
    (M : Y.Modules) [M.IsCoherent] : (eulerCharacteristic ℂ g M : ℤ) = chiOn g M := rfl

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`c₁(i_* A) · H = deg(L|_Z)`** for a rank-`1` locally free `A` on a closed curve
`i : Z → X` (`i_* A` of rank `0`): projection formula (`χ(L ⊗ i_* A) = χ(Z, A ⊗ L|_Z)`),
`χ(i_* A) = χ(Z, A)`, and `deg(A ⊗ L|_Z) = deg A + deg L|_Z` (Stacks 0AYX). -/
theorem degH_pushforward_rankOne [IsProper X.hom] [IsLocallyNoetherian X.left]
    {Z : Scheme.{0}} (i : Z ⟶ X.left) [IsClosedImmersion i] [IsProper (i ≫ X.hom)]
    (hdimZ : topologicalKrullDim Z ≤ 1) (A : Z.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A 1]
    (hpush : ((Scheme.Modules.pushforward i).obj A).IsCoherent)
    (hr : rk X ((Scheme.Modules.pushforward i).obj A) = 0) :
    degH X L ((Scheme.Modules.pushforward i).obj A) =
      chiOn (i ≫ X.hom) ((Scheme.Modules.pullback i).obj L) -
        chiOn (i ≫ X.hom) (SheafOfModules.unit Z.ringCatSheaf) := by
  have hLag : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback i).obj L) 1 := isFiniteLocallyFreeOfRank_pullback i L 1
  have hAc : A.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ
      (i ≫ X.hom) A 1
  have hMc : ((Scheme.Modules.pullback i).obj L).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ
      (i ≫ X.hom) _ 1
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ
      X.hom L 1
  have s2 : chiOn X.hom ((((Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨((X.left.toRingedSpace)).presheaf, ((X.left.toRingedSpace)).IsSheaf⟩).obj
              (((Scheme.Modules.pushforward i).obj A))).obj (L))) =
      chiOn (i ≫ X.hom) ((((Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩).obj
              (A)).obj (((Scheme.Modules.pullback i).obj L)))) :=
    eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion ℂ i X.hom A L hAc
      hLc hpush hMc
  have s3 : chiOn X.hom ((Scheme.Modules.pushforward i).obj A) = chiOn (i ≫ X.hom) A :=
    eulerCharacteristic_pushforward_of_isClosedImmersion ℂ i X.hom A hAc hpush
  have s4 := curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one ℂ (i ≫ X.hom) hdimZ
    A ((Scheme.Modules.pullback i).obj L) 1 1
  unfold curveDegree at s4
  change chiOn (i ≫ X.hom) ((((Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨((Z.toRingedSpace)).presheaf, ((Z.toRingedSpace)).IsSheaf⟩).obj
              (A)).obj (((Scheme.Modules.pullback i).obj L)))) -
      ((1 * 1 : ℕ) : ℤ) * chiOn (i ≫ X.hom) (SheafOfModules.unit Z.ringCatSheaf) =
    ((1 : ℕ) : ℤ) * (chiOn (i ≫ X.hom) A -
      ((1 : ℕ) : ℤ) * chiOn (i ≫ X.hom) (SheafOfModules.unit Z.ringCatSheaf)) +
    ((1 : ℕ) : ℤ) * (chiOn (i ≫ X.hom) ((Scheme.Modules.pullback i).obj L) -
      ((1 : ℕ) : ℤ) * chiOn (i ≫ X.hom) (SheafOfModules.unit Z.ringCatSheaf)) at s4
  have hswap : chi X (Scheme.Modules.tensorProductModule X.left L
      ((Scheme.Modules.pushforward i).obj A)) =
      chiOn X.hom ((((Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨((X.left.toRingedSpace)).presheaf, ((X.left.toRingedSpace)).IsSheaf⟩).obj
              (((Scheme.Modules.pushforward i).obj A))).obj (L))) :=
    chi_congr X (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace
      L _)
  have h3 : chi X ((Scheme.Modules.pushforward i).obj A) =
      chiOn X.hom ((Scheme.Modules.pushforward i).obj A) := rfl
  unfold degH
  rw [hr, hswap, h3, s2, s3]
  push_cast at s4 ⊢
  linarith

/-- `deg(L|_C) = 2 χ(L)` on every smooth `C ∈ |L|`. -/
def CurveDegree (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme],
    chiOn (curveOf X L t) ((Scheme.Modules.pullback (curveι L t)).obj L) -
      chiOn (curveOf X L t) (SheafOfModules.unit
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) =
      2 * chi X L

/-- **`PushedDegree`** from `PushedRankZero` and `CurveDegree`. -/
theorem pushedDegree_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hR : PushedRankZero X L) (hC : CurveDegree X L) : PushedDegree X L := by
  intro t _ _ _ _ D
  let A : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
    (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)).obj
  have hAinv : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property A :=
    (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)).property
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ A).1 hAinv
  have : IsProper (curveι L t ≫ X.hom) := ‹IsProper (curveOf X L t)›
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  have h := degH_pushforward_rankOne L (curveι L t) hdimC A (pushedCoherent X L t D) (hR t D)
  exact h.trans (hC t)

/-- `SurfaceBackground30` with `PushedDegree` replaced by `CurveDegree`. -/
def SurfaceBackground31 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ CurveDegree X L ∧ CurveQuotientZeroDim X L ∧
    LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ MonoEndIsIso X ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `PushedDegree` reduced to
`CurveDegree`. -/
theorem mainTheorem_of_31
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground31 X L n) :
    MainTheorem :=
  mainTheorem_of_30 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hCD, hZ, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hME, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, pushedDegree_of L (pushedRankZero_of L hdim) hCD,
      hZ, hE, hKer, hImg, hM, hcan, h314, hext, h315, hME, hcount, h1⟩

end AbelianPetri
