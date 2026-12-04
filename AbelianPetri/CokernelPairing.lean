/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardStrata

/-!
# The class of `N` from a pairing

`N` with `i_*N ≅ coker ι` has degree `deg K - deg D` (`invertibleCurveDegree_of_cokernel`, from
`χ(coker ι)` and Riemann–Roch); a nonzero map `N ⊗ A → i^*L` between invertible sheaves of equal
degree is an isomorphism (Stacks 0B40), so `[N] + [A] = [L|_C]` (`cokernelClassInv_of_pairing`).
What is left is the pairing itself (`CokernelPairing`). `SurfaceBackground60`, `mainTheorem_of_60`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri
namespace CanSeq

/-- The tensor product of modules on a scheme (the project's `sheafTensorMonoidal`). -/
noncomputable abbrev curveTensor {C : Scheme.{0}} (N A : C.Modules) : C.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨C.presheaf, C.toRingedSpace.IsSheaf⟩).obj N).obj A

/-- **The remaining gap (2) as a nonzero pairing**: for the invertible `N` with `i_* N ≅ coker ι`
and `A = 𝒪_C(D)`, a nonzero `N ⊗ A → i^*L`. -/
def CokernelPairing (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules),
      Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N →
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ γ : curveTensor N (Stacks.Picard.picardRepresentative _
        (divisorClass (curveOf X L t) D)).obj ⟶ (Scheme.Modules.pullback (curveι L t)).obj L,
      γ ≠ 0

/-- **The degree of `N`**: `χ(N) = χ(i_* N) = χ(coker ι) = χ(i_*𝒪_C(K - D))`, and Riemann–Roch. -/
theorem invertibleCurveDegree_of_cokernel (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) (hK : IsCanonicalDivisor (curveOf X L t) K)
    (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    [hNag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 N]
    (eN : (Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) :
    invertibleCurveDegree ℂ (curveOf X L t) (topologicalKrullDim_le_one (curveOf X L t)) N =
      divDeg K - divDeg D := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hNc : N.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ N
  have hpush : ((Scheme.Modules.pushforward (curveι L t)).obj N).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _ (curveι L t) _ _ N hNc
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (curveOf X L t).appTop) :=
    isIso_globalSections_of_isAlgClosed ℂ (curveOf X L t)
  have hp := eulerCharacteristic_pushforward_of_isClosedImmersion ℂ (curveι L t) X.hom N hNc hpush
  have hrr := @eulerCharacteristic_eq_invertibleCurveDegree_add_one_sub_genus ℂ _ _
    (curveOf X L t) _ hdimC _ N hNag hNc
  have e1 : chi X ((Scheme.Modules.pushforward (curveι L t)).obj N) =
      eulerCharacteristic ℂ (curveOf X L t) N := hp
  have e2 := (chi_congr X eN).trans
    ((chi_cokernel_lmIota_eq X hdim L hamp n hχ t D K s hepi hK).trans
      (chi_pushedLineBundle L t (K - D)))
  rw [e1, hrr, divDeg_sub] at e2
  have : invertibleCurveDegree ℂ (curveOf X L t) hdimC N =
      invertibleCurveDegree ℂ (curveOf X L t) (topologicalKrullDim_le_one (curveOf X L t)) N := rfl
  linarith

/-- **`CokernelClassInv` from a nonzero pairing**: `N ⊗ A → i^*L` nonzero between invertible
modules of equal degree (`deg N = deg K - deg D`, `deg i^*L = deg K` by G1) is an isomorphism
(Stacks 0B40), so `[N] + [A] = [i^*L]`. -/
theorem cokernelClassInv_of_pairing (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (H : CokernelPairing X L) : CokernelClassInv X L := by
  intro t _ _ _ _ D K s hKc hD hs N hN ⟨eN⟩
  obtain ⟨γ, hγ⟩ := H t D K s hKc hD hs N hN ⟨eN⟩
  obtain ⟨hM, hMK⟩ := divisorClass_canonical_eq_restriction X hdim L hamp n hh0 t K hKc
  let A := Stacks.Picard.picardRepresentative
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace
      (divisorClass (curveOf X L t) D)
  have hA : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property A.obj :=
    A.property
  have hAcl : Stacks.SheafOfModules.picardClass _ _ A.obj hA = divisorClass (curveOf X L t) D :=
    Stacks.Picard.classOf_picardRepresentative _ _
  have hNA : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (curveTensor N A.obj) :=
    Stacks.Cohomology.Generators.isInvertible_tensorSheaf_of_isInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace N A.obj
      hN hA
  have hsum : (Stacks.SheafOfModules.picardClass _ _ N hN : Stacks.Picard.ofScheme
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) +
      (Stacks.SheafOfModules.picardClass _ _ A.obj hA : Stacks.Picard.ofScheme
          (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) =
      (Stacks.SheafOfModules.picardClass _ _ (curveTensor N A.obj) hNA :
        Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) :=
    Scheme.picardClass_tensorSheaf (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme N
        A.obj hN hA hNA
  have hNag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).1 hN
  have hNAag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2
      (curveTensor N A.obj) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hNA
  have hMag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (curveι L t)).obj L) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hM
  have hdC := topologicalKrullDim_le_one (curveOf X L t)
  -- degrees
  have hdN := invertibleCurveDegree_of_cokernel X hdim L hamp n hh0 t D K s hs.1 hKc N eN
  have hpd : ∀ (M : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (hM' : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property M),
          Stacks.Picard.picardDegree (curveOf X L t) hdC
        (Stacks.SheafOfModules.picardClass _ _ M hM') =
            invertibleCurveDegree ℂ (curveOf X L t) hdC M :=
    fun M hM' => (Stacks.Picard.picardDegree_apply _ _ _).trans
      (Stacks.Picard.picardDegreeFun_picardClass (curveOf X L t) hdC M hM')
  have hdeg : invertibleCurveDegree ℂ (curveOf X L t) hdC (curveTensor N A.obj) =
      invertibleCurveDegree ℂ (curveOf X L t) hdC
          ((Scheme.Modules.pullback (curveι L t)).obj L) := by
    have hdM : invertibleCurveDegree ℂ (curveOf X L t) hdC
        ((Scheme.Modules.pullback (curveι L t)).obj L) = divDeg K :=
      (hpd _ hM).symm.trans ((congrArg (Stacks.Picard.picardDegree (curveOf X L t) hdC) hMK).trans
        (picardDegree_divisorClass _ K))
    have hdA : Stacks.Picard.picardDegree (curveOf X L t) hdC
        (Stacks.SheafOfModules.picardClass _ _ A.obj hA) = divDeg D :=
      (congrArg (Stacks.Picard.picardDegree (curveOf X L t) hdC) hAcl).trans
        (picardDegree_divisorClass _ D)
    rw [hdM, ← hpd _ hNA, ← hsum, map_add, hpd _ hN, hdN, hdA]
    ring
  have hiso : IsIso γ := isIso_of_invertibleCurveDegree_eq_of_hom_ne_zero ℂ (curveOf X L t) hdC
    _ _ γ hγ hdeg
  refine ⟨hM, ?_⟩
  rw [← hAcl, hsum]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hNA hM).2 ⟨@asIso _ _ _ _ γ hiso⟩

end CanSeq
end AbelianPetri

namespace AbelianPetri

/-- The named statements left about `(X, L, n)`, the cokernel's class from a pairing. -/
def SurfaceBackground60 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelPairing X L ∧ BaseLocus X L n ∧ Sard.ExistsBNPieces X L n ∧
    Sard.LineBundleH0 X L ∧ Sard.Pareschi18NormalSpan X L n

/-- **The thesis's theorem from 7 named statements**, the class of `N` from a pairing. -/
theorem mainTheorem_of_60 (hdeg : Sard.DegreeBound) (hT : Sard.TrivialH0)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground60 X L n) :
    MainTheorem :=
  mainTheorem_of_59 hdeg hT fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hb, hP, hL, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨CanSeq.cokernelClassInv_of_pairing X hdim L hamp n hh0 hc, hb, hP, hL, hp⟩

end AbelianPetri
