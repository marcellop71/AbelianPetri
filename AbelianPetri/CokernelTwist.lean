/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardBN

/-!
# The class of `N` through a twist by `N⁻¹`

With `B = i^*L ⊗ N⁻¹`, a nonzero map `𝒪_X^h → i_*B` killing `E^∨ = ker(ev)` gives a nonzero
`A → B` (`exists_ne_zero_of_comp_kernel`: `i_*` is fully faithful), an isomorphism by equal
degrees (Stacks 0B40), so `[A] = [L|_C] - [N]` (`cokernelClassInv_of_twistMap`). Such a map comes
from a family `φ_k : N → i^*L` (`twistFamilyMap`, `twistMap_of_family`). What is left is that
family (`TwistFamily`). `SurfaceBackground63`, `mainTheorem_of_63`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace CanSeq

/-- `M ⊗ N^{⊗ -1}` on a scheme. -/
noncomputable abbrev twistInv {C : Scheme.{0}} (M N : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] : C.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨C.toRingedSpace.presheaf, C.toRingedSpace.IsSheaf⟩).obj
    M).obj (Stacks.SheafOfModules.Invertible.tensorPowerModule N (-1))

/-- `evalMap` typed in `X.Modules`. -/
noncomputable abbrev evalMapX {Y : Scheme.{0}} {P : Y.Modules} {h : ℕ} (s : Fin h → P.sections) :
    trivialSheaf Y h ⟶ P :=
  P.freeHomEquiv.symm s

/-- **A map out of a free module killing the kernel of an epimorphism onto a direct image gives a
map out of the curve module**: `i_*` is fully faithful. -/
theorem exists_ne_zero_of_comp_kernel {Y C : Scheme.{0}} (i : C ⟶ Y) [IsClosedImmersion i] {h : ℕ}
    (A B : C.Modules) (ev : trivialSheaf Y h ⟶ (Scheme.Modules.pushforward i).obj A) [Epi ev]
    (Φ : trivialSheaf Y h ⟶ (Scheme.Modules.pushforward i).obj B)
    (hΦ : kernel.ι ev ≫ Φ = 0) (hΦ0 : Φ ≠ 0) : ∃ γ : A ⟶ B, γ ≠ 0 := by
  have hex : (ShortComplex.mk (kernel.ι ev) ev (kernel.condition ev)).Exact :=
    ShortComplex.exact_kernel ev
  have hc := hex.gIsCokernel
  let d : (Scheme.Modules.pushforward i).obj A ⟶ (Scheme.Modules.pushforward i).obj B :=
    hc.desc (CokernelCofork.ofπ Φ hΦ)
  have hd : ev ≫ d = Φ := hc.fac (CokernelCofork.ofπ Φ hΦ) WalkingParallelPair.one
  have hfull := Stacks.ClosedImmersion.full_pushforward i
  refine ⟨(Scheme.Modules.pushforward i).preimage d, fun h0 => hΦ0 ?_⟩
  have h1 : d = 0 := by
    rw [← (Scheme.Modules.pushforward i).map_preimage d, h0]
    exact Functor.map_zero _ _ _
  rw [← hd, h1, comp_zero]

/-- **The gap, twisted by `N^{-1}`**: a nonzero `𝒪_X^h → i_*(i^*L ⊗ N^{-1})` vanishing on `E^∨`
(classically: `e_k ↦ s_k`, through `A ≅ i^*L ⊗ N^{-1}`). -/
def TwistMap (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      [SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 N],
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ Φ : trivialSheaf X.left (h0 (curveOf X L t) D) ⟶ (Scheme.Modules.pushforward (curveι L t)).obj
        (twistInv ((Scheme.Modules.pullback (curveι L t)).obj L) N),
      kernel.ι (evalMapX s) ≫ Φ = 0 ∧ Φ ≠ 0

/-- **`CokernelClassInv` from `TwistMap`**: the nonzero `A → i^*L ⊗ N^{-1}` is an isomorphism
(equal degrees `deg D = deg K - (deg K - deg D)`, Stacks 0B40), so `[A] = [i^*L] - [N]`. -/
theorem cokernelClassInv_of_twistMap (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (H : TwistMap X L) : CokernelClassInv X L := by
  intro t _ _ _ _ D K s hKc hD hs N hN ⟨eN⟩
  have hNag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).1 hN
  obtain ⟨Φ, hΦ, hΦ0⟩ := H t D K s hKc hD hs N ⟨eN⟩
  have hepi : Epi (evalMapX s) := hs.1
  obtain ⟨γ, hγ⟩ := @exists_ne_zero_of_comp_kernel _ _ (curveι L t) _ _ _ _ (evalMapX s) hepi Φ hΦ hΦ0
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
  have hAag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 A.obj :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hA
  have hMag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (curveι L t)).obj L) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hM
  have hBag := isInvertible_tensorSheaf_tensorPowerModule_neg_one
    ((Scheme.Modules.pullback (curveι L t)).obj L) N
  have hB : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (twistInv ((Scheme.Modules.pullback (curveι L t)).obj L) N) :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hBag
  have hdC := topologicalKrullDim_le_one (curveOf X L t)
  have hpd : ∀ (M : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (hM' : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property M),
      Stacks.Picard.picardDegree (curveOf X L t) hdC
        (Stacks.SheafOfModules.picardClass _ _ M hM') = invertibleCurveDegree ℂ (curveOf X L t) hdC M :=
    fun M hM' => (Stacks.Picard.picardDegree_apply _ _ _).trans
      (Stacks.Picard.picardDegreeFun_picardClass (curveOf X L t) hdC M hM')
  have hdN := invertibleCurveDegree_of_cokernel X hdim L hamp n hh0 t D K s hs.1 hKc N eN
  have hdM : invertibleCurveDegree ℂ (curveOf X L t) hdC
      ((Scheme.Modules.pullback (curveι L t)).obj L) = divDeg K :=
    (hpd _ hM).symm.trans ((congrArg (Stacks.Picard.picardDegree (curveOf X L t) hdC) hMK).trans
      (picardDegree_divisorClass _ K))
  have hdA : invertibleCurveDegree ℂ (curveOf X L t) hdC A.obj = divDeg D :=
    (hpd _ hA).symm.trans ((congrArg (Stacks.Picard.picardDegree (curveOf X L t) hdC) hAcl).trans
      (picardDegree_divisorClass _ D))
  have hdB := invertibleCurveDegree_tensorSheaf_tensorPowerModule_neg_one ℂ (curveOf X L t) hdC N
    ((Scheme.Modules.pullback (curveι L t)).obj L)
  have hdeg : invertibleCurveDegree ℂ (curveOf X L t) hdC A.obj =
      invertibleCurveDegree ℂ (curveOf X L t) hdC
        (twistInv ((Scheme.Modules.pullback (curveι L t)).obj L) N) := by
    rw [hdA, hdB, hdM, hdN]; ring
  have hiso : IsIso γ := isIso_of_invertibleCurveDegree_eq_of_hom_ne_zero ℂ (curveOf X L t) hdC
    _ _ γ hγ hdeg
  -- classes
  have hAB : (Stacks.SheafOfModules.picardClass _ _ A.obj hA :
      Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) =
      Stacks.SheafOfModules.picardClass _ _ _ hB :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hA hB).2 ⟨@asIso _ _ _ _ γ hiso⟩
  have hNi : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (Stacks.SheafOfModules.Invertible.tensorPowerModule N (-1)) :=
    @Stacks.SheafOfModules.Invertible.tensorPower_isInvertible _ _ _ _ _ _ _ N hN (-1)
  have hsum : (Stacks.SheafOfModules.picardClass _ _ _ hM :
      Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) +
      (Stacks.SheafOfModules.picardClass _ _ _ hNi :
        Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) =
      Stacks.SheafOfModules.picardClass _ _ _ hB :=
    Scheme.picardClass_tensorSheaf _ _ _ hM hNi hB
  have hneg : (Stacks.SheafOfModules.picardClass _ _ _ hNi :
      Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) =
      -Stacks.SheafOfModules.picardClass _ _ N hN :=
    @Stacks.SheafOfModules.picardClass_tensorPower_neg_one _ _ _ _ _ _ _ N hN
  refine ⟨hM, ?_⟩
  rw [← hAcl, hAB, ← hsum, hneg]
  exact (add_left_comm _ _ _).trans ((congrArg _ (add_neg_cancel _)).trans (add_zero _))

section Family

variable {Y C : Scheme.{0}} (i : C ⟶ Y)

/-- `ψ_φ : 𝒪_C → M ⊗ N^{-1}`, the section attached to `φ : N → M`. -/
noncomputable def twistSection {N M : C.Modules}
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] (φ : N ⟶ M) :
    structureModule C ⟶ twistInv M N :=
  (twistInv M N).unitHomEquiv.symm (tensorInverseHomSection N M φ)

theorem twistSection_ne_zero {N M : C.Modules}
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] (φ : N ⟶ M) (hφ : φ ≠ 0) :
    twistSection φ ≠ 0 := by
  intro h0
  apply eval_top_tensorInverseHomSection_ne_zero N M φ hφ
  have h1 : tensorInverseHomSection N M φ =
      (twistInv M N).unitHomEquiv (0 : structureModule C ⟶ twistInv M N) :=
    ((twistInv M N).unitHomEquiv.apply_symm_apply _).symm.trans
      (congrArg (twistInv M N).unitHomEquiv h0)
  rw [h1]
  rfl

/-- `𝒪_Y → i_* 𝒪_C`. -/
noncomputable abbrev unitToPush : structureModule Y ⟶
    (Scheme.Modules.pushforward i).obj (structureModule C) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

/-- **The map `𝒪_Y^h → i_*(M ⊗ N^{-1})` of a family `φ_k : N → M`**: `e_k ↦ ψ_{φ_k}`. -/
noncomputable def twistFamilyMap {h : ℕ} {N M : C.Modules}
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] (φ : Fin h → (N ⟶ M)) :
    trivialSheaf Y h ⟶ (Scheme.Modules.pushforward i).obj (twistInv M N) :=
  Sigma.desc (f := fun _ : Fin h => structureModule Y) fun k =>
    unitToPush i ≫ (Scheme.Modules.pushforward i).map (twistSection (φ k))

theorem twistFamilyMap_ne_zero {h : ℕ} {N M : C.Modules}
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] (φ : Fin h → (N ⟶ M))
    (k : Fin h) (hk : φ k ≠ 0) : twistFamilyMap i φ ≠ 0 := by
  intro h0
  have hθ : unitToPush i ≫ (Scheme.Modules.pushforward i).map (twistSection (φ k)) = 0 :=
    (Sigma.ι_comp_desc (f := fun _ : Fin h => structureModule Y) (fun k =>
      unitToPush i ≫ (Scheme.Modules.pushforward i).map (twistSection (φ k))) k).symm.trans
      ((congrArg (Sigma.ι (fun _ : Fin h => structureModule Y) k ≫ ·) h0).trans comp_zero)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let : (SheafOfModules.pushforward i.toRingCatSheafHom).IsRightAdjoint := adj.isRightAdjoint
  let p : (Scheme.Modules.pullback i).obj (structureModule Y) ⟶ structureModule C :=
    SheafOfModules.pullbackObjUnitToUnit i.toRingCatSheafHom
  have hp : adj.homEquiv _ _ p = unitToPush i :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hu : adj.homEquiv _ _ (p ≫ twistSection (φ k)) = 0 :=
    (adj.homEquiv_naturality_right _ _).trans ((congrArg (· ≫ _) hp).trans hθ)
  have hz : adj.homEquiv (structureModule Y) (twistInv M N) 0 = 0 := by
    rw [adj.homEquiv_unit, Functor.map_zero, comp_zero]
  have h1 : p ≫ twistSection (φ k) = 0 := (adj.homEquiv _ _).injective (hu.trans hz.symm)
  have : (TopologicalSpace.Opens.map i.base).Final :=
    Functor.final_of_exists_of_isFiltered _ (fun _ => ⟨⊤, ⟨homOfLE le_top⟩⟩)
      (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)
  have hiso : IsIso (SheafOfModules.pullbackObjUnitToUnit i.toRingCatSheafHom) := inferInstance
  have hep : Epi p := @IsIso.epi_of_iso _ _ _ _ _ hiso
  exact twistSection_ne_zero (φ k) hk ((cancel_epi p).1 (h1.trans comp_zero.symm))

end Family

/-- **The gap, as a family**: maps `φ_k : N → i^*L`, not all zero, whose twisted family
`e_k ↦ ψ_{φ_k}` vanishes on `E^∨` (classically `φ_k` pairs with `s_k`, and `Σ v_k s_k = 0` for
`v ∈ E^∨`). -/
def TwistFamily (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      [SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 N],
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ (φ : Fin (h0 (curveOf X L t) D) → (N ⟶ (Scheme.Modules.pullback (curveι L t)).obj L)),
      (∃ k, φ k ≠ 0) ∧ kernel.ι (evalMapX s) ≫ twistFamilyMap (curveι L t) φ = 0

theorem twistMap_of_family (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (H : TwistFamily X L) :
    TwistMap X L := by
  intro t _ _ _ _ D K s hKc hD hs N _ hN
  obtain ⟨φ, ⟨k, hk⟩, hrel⟩ := H t D K s hKc hD hs N hN
  exact ⟨_, hrel, twistFamilyMap_ne_zero (curveι L t) φ k hk⟩

end CanSeq
end AbelianPetri

namespace AbelianPetri

/-- The named statements left about `(X, L, n)`, the cokernel's class from a family of maps. -/
def SurfaceBackground63 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.TwistFamily X L ∧ BasePointsClosed X L ∧ BaseLengthBound X L n ∧
    KLTranslations X L n ∧ Sard.LinearIsDirection X L n ∧ Sard.ExistsPiecesWithTangents X L n ∧
    Sard.Pareschi18NormalSpan X L n

/-- **The thesis's theorem from 8 named statements**, the class of `N` from `TwistFamily`. -/
theorem mainTheorem_of_63 (hT : Sard.TrivialH0)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground63 X L n) :
    MainTheorem :=
  mainTheorem_of_50 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hcl, hlen, hK, hA, hP, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨chiEndFormula X hdim L hamp n hn hh0 hNS,
      CanSeq.cokernelOnCurve_of_class X hdim L (CanSeq.cokernelClass_of_inv X hdim L
        (CanSeq.cokernelClassInv_of_twistMap X hdim L hamp n hh0
          (CanSeq.twistMap_of_family X L hc))),
      infinitesimalCriterion_of_corollary19 (Sard.corollary19_of_round2
        (smoothGenerically_of_bertiniInput X hdim L hamp n hn hh0
          (bertiniInput_of X hdim L hamp n hh0 (baseLocus_of X L n hcl hlen hK).1
            (baseLocus_of X L n hcl hlen hK).2)) Sard.Deg.degreeBound
        (Sard.existsBNPieces_of hA hP) (Sard.lineBundleH0 X L) hT hp)⟩

end AbelianPetri
