/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.TwistEpi
import AbelianPetri.Pareschi.TwistPf
import AbelianPetri.Pareschi.LinearSplit
import AbelianPetri.Pareschi.TransEps

/-!
# `TranslationTwist`, proved

`TransEps.TranslationTwist L t D ξ` for every `ξ`, hence `TranslationEpsSplit (nTrans L t)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped MonObj

noncomputable local instance twisttModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance twisttModulesSymmetric (X : Scheme.{0}) :
    SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace TwistProof

open Stacks.Zeta Costr InfBN Linear SplitBuild TorPart Deform GenTwist EpsRel EpsSeqZ EpsPush
  EpsLinear Sard EpsSeq

theorem asm_assoc {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {P G B L : 𝒞}
    (l : P ⟶ G) (q : G ⟶ B) (d : B ⟶ B ⊗ L) (m : B ⟶ G) (l' : G ⟶ P) :
    l ≫ (q ≫ d ≫ m ▷ L) ≫ l' ▷ L = (l ≫ q) ≫ d ≫ (m ≫ l') ▷ L := by
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]

section Top

variable {C Z : Scheme.{0}} (j : C ⟶ Z)

theorem homEquiv_nu_top {N : C.Modules} (c' : 𝟙_ C.Modules ⟶ N) :
    (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _) (nu j ≫ c')).app ⊤ (one1 Z) =
      c'.app ⊤ (one1 C) := by
  have hν : (nu j).app ⊤ (pullbackGlobalSections j (𝟙_ Z.Modules) (one1 Z)) = one1 C := by
    rw [pgs_eq]
    exact Stacks.PullbackTensorCoherence.pullbackUnitComparison_oneSec _ (op ⊤)
  rw [Adjunction.homEquiv_unit]
  refine Eq.trans ?_ (congrArg (fun y => c'.app ⊤ y) hν)
  rw [pgs_eq']
  rfl

end Top

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
variable (L) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [hN : AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]
  [Flat (curveOf X L t)]

omit [GrpObj X] [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] hN [Flat (curveOf X L t)]
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- A map `𝒪_C → N_C` is `uMap` of its value at `1`. -/
theorem uMap_of_top (ψ : 𝟙_ _ ⟶ normalBundle L t) (w : Γ(normalBundle L t, ⊤))
    (hψ : ψ.app ⊤ (one1 _) = w) :
    ψ = uMap L t
      ((cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom w) := by
  let : Linear ℂ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
    modulesLinear ℂ (Over.mk (curveOf X L t))
  apply
      (CurveDuality.unitHomCohomologyZeroLinearEquiv ℂ (curveOf X L t) (normalBundle L t)).injective
  rw [uMap, LinearEquiv.apply_symm_apply]
  apply (R2.h0Equiv (curveOf X L t) (normalBundle L t)).injective
  rw [PullTw.h0Equiv_zeroLinearIso_inv]
  have key : ∀ ψ, R2.h0Equiv (curveOf X L t) (normalBundle L t)
      (CurveDuality.unitHomCohomologyZeroLinearEquiv ℂ (curveOf X L t) (normalBundle L t) ψ) =
      CurveDuality.unitHomLinearEquiv ℂ (curveOf X L t) (normalBundle L t) ψ := fun ψ => by
    unfold R2.h0Equiv CurveDuality.unitHomCohomologyZeroLinearEquiv
    exact LinearEquiv.apply_symm_apply _ _
  exact (key _).trans hψ

omit [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] hN [Flat (curveOf X L t)]
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- **On `C[ε]`:** `g^*t· = restriction ≫ j_*(v·) ≫ projMap⁻¹ ≫ (ε-inclusion) ▷ M`, with `v ↦ nTrans
ξ`. -/
theorem zlevel (ξ : TangentVector X) (Aε : (pullback (curveOf X L t) dualStructure).Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback (curveOf X L t) dualStructure).sheaf.obj
      (pullback (curveOf X L t) dualStructure).ringCatSheaf.property Aε]
    (mu : (Scheme.Modules.pushforward (closedC L t)).obj
      ((Scheme.Modules.pullback (closedC L t)).obj Aε) ⟶ Aε)
    (hmu : (Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).unit.app Aε ≫ mu =
      globalSmul (epsY L t) Aε)
    (a : 𝟙_ X.left.Modules ⟶ L) (ha : a.app ⊤ (one1 _) = t)
    [IsIso (projMap (closedC L t) (transBundle L t ξ)
      ((Scheme.Modules.pullback (closedC L t)).obj Aε))] :
    ∃ c' : 𝟙_ _ ⟶ (Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ),
      c' ≫ (phi (closedC L t) (transMap L t ξ) (curveι L t) (closedC_transMap L t ξ) L).hom =
        uMap L t (nTrans L t ξ) ∧
      (ρ_ Aε).inv ≫ Aε ◁ (inv (nu (transMap L t ξ)) ≫
          (Scheme.Modules.pullback (transMap L t ξ)).map a) =
        (Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).unit.app Aε ≫
          (Scheme.Modules.pushforward (closedC L t)).map ((ρ_ _).inv ≫ _ ◁ c') ≫
          inv (projMap (closedC L t) (transBundle L t ξ)
            ((Scheme.Modules.pullback (closedC L t)).obj Aε)) ≫ mu ▷ _ := by
  obtain ⟨⟨hz1, h1⟩, hepi, ⟨hz2, h2⟩⟩ := epsExact L t ξ
  have := hepi
  obtain ⟨iota, hι, -, -⟩ := exists_eps_factor _ _ hz1 h1 hz2 h2
  obtain ⟨v, hu, hv⟩ := nTrans_spec L t (epsExact L t) ξ
  have hv' := hv iota hι
  let c' : 𝟙_ _ ⟶ (Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ) :=
    homOfTop _ v
  have hc'1 : c'.app ⊤ (one1 _) = v := homOfTop_top _ v
  have : Epi (Aε ◁ unitC L t ξ) := epi_whiskerLeft Aε (unitC L t ξ)
  refine ⟨c', ?_, ?_⟩
  · rw [hu]
    apply uMap_of_top
    change ((phi (closedC L t) (transMap L t ξ) (curveι L t) (closedC_transMap L t ξ) L).hom).app ⊤
      (c'.app ⊤ (one1 _)) = _
    rw [hc'1]
    rfl
  · have hι' : (Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).unit.app
        (transBundle L t ξ) ≫ iota = globalSmul (epsY L t) (transBundle L t ξ) :=
      hι.trans (globalSmulCenter_app _ _)
    have key := eps_twist (closedC L t) Aε (transBundle L t ξ) (epsY L t) mu iota hmu hι' c'
    have hc : ((Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).homEquiv _ _)
        (nu (closedC L t) ≫ c') ≫ iota =
        inv (nu (transMap L t ξ)) ≫ (Scheme.Modules.pullback (transMap L t ξ)).map a := by
      apply hom_ext_top
      change iota.app ⊤
          ((((Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).homEquiv _ _)
        (nu (closedC L t) ≫ c')).app ⊤ (one1 _)) =
        (inv (nu (transMap L t ξ)) ≫ (Scheme.Modules.pullback (transMap L t ξ)).map
            a).app ⊤ (one1 _)
      rw [homEquiv_nu_top, hc'1, hv', bridge, ha]
    rw [← hc]
    exact key

omit [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] hN
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
theorem ι_fst (ξ : TangentVector X) :
    (translationDeform L t ξ).ι ≫ pullback.fst X.hom dualStructure = transMap L t ξ :=
  Category.assoc _ _ _

omit [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] hN
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
theorem gε_eq (ξ : TangentVector X) :
    gε (translationDeform L t ξ) = pullback.snd (curveOf X L t) dualStructure := by
  change (curveEps L t ≫ ξ.translate) ≫ pullback.snd X.hom dualStructure = _
  rw [Category.assoc, shear_snd, curveEps, pullback.lift_snd]

/-- `pr_* ι_* ≅ g_*` for the translation. -/
noncomputable abbrev lam (ξ : TangentVector X) :
    F (translationDeform L t ξ) ≅ Scheme.Modules.pushforward (transMap L t ξ) :=
  Scheme.Modules.pushforwardComp (translationDeform L t ξ).ι (pullback.fst X.hom dualStructure) ≪≫
    Scheme.Modules.pushforwardCongr (ι_fst L t ξ)

omit [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] hN in
/-- **`TranslationTwist`, proved.** -/
theorem translationTwist (ξ : TangentVector X) : TransEps.TranslationTwist L t D ξ := by
  intro σ hσ (Aε : (pullback (curveOf X L t) dualStructure).Modules) _
    (e : (Scheme.Modules.pullback (closedC L t)).obj Aε ≅ lineBundle L t D) hA
  have hAi : AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback (curveOf X L t) dualStructure).sheaf.obj
      (pullback (curveOf X L t) dualStructure).ringCatSheaf.property Aε := hA
  let a : 𝟙_ X.left.Modules ⟶ L := L.unitHomEquiv.symm σ
  have ha : a.app ⊤ (one1 _) = t := by
    rw [← hσ]; exact congrArg (fun x => x.eval (op ⊤)) (L.unitHomEquiv.apply_symm_apply σ)
  let mu : (Scheme.Modules.pushforward (closedC L t)).obj
      ((Scheme.Modules.pullback (closedC L t)).obj Aε) ⟶ Aε :=
    (e1 (translationDeform L t ξ) Aε).inv ≫ mulMap (gε (translationDeform L t ξ)) Aε
  have hbase : baseTop (gε (translationDeform L t ξ)) DualNumber.eps = epsY L t := by
    rw [gε_eq]
    rfl
  have hmu : (Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).unit.app Aε ≫ mu =
      globalSmul (epsY L t) Aε := by
    refine (congrArg (· ≫ mu) (π1_e1 (translationDeform L t ξ) Aε).symm).trans ?_
    refine Eq.trans ?_ ((π1_mulMap (gε (translationDeform L t ξ)) Aε).trans
      (congrArg (fun c => globalSmul c Aε) hbase))
    exact (Category.assoc _ _ _).trans
      (congrArg (π1 (gε (translationDeform L t ξ)) Aε ≫ ·) (Iso.hom_inv_id_assoc _ _))
  have : AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback (curveOf X L t) dualStructure).sheaf.obj
      (pullback (curveOf X L t) dualStructure).ringCatSheaf.property (transBundle L t ξ) :=
    isInvertible_pullbackObj (transMap L t ξ) L
  have : IsIso (projMap (closedC L t) (transBundle L t ξ)
      ((Scheme.Modules.pullback (closedC L t)).obj Aε)) := ProjFormula.isIso_projMap _ _ _
  have : IsIso (projMap (transMap L t ξ) L Aε) := ProjFormula.isIso_projMap _ _ _
  have : IsIso (projMap (curveι L t) L (lineBundle L t D)) := ProjFormula.isIso_projMap _ _ _
  let D' := (Scheme.Modules.pushforward (curveι L t)).map
      ((ρ_ (lineBundle L t D)).inv ≫ lineBundle L t D ◁ uMap L t (nTrans L t ξ)) ≫
    inv (projMap (curveι L t) L (lineBundle L t D))
  obtain ⟨c', hcu, hB⟩ := zlevel L t ξ Aε mu hmu a ha
  have K := twist_asm (closedC L t) (transMap L t ξ) (curveι L t) (closedC_transMap L t ξ) L Aε
    (lineBundle L t D) e mu a c' _ hcu hB
  refine ⟨D', ?_, ?_⟩
  swap
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsIso.inv_hom_id (projMap (curveι L t) L (lineBundle L t D)))).trans
      (Category.comp_id _))).symm
  let A1 := (Scheme.Modules.pullback (closedC L t)).obj Aε
  let κ := kap (closedC L t) (transMap L t ξ) (curveι L t) (closedC_transMap L t ξ)
  let lm := lam L t ξ
  let I : (F (translationDeform L t ξ)).obj ((Scheme.Modules.pushforward (closedC L t)).obj A1) ≅
      (Scheme.Modules.pushforward (curveι L t)).obj (lineBundle L t D) :=
    lm.app ((Scheme.Modules.pushforward (closedC L t)).obj A1) ≪≫ κ.app A1 ≪≫
      (Scheme.Modules.pushforward (curveι L t)).mapIso e
  have hcX : EpsPush.cX (translationDeform L t ξ) Aε D e = I := by
    have h := pushforward_three (translationDeform L t ξ).j (translationDeform L t ξ).ι
      (pullback.fst X.hom dualStructure) (transMap L t ξ) (curveι L t) (ι_fst L t ξ)
      (closedC_transMap L t ξ) (j_ι_fst (translationDeform L t ξ)) A1
    apply Iso.ext
    refine Eq.trans ?_ ((congrArg (· ≫ (Scheme.Modules.pushforward (curveι L t)).map e.hom) h).trans
      (Category.assoc _ _ _))
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  let r := (Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).unit.app Aε
  have hq : qX (translationDeform L t ξ) Aε D e = lm.hom.app Aε ≫
      ((Scheme.Modules.pushforward (transMap L t ξ)).map r ≫
        κ.hom.app A1 ≫ (Scheme.Modules.pushforward (curveι L t)).map e.hom) := by
    have hn : (F (translationDeform L t ξ)).map r ≫ lm.hom.app _ =
        lm.hom.app Aε ≫ (Scheme.Modules.pushforward (transMap L t ξ)).map r := lm.hom.naturality r
    refine (congrArg₂ (· ≫ ·) (congrArg (F (translationDeform L t ξ)).map
      (π1_e1 (translationDeform L t ξ) Aε)) (congrArg Iso.hom hcX)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (κ.hom.app A1 ≫
      (Scheme.Modules.pushforward (curveι L t)).map e.hom)) hn).trans (Category.assoc _ _ _))
  have hm : mX (translationDeform L t ξ) Aε D e =
      ((Scheme.Modules.pushforward (curveι L t)).map e.inv ≫ κ.inv.app A1 ≫
        (Scheme.Modules.pushforward (transMap L t ξ)).map mu) ≫ lm.inv.app Aε := by
    have hn : (Scheme.Modules.pushforward (transMap L t ξ)).map mu ≫ lm.inv.app Aε =
        lm.inv.app _ ≫ (F (translationDeform L t ξ)).map mu := lm.inv.naturality mu
    refine (congrArg (· ≫ (F (translationDeform L t ξ)).map mu) (congrArg Iso.inv hcX)).trans ?_
    change (((Scheme.Modules.pushforward (curveι L t)).map e.inv ≫ κ.inv.app A1) ≫ lm.inv.app _) ≫
      (F (translationDeform L t ξ)).map mu = _
    refine Eq.trans ?_ (congrArg (((Scheme.Modules.pushforward (curveι L t)).map e.inv ≫
      κ.inv.app A1) ≫ ·) hn.symm |>.trans ?_)
    · exact Category.assoc _ _ _
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  have htw : AbelianPetri.Tor.tw L σ ((F (translationDeform L t ξ)).obj Aε) =
      lm.hom.app Aε ≫ ((ρ_ _).inv ≫ _ ◁ a) ≫ lm.inv.app Aε ▷ L := by
    have h1 := AbelianPetri.Tor.tw_comm a (lm.inv.app Aε)
    rw [h1]
    exact (Iso.hom_inv_id_app_assoc lm Aε _).symm
  refine htw.trans ?_
  refine (congrArg (fun k => lm.hom.app Aε ≫ k ≫ lm.inv.app Aε ▷ L) K).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun q m => q ≫ D' ≫ m ▷ L) hq hm).symm
  exact asm_assoc _ _ _ _ _

end TwistProof
end AbelianPetri
