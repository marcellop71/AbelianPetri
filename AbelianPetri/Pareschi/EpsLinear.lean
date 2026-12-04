/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.EpsRel

/-!
# `LinearEpsModule`, from `ProjMapMono`

`Pε = pr_* ι_* A_ε` (`EpsPush`), `t· = -(q ≫ s'· ≫ m ▷ L)` on it (`relation`, from B2 on
`X[ε]` for `t + εs'`, pushed forward along `pr` through `projMap`, mono by `ProjMapMono`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance elModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance elModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace EpsLinear

open Stacks.Zeta Costr InfBN SplitBuild TorPart Deform GenTwist EpsRel EpsSeqZ EpsPush Sard EpsSeq

/-- **Named (general): the projection map is mono for an invertible `L`**
(`h_*B ⊗ L → h_*(B ⊗ h^*L)`; Stacks Tag 0B54 for a dualizable object, proved there abstractly as
`MonoidalProjectionFormula.isIso_projectionFormulaMap_of_exactPairing`, not yet for
`sheafTensorMonoidal` and `Scheme.Modules.pullback`). -/
def ProjMapMono : Prop :=
  ∀ {Z W : Scheme.{0}} (h : Z ⟶ W) (L : W.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property L]
    (B : Z.Modules), Mono (projMap h L B)

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
  {t : Γ(L, ⊤)}

omit [GrpObj X] in
/-- **`t = -ε s'` on `Pε`**, before identifying the ends. -/
theorem rel0 (hPM : ProjMapMono) (ht : t ≠ 0) (s' : Γ(L, ⊤)) (σ σ' : L.sections)
    (hσ : σ.eval (op ⊤) = t) (hσ' : σ'.eval (op ⊤) = s')
    (Aε : (linearDeform ht s').Z.Modules) [Aε.IsQuasicoherent] :
    AbelianPetri.Tor.tw L σ ((F (linearDeform ht s')).obj Aε) =
      -((F (linearDeform ht s')).map (π1 (gε (linearDeform ht s')) Aε ≫
          mulMap (gε (linearDeform ht s')) Aε) ≫
        AbelianPetri.Tor.tw L σ' ((F (linearDeform ht s')).obj Aε)) := by
  let fst := pullback.fst X.hom dualStructure
  let L' := Sard.epsBundle X L
  have : AlgebraicGeometry.SheafOfModules.IsInvertible (Xeps X).sheaf.obj
      (Xeps X).ringCatSheaf.property L' := isInvertible_pullbackObj fst L
  let B := (Scheme.Modules.pushforward (linearDeform ht s').ι).obj Aε
  let at' : 𝟙_ X.left.Modules ⟶ L := L.unitHomEquiv.symm σ
  let as' : 𝟙_ X.left.Modules ⟶ L := L.unitHomEquiv.symm σ'
  let bt : 𝟙_ _ ⟶ L' := inv (nu fst) ≫ (Scheme.Modules.pullback fst).map at'
  let bs : 𝟙_ _ ⟶ L' := inv (nu fst) ≫ (Scheme.Modules.pullback fst).map as'
  let ae : 𝟙_ _ ⟶ L' := bt + bs ≫ globalSmul (epsX X) L'
  have hat : at'.app ⊤ (one1 _) = t := by
    rw [← hσ]; exact congrArg (fun x => x.eval (op ⊤)) (L.unitHomEquiv.apply_symm_apply σ)
  have has : as'.app ⊤ (one1 _) = s' := by
    rw [← hσ']; exact congrArg (fun x => x.eval (op ⊤)) (L.unitHomEquiv.apply_symm_apply σ')
  have hbt : bt.app ⊤ (one1 _) = pullbackGlobalSections fst L t :=
    (bridge fst L at').trans (by rw [hat])
  have hbs : bs.app ⊤ (one1 _) = pullbackGlobalSections fst L s' :=
    (bridge fst L as').trans (by rw [has])
  have hσe : (L'.unitHomEquiv ae).eval (op ⊤) = epsSection X L t s' := by
    change ae.app ⊤ (one1 _) = _
    have hadd : ae.app ⊤ (one1 _) =
        bt.app ⊤ (one1 _) + (globalSmul (epsX X) L').app ⊤ (bs.app ⊤ (one1 _)) := rfl
    rw [hadd, globalSmul_app_top, hbt, hbs]
    rfl
  have h0 := tw_push_zero' L' (epsSection X L t s') (L'.unitHomEquiv ae) hσe Aε
  have hsa : L'.unitHomEquiv.symm (L'.unitHomEquiv ae) = ae := Equiv.symm_apply_apply _ _
  have h0' : (ρ_ B).inv ≫ B ◁ ae = 0 := by rw [← hsa]; exact h0
  have hdec : (ρ_ B).inv ≫ B ◁ ae = ((ρ_ B).inv ≫ B ◁ bt) +
      globalSmul (epsX X) B ≫ ((ρ_ B).inv ≫ B ◁ bs) := by
    change (ρ_ B).inv ≫ B ◁ (bt + bs ≫ globalSmul (epsX X) L') = _
    rw [whiskerLeft_add, MonoidalCategory.whiskerLeft_comp B bs (globalSmul (epsX X) L'),
      whiskerLeft_globalSmul,
      Preadditive.comp_add, ← Category.assoc ((ρ_ B).inv) (B ◁ bs), comp_globalSmul]
  have hTt : (Scheme.Modules.pushforward fst).map ((ρ_ B).inv ≫ B ◁ bt) =
      AbelianPetri.Tor.tw L σ ((Scheme.Modules.pushforward fst).obj B) ≫ projMap fst L B :=
    projTwist_of_pullbackTwist fst L at' bt (fun M => GenTwist.pullback_tw fst M L at') B
  have hTs : (Scheme.Modules.pushforward fst).map ((ρ_ B).inv ≫ B ◁ bs) =
      AbelianPetri.Tor.tw L σ' ((Scheme.Modules.pushforward fst).obj B) ≫ projMap fst L B :=
    projTwist_of_pullbackTwist fst L as' bs (fun M => GenTwist.pullback_tw fst M L as') B
  have hbase : (linearDeform ht s').ι.appTop (epsX X) =
      baseTop (gε (linearDeform ht s')) DualNumber.eps := by
    simp only [baseTop, epsX, gε, Scheme.Hom.comp_appTop]
    rfl
  have hE : (Scheme.Modules.pushforward fst).map (globalSmul (epsX X) B) =
      (F (linearDeform ht s')).map (π1 (gε (linearDeform ht s')) Aε ≫
        mulMap (gε (linearDeform ht s')) Aε) := by
    rw [pushforward_globalSmul, hbase, π1_mulMap]
    rfl
  have h1 := congrArg (Scheme.Modules.pushforward fst).map h0'
  rw [hdec, Functor.map_add, Functor.map_zero, hTt,
    Functor.map_comp (Scheme.Modules.pushforward fst) (globalSmul (epsX X) B), hTs, hE,
    ← Category.assoc, ← Preadditive.add_comp] at h1
  have := hPM fst L B
  have h2 := (cancel_mono (projMap fst L B)).1 (h1.trans (zero_comp).symm)
  exact eq_neg_of_add_eq_zero_left h2

variable [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  [hN : AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

omit [GrpObj X] [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] hN in
/-- **The relation after identifying the ends**, for any first-order deformation. -/
theorem relation_of (v : EmbeddedFirstOrder X L t) (Aε : v.Z.Modules) [Aε.IsQuasicoherent]
    (e : (Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D) (σ σ' : L.sections)
    (h : AbelianPetri.Tor.tw L σ ((F v).obj Aε) =
      -((F v).map (π1 (gε v) Aε ≫ mulMap (gε v) Aε) ≫ AbelianPetri.Tor.tw L σ' ((F v).obj Aε))) :
    AbelianPetri.Tor.tw L σ ((F v).obj Aε) =
      -(qX v Aε D e ≫ AbelianPetri.Tor.tw L σ' (pushedLineBundle L t D) ≫ mX v Aε D e ▷ L) := by
  rw [h]
  congr 1
  let k : pushedLineBundle L t D ⟶ (F v).obj (quo1 (gε v) Aε) :=
    (EpsPush.cX v Aε D e).inv ≫ (F v).map (e1 v Aε).inv
  have hq : (F v).map (π1 (gε v) Aε) = qX v Aε D e ≫ k := by
    simp only [qX, k, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      Category.comp_id]
  have hmk : mX v Aε D e = k ≫ (F v).map (mulMap (gε v) Aε) := by
    simp only [mX, k, Category.assoc, Functor.map_comp]
  rw [Functor.map_comp, hq, hmk, Category.assoc, Category.assoc,
    ← AbelianPetri.Tor.tw_naturality, comp_whiskerRight,
    ← Category.assoc (AbelianPetri.Tor.tw L σ' _) (k ▷ L), AbelianPetri.Tor.tw_naturality L σ' k]
  simp only [k, Category.assoc]

omit [GrpObj X] hN in
theorem linearEpsModule (hPM : ProjMapMono)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) :
    LinearEpsModule L t D s := by
  intro ht s' hext σ σ' hσ hσ'
  obtain ⟨Aε, hA, ⟨e⟩, hrank⟩ := hext
  have : Aε.IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule Aε
  have : Stacks.SheafOfModules.IsInvertible (linearDeform ht s').Z.presheaf
      (linearDeform ht s').Z.ringCatSheaf.property Aε := hA
  have : Flat (gε (linearDeform ht s')) := (linearDeform ht s').flat
  obtain ⟨hm, hex⟩ := mono_exact (linearDeform ht s') Aε D e
  obtain ⟨sε, hsε⟩ := Plumb.exists_lift_free X.hom (qX (linearDeform ht s') Aε D e)
    (surjective_h0_qX (linearDeform ht s') Aε D e hA hrank) (evSeq L t D s).g
  exact ⟨_, mX _ Aε D e, qX _ Aε D e, mX_qX _ Aε D e, sε, hm, hex, hsε,
    relation_of D _ Aε e σ σ' (rel0 hPM ht s' σ σ' hσ hσ' Aε)⟩

end EpsLinear
end AbelianPetri
