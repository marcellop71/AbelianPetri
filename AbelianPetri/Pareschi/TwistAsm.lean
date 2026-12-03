/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.TwistGen

/-!
# Assembly (general): multiplication by `a` on `g_* A_ε` from the relation on the thickening
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance twistaModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance twistaModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace TwistProof

open TorPart Deform GenTwist EpsRel

variable {C Z W : Scheme.{0}} (j : C ⟶ Z) (g : Z ⟶ W) (i : C ⟶ W) (hji : j ≫ g = i)
  (L : W.Modules)

/-- `g_* j_* ≅ i_*` for `j ≫ g = i`. -/
noncomputable abbrev kap :
    Scheme.Modules.pushforward j ⋙ Scheme.Modules.pushforward g ≅ Scheme.Modules.pushforward i :=
  Scheme.Modules.pushforwardComp j g ≪≫ Scheme.Modules.pushforwardCongr hji

/-- `j^* g^* L ≅ i^* L` for `j ≫ g = i`. -/
noncomputable abbrev phi :
    (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L) ≅
      (Scheme.Modules.pullback i).obj L :=
  (Scheme.Modules.pullbackComp j g).app L ≪≫ (Scheme.Modules.pullbackCongr hji).app L

theorem pushforwardCongr_rfl_hom_app (N : C.Modules) :
    (Scheme.Modules.pushforwardCongr (rfl : j = j)).hom.app N = 𝟙 _ := by
  ext U x
  simp

theorem projMap_comp_of_eq (A : C.Modules) :
    projMap g L ((Scheme.Modules.pushforward j).obj A) ≫
        (Scheme.Modules.pushforward g).map (projMap j ((Scheme.Modules.pullback g).obj L) A) ≫
        (kap j g i hji).hom.app _ ≫
        (Scheme.Modules.pushforward i).map (A ◁ (phi j g i hji L).hom) =
      (kap j g i hji).hom.app A ▷ L ≫ projMap i L A := by
  subst hji
  have h2 : (phi j g (j ≫ g) rfl L).hom = (Scheme.Modules.pullbackComp j g).hom.app L := by
    simp [phi, Scheme.Modules.pullbackCongr]
  have h1 : ∀ N : C.Modules, (kap j g (j ≫ g) rfl).hom.app N =
      (Scheme.Modules.pushforwardComp j g).hom.app N := fun N => by
    simp only [kap, Iso.trans_hom, NatTrans.comp_app]
    rw [pushforwardCongr_rfl_hom_app]
    exact Category.comp_id _
  rw [h1, h1, h2]
  exact projMap_comp j g L A

theorem twist_asm (Aε : Z.Modules) (A : C.Modules)
    (e : (Scheme.Modules.pullback j).obj Aε ≅ A)
    (μ : (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj Aε) ⟶ Aε)
    (a : 𝟙_ W.Modules ⟶ L)
    (c' : 𝟙_ C.Modules ⟶ (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L))
    (u : 𝟙_ C.Modules ⟶ (Scheme.Modules.pullback i).obj L)
    (hcu : c' ≫ (phi j g i hji L).hom = u)
    [IsIso (projMap g L Aε)]
    [IsIso (projMap j ((Scheme.Modules.pullback g).obj L) ((Scheme.Modules.pullback j).obj Aε))]
    [IsIso (projMap i L A)]
    (hB : (ρ_ Aε).inv ≫ Aε ◁ (inv (nu g) ≫ (Scheme.Modules.pullback g).map a) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Aε ≫
        (Scheme.Modules.pushforward j).map ((ρ_ _).inv ≫ _ ◁ c') ≫
        inv (projMap j ((Scheme.Modules.pullback g).obj L) ((Scheme.Modules.pullback j).obj Aε)) ≫
        μ ▷ _) :
    (ρ_ ((Scheme.Modules.pushforward g).obj Aε)).inv ≫ _ ◁ a =
      ((Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Aε) ≫
        (kap j g i hji).hom.app _ ≫ (Scheme.Modules.pushforward i).map e.hom) ≫
      ((Scheme.Modules.pushforward i).map ((ρ_ A).inv ≫ A ◁ u) ≫ inv (projMap i L A)) ≫
      ((Scheme.Modules.pushforward i).map e.inv ≫ (kap j g i hji).inv.app _ ≫
        (Scheme.Modules.pushforward g).map μ) ▷ L := by
  let A1 := (Scheme.Modules.pullback j).obj Aε
  let M := (Scheme.Modules.pullback g).obj L
  let N := (Scheme.Modules.pullback i).obj L
  let κ := kap j g i hji
  let Φ := phi j g i hji L
  let T' : A1 ⟶ A1 ⊗ (Scheme.Modules.pullback j).obj M := (ρ_ A1).inv ≫ A1 ◁ c'
  have hA := projTwist_of_pullbackTwist g L a _ (fun M => GenTwist.pullback_tw g M L a) Aε
  have hC := projMap_comp_of_eq j g i hji L A1
  have hN1 := projMap_natural g L μ
  have hN2 := projMap_natural i L e.inv
  have hκ := κ.hom.naturality T'
  -- (a) `κ⁻¹ ▷ L ≫ P_g = P_i ≫ i_*(A1 ◁ Φ⁻¹) ≫ κ⁻¹ ≫ g_*(Q⁻¹)`
  have hC' : κ.inv.app A1 ▷ L ≫ projMap g L ((Scheme.Modules.pushforward j).obj A1) =
      projMap i L A1 ≫ (Scheme.Modules.pushforward i).map (A1 ◁ Φ.inv) ≫ κ.inv.app _ ≫
        (Scheme.Modules.pushforward g).map (inv (projMap j M A1)) := by
    have h0 : (projMap g L ((Scheme.Modules.pushforward j).obj A1) ≫
        (Scheme.Modules.pushforward g).map (projMap j M A1) ≫ κ.hom.app _ ≫
        (Scheme.Modules.pushforward i).map (A1 ◁ Φ.hom)) ≫
        ((Scheme.Modules.pushforward i).map (A1 ◁ Φ.inv) ≫ κ.inv.app _ ≫
          (Scheme.Modules.pushforward g).map (inv (projMap j M A1))) =
        projMap g L ((Scheme.Modules.pushforward j).obj A1) := by
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc (Scheme.Modules.pushforward i),
        ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
      erw [← Functor.map_comp]
      rw [IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    refine (congrArg (κ.inv.app A1 ▷ L ≫ ·) h0.symm).trans ?_
    rw [hC, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      Iso.inv_hom_id_app, MonoidalCategory.id_whiskerRight, Category.id_comp]
  -- (b) the middle on `C`
  have htw : e.hom ≫ ((ρ_ A).inv ≫ A ◁ u) ≫ e.inv ▷ N ≫ A1 ◁ Φ.inv = T' := by
    have h1 := AbelianPetri.Tor.tw_comm u e.inv
    rw [← Category.assoc ((ρ_ A).inv ≫ A ◁ u), h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, ← hcu, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  haveI hm : Mono (projMap g L Aε) := IsIso.mono_of_iso (projMap g L Aε)
  refine (cancel_mono (projMap g L Aε)).1 ?_
  refine hA.symm.trans ?_
  rw [hB]
  simp only [Category.assoc, Functor.map_comp, MonoidalCategory.comp_whiskerRight]
  rw [hN1, reassoc_of% hC', reassoc_of% hN2, IsIso.inv_hom_id_assoc]
  simp only [← Functor.map_comp_assoc (Scheme.Modules.pushforward i)]
  simp only [Category.assoc] at htw
  rw [htw, ← reassoc_of% hκ, Iso.hom_inv_id_app_assoc]
  simp only [T', A1, M, Functor.comp_map, Functor.map_comp, Category.assoc]

end TwistProof
end AbelianPetri
