/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.EpsRel
import AbelianPetri.Pareschi.ProjFormula
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.BaseChangeSquare
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionComplexLevel

/-!
# General pieces for `TranslationTwist`

* `adjunctionTensorMap_comp_ofNatIso'`: copy of Stacks'
  `CategoryTheory.adjunctionTensorMap_comp_ofNatIso` (module not built).
* `projMap_comp`: the projection map along a composite `j ≫ g`.
* `eps_twist`: on a first-order thickening, multiplication by a section `ε·v` of `M`
  on `A` is restriction, multiplication by `v`, and the `ε`-inclusion.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod

noncomputable local instance twistModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance twistModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace TwistProof

open TorPart Deform GenTwist EpsRel

section Abstract

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} {L : C ⥤ E} {R : E ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj : L ⊣ R)
  (lam : L₁ ⋙ L₂ ≅ L) (ρ : R₂ ⋙ R₁ ≅ R)
  (A : C × C ⥤ C) (A' : D × D ⥤ D) (B : E × E ⥤ E)
  (α₁ : A ⋙ L₁ ⟶ L₁.prod L₁ ⋙ A') (α₂ : A' ⋙ L₂ ⟶ L₂.prod L₂ ⋙ B)
  (α : A ⋙ L ⟶ L.prod L ⋙ B)

/-- Copy of Stacks' `CategoryTheory.adjunctionTensorMap_comp_ofNatIso`
(`StacksFrontier.CategoryTheory.Adjunction.ProjectionFormulaMapComp`, not built here). -/
theorem adjunctionTensorMap_comp_ofNatIso'
    (hadj : ((adj₁.comp adj₂).ofNatIsoLeft lam).ofNatIsoRight ρ = adj)
    (hα : ∀ P Q : C, lam.hom.app (A.obj (P, Q)) ≫ α.app (P, Q) =
      L₂.map (α₁.app (P, Q)) ≫ α₂.app (L₁.obj P, L₁.obj Q) ≫
        B.map (lam.hom.app P ×ₘ lam.hom.app Q))
    (G : E) (H : C) :
    adjunctionTensorMap adj₁ A A' α₁ (R₂.obj G) H ≫
        R₁.map (adjunctionTensorMap adj₂ A' B α₂ G (L₁.obj H)) ≫ ρ.hom.app _ ≫
          R.map (B.map (𝟙 G ×ₘ lam.hom.app H)) =
      A.map (ρ.hom.app G ×ₘ 𝟙 H) ≫ adjunctionTensorMap adj A B α G H := by
  subst hadj
  have nα := bifunctor_comparison_naturality A B α (ρ.hom.app G) (𝟙 H)
  have nα₂ := bifunctor_comparison_naturality A' B α₂ (adj₁.counit.app (R₂.obj G))
    (𝟙 (L₁.obj H))
  have hε : (((adj₁.comp adj₂).ofNatIsoLeft lam).ofNatIsoRight ρ).counit.app G =
      L.map (ρ.inv.app G) ≫ lam.inv.app _ ≫ L₂.map (adj₁.counit.app (R₂.obj G)) ≫
        adj₂.counit.app G := by
    simp [Adjunction.comp]
  have inner : L₂.map (α₁.app (R₁.obj (R₂.obj G), H)) ≫
        L₂.map (A'.map (adj₁.counit.app (R₂.obj G) ×ₘ 𝟙 (L₁.obj H))) ≫
        α₂.app (R₂.obj G, L₁.obj H) ≫ B.map (adj₂.counit.app G ×ₘ 𝟙 (L₂.obj (L₁.obj H))) ≫
          B.map (𝟙 G ×ₘ lam.hom.app H) =
      lam.hom.app (A.obj (R₁.obj (R₂.obj G), H)) ≫ L.map (A.map (ρ.hom.app G ×ₘ 𝟙 H)) ≫
        α.app (R.obj G, H) ≫
        B.map ((((adj₁.comp adj₂).ofNatIsoLeft lam).ofNatIsoRight ρ).counit.app G ×ₘ
          𝟙 (L.obj H)) := by
    rw [reassoc_of% nα, reassoc_of% (hα _ _), hε, reassoc_of% nα₂]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.assoc, ← B.map_comp, prod_comp, Iso.hom_inv_id_app_assoc, Category.comp_id,
      ← L.map_comp_assoc, Iso.hom_inv_id_app]
    simp
  unfold adjunctionTensorMap
  rw [← Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv, Equiv.trans_apply,
    ← ρ.hom.naturality, Functor.comp_map, ← R₁.map_comp_assoc,
    ← Adjunction.homEquiv_naturality_right, ← Category.assoc,
    ← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  simp only [Category.assoc, Functor.map_comp, Functor.comp_obj]
  rw [inner]

end Abstract

section Whisker

variable {Y : Scheme.{0}}

theorem whiskerRight_globalSmul (B L : Y.Modules) (c : Γ(Y, ⊤)) :
    globalSmul c B ▷ L = globalSmul c (B ⊗ L) := by
  rw [← globalSmulCenter_app, ← globalSmulCenter_app, ← ProjFormula.uncurry_right]
  exact AlgebraicGeometry.tensorSheafMap_globalSmulCenter_left Y c B L

end Whisker

section StepB

variable {C Z : Scheme.{0}} (j : C ⟶ Z)

theorem pbTensor_naturality_right (N : Z.Modules) {A B : Z.Modules} (g : A ⟶ B) :
    (Scheme.Modules.pullback j).map (N ◁ g) ≫ (pbTensor j N B).hom =
      (pbTensor j N A).hom ≫
        ((Scheme.Modules.pullback j).obj N ◁ (Scheme.Modules.pullback j).map g) := by
  let c := Stacks.RingedSpace.comparisonNatTrans j.toLRSHom.toShHom
  have hn := c.naturality (X := ((N, A) : Z.Modules × Z.Modules))
    (Y := ((N, B) : Z.Modules × Z.Modules)) (𝟙 N, g)
  have hid : (((Scheme.Modules.pullback j).map (𝟙 N), (Scheme.Modules.pullback j).map g) :
        ((Scheme.Modules.pullback j).obj N, (Scheme.Modules.pullback j).obj A) ⟶
          ((Scheme.Modules.pullback j).obj N, (Scheme.Modules.pullback j).obj B)) =
      (𝟙 ((Scheme.Modules.pullback j).obj N), (Scheme.Modules.pullback j).map g) :=
    Prod.ext ((Scheme.Modules.pullback j).map_id N) rfl
  rw [pbTensor_hom, pbTensor_hom]
  exact (congrArg (fun k => (Scheme.Modules.pullback j).map k ≫
      c.app ((N, B) : Z.Modules × Z.Modules)) (uncurry_left N g).symm).trans
    (hn.trans ((congrArg (fun k => c.app ((N, A) : Z.Modules × Z.Modules) ≫
      ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨C.toRingedSpace.presheaf, C.toRingedSpace.IsSheaf⟩))).map k) hid).trans
      (congrArg (c.app ((N, A) : Z.Modules × Z.Modules) ≫ ·) (uncurry_left _ _))))

/-- The projection map on the other side, `A ⊗ j_*B → j_*(j^*A ⊗ B)`. -/
noncomputable def projMapL (A : Z.Modules) (B : C.Modules) :
    A ⊗ (Scheme.Modules.pushforward j).obj B ⟶
      (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj A ⊗ B) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _)
    ((pbTensor j A _).hom ≫ _ ◁ (Scheme.Modules.pullbackPushforwardAdjunction j).counit.app B)

theorem whisker_unit_projMapL (A M : Z.Modules) :
    A ◁ (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫
        projMapL j A ((Scheme.Modules.pullback j).obj M) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _) (pbTensor j A M).hom := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  have hnat := pbTensor_naturality_right j A (adj.unit.app M)
  have htri := adj.left_triangle_components M
  refine (adj.homEquiv_naturality_left _ _).symm.trans (congrArg _ ?_)
  calc _ = ((Scheme.Modules.pullback j).map (A ◁ adj.unit.app M) ≫ (pbTensor j A _).hom) ≫
          _ ◁ adj.counit.app _ := (Category.assoc _ _ _).symm
    _ = ((pbTensor j A M).hom ≫ _ ◁ (Scheme.Modules.pullback j).map (adj.unit.app M)) ≫
          _ ◁ adj.counit.app _ := congrArg (· ≫ _ ◁ adj.counit.app _) hnat
    _ = (pbTensor j A M).hom ≫ _ ◁ ((Scheme.Modules.pullback j).map (adj.unit.app M) ≫
          adj.counit.app _) := by
        rw [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = _ := (congrArg (fun k => (pbTensor j A M).hom ≫ (Scheme.Modules.pullback j).obj A ◁ k)
          htri).trans (by rw [MonoidalCategory.whiskerLeft_id]; exact Category.comp_id _)

theorem unit_whisker_projMap (A M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app A ▷ M ≫
        projMap j M ((Scheme.Modules.pullback j).obj A) =
      ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _) (pbTensor j A M).hom := by
  have h := homEquiv_twist j M (𝟙 (A ⊗ M))
    ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app A)
  rw [Category.id_comp] at h
  rw [← h]
  congr 1
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Adjunction.homEquiv_counit,
    Adjunction.left_triangle_components, MonoidalCategory.id_whiskerRight, Category.comp_id]

theorem tw_projMapL (A : Z.Modules) {N : C.Modules} (c' : 𝟙_ C.Modules ⟶ N) :
    (ρ_ A).inv ≫ A ◁ ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (nu j ≫ c')) ≫ projMapL j A N =
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app A ≫
        (Scheme.Modules.pushforward j).map ((ρ_ _).inv ≫ _ ◁ c') := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  let c0 := adj.homEquiv _ _ (nu j ≫ c')
  have h2 : (Scheme.Modules.pullback j).map c0 ≫ adj.counit.app N = nu j ≫ c' :=
    (adj.homEquiv_counit (g := c0)).symm.trans (Equiv.symm_apply_apply _ _)
  have hc : (inv (nu j) ≫ (Scheme.Modules.pullback j).map c0) ≫ adj.counit.app N = c' :=
    (Category.assoc _ _ _).trans ((congrArg (inv (nu j) ≫ ·) h2).trans
      (IsIso.inv_hom_id_assoc _ _))
  have h1 : (ρ_ A).inv ≫ A ◁ c0 ≫ projMapL j A N =
      adj.homEquiv _ _ ((Scheme.Modules.pullback j).map ((ρ_ A).inv ≫ A ◁ c0) ≫
        (pbTensor j A _).hom ≫ _ ◁ adj.counit.app N) := by
    rw [Adjunction.homEquiv_naturality_left, Category.assoc]
    rfl
  refine h1.trans ?_
  rw [reassoc_of% (GenTwist.pullback_tw j A _ c0), ← MonoidalCategory.whiskerLeft_comp, hc,
    Adjunction.homEquiv_unit]

/-- **Multiplication by `ε·v`.** `μ, iota` are the `ε`-inclusions of `A, M` (`restriction ≫ μ = ε`);
`c'` is the section `v` of `j^*M`. -/
theorem eps_twist (A M : Z.Modules) (ε : Γ(Z, ⊤))
    (μ : (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj A) ⟶ A)
    (iota : (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj M) ⟶ M)
    (hμ : (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app A ≫ μ = globalSmul ε A)
    (hι : (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫ iota = globalSmul ε M)
    [Epi (A ◁ (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M)]
    [IsIso (projMap j M ((Scheme.Modules.pullback j).obj A))]
    (c' : 𝟙_ C.Modules ⟶ (Scheme.Modules.pullback j).obj M) :
    (ρ_ A).inv ≫ A ◁ ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (nu j ≫ c') ≫ iota) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app A ≫
        (Scheme.Modules.pushforward j).map ((ρ_ _).inv ≫ _ ◁ c') ≫
        inv (projMap j M ((Scheme.Modules.pullback j).obj A)) ≫ μ ▷ M := by
  have e1 : A ◁ (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫ A ◁ iota =
      globalSmul ε (A ⊗ M) := by
    rw [← MonoidalCategory.whiskerLeft_comp, hι]
    exact whiskerLeft_globalSmul A M ε
  have e2 : A ◁ (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫ projMapL j A _ ≫
      inv (projMap j M ((Scheme.Modules.pullback j).obj A)) ≫ μ ▷ M = globalSmul ε (A ⊗ M) := by
    rw [← Category.assoc, whisker_unit_projMapL, ← unit_whisker_projMap j A M, Category.assoc,
      IsIso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight, hμ]
    exact whiskerRight_globalSmul A M ε
  have hi : A ◁ iota = projMapL j A _ ≫ inv (projMap j M ((Scheme.Modules.pullback j).obj A)) ≫
      μ ▷ M := (cancel_epi _).1 (e1.trans e2.symm)
  have t := congrArg (· ≫ inv (projMap j M ((Scheme.Modules.pullback j).obj A)) ≫ μ ▷ M)
    (tw_projMapL j A c')
  simp only [Category.assoc] at t
  rw [MonoidalCategory.whiskerLeft_comp, hi]
  exact t

end StepB

section Natural

variable {Z W : Scheme.{0}} (h : Z ⟶ W) (L : W.Modules)

theorem projMap_natural {B B' : Z.Modules} (f : B ⟶ B') :
    (Scheme.Modules.pushforward h).map f ▷ L ≫ projMap h L B' =
      projMap h L B ≫ (Scheme.Modules.pushforward h).map (f ▷ _) := by
  have h1 := homEquiv_twist h L (𝟙 (_ ⊗ L)) ((Scheme.Modules.pushforward h).map f)
  rw [Category.id_comp] at h1
  rw [← h1, projMap, ← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Adjunction.homEquiv_counit,
    Adjunction.counit_naturality, MonoidalCategory.comp_whiskerRight, Category.assoc]

end Natural

section PC

/-- The tensor bifunctor. -/
noncomputable abbrev T (W : Scheme.{0}) : W.Modules × W.Modules ⥤ W.Modules :=
  Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨W.toRingedSpace.presheaf, W.toRingedSpace.IsSheaf⟩)

/-- The comparison `h^*(M ⊗ N) → h^*M ⊗ h^*N` as a natural transformation. -/
noncomputable abbrev cmp {Z W : Scheme.{0}} (h : Z ⟶ W) :
    T W ⋙ Scheme.Modules.pullback h ⟶
      (Scheme.Modules.pullback h).prod (Scheme.Modules.pullback h) ⋙ T Z :=
  Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom

theorem projMap_eq_atm {Z W : Scheme.{0}} (h : Z ⟶ W) (L : W.Modules) (B : Z.Modules) :
    projMap h L B = adjunctionTensorMap (Scheme.Modules.pullbackPushforwardAdjunction h)
      (T W) (T Z) (cmp h) B L := by
  rw [ProjFormula.projMap_eq]
  rfl

variable {C Z W : Scheme.{0}} (j : C ⟶ Z) (g : Z ⟶ W)

theorem adj_comp :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction j)).ofNatIsoLeft
        (Scheme.Modules.pullbackComp j g)).ofNatIsoRight (Scheme.Modules.pushforwardComp j g) =
      Scheme.Modules.pullbackPushforwardAdjunction (j ≫ g) := by
  apply Adjunction.ext
  ext M : 2
  have hu := AlgebraicGeometry.pullbackComp_unit j g M
  have hn := (Scheme.Modules.pushforwardComp j g).hom.naturality
    ((Scheme.Modules.pullbackComp j g).hom.app M)
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply, Category.comp_id, Adjunction.homEquiv_unit, Functor.map_comp,
    Category.assoc, Functor.comp_map] at hn ⊢
  rw [hn]
  have e : (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ g)).unit.app M =
      ((Scheme.Modules.pullbackPushforwardAdjunction (j ≫ g)).unit.app M ≫
        (Scheme.Modules.pushforward (j ≫ g)).map ((Scheme.Modules.pullbackComp j g).inv.app M)) ≫
        (Scheme.Modules.pushforward (j ≫ g)).map ((Scheme.Modules.pullbackComp j g).hom.app M) := by
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  rw [e, hu]
  simp only [Category.assoc]
  rfl

/-- **The projection map along a composite.** -/
theorem projMap_comp (L : W.Modules) (A : C.Modules) :
    projMap g L ((Scheme.Modules.pushforward j).obj A) ≫
        (Scheme.Modules.pushforward g).map (projMap j ((Scheme.Modules.pullback g).obj L) A) ≫
        (Scheme.Modules.pushforwardComp j g).hom.app _ ≫
        (Scheme.Modules.pushforward (j ≫ g)).map
          (A ◁ (Scheme.Modules.pullbackComp j g).hom.app L) =
      (Scheme.Modules.pushforwardComp j g).hom.app A ▷ L ≫ projMap (j ≫ g) L A := by
  have h := adjunctionTensorMap_comp_ofNatIso' (Scheme.Modules.pullbackPushforwardAdjunction g)
    (Scheme.Modules.pullbackPushforwardAdjunction j)
    (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ g))
    (Scheme.Modules.pullbackComp j g) (Scheme.Modules.pushforwardComp j g)
    (T W) (T Z) (T C) (cmp g) (cmp j) (cmp (j ≫ g)) (adj_comp j g)
    (fun P Q => by
      rw [Stacks.Scheme.Modules.pullbackComp_eq_modulePullbackComp]
      exact Stacks.PullbackTensorComposition.comparison_comp _ _ P Q) A L
  rw [projMap_eq_atm, projMap_eq_atm, projMap_eq_atm, ← uncurry_left, ← ProjFormula.uncurry_right]
  exact h

end PC

end TwistProof
end AbelianPetri
