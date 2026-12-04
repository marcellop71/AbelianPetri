/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Costr
import AbelianPetri.Pareschi.RRBridge

/-!
# Osservazione 1.7: `ker H⁰(B ⊗ i^*𝒪^h → B ⊗ i^*i_*A) ≃ ker μ₀`
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance r2ModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace AbelianPetri
namespace R2

open Stacks.SheafOfModules (tensorSectionsAt)
open RRBridge (GammaΩ)

section Lin

variable {R M N M' N' : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

/-- Kernels of two maps conjugate under linear equivalences. -/
noncomputable def kerEquivOfComm (f : M →ₗ[R] N) (f' : M' →ₗ[R] N') (e : M ≃ₗ[R] M')
    (e' : N ≃ₗ[R] N') (h : ∀ x, e' (f x) = f' (e x)) :
    LinearMap.ker f ≃ₗ[R] LinearMap.ker f' :=
  e.ofSubmodules _ _ (by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).symm.trans (by rw [hx, map_zero])
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      apply e'.injective
      rw [h, e.apply_symm_apply, hy, map_zero])

end Lin

section Sections

variable {Ω : Type} [Field Ω] {C : Scheme.{0}} (g : C ⟶ Spec (.of Ω))

/-- `Γ(φ)` as an `Ω`-linear map. -/
noncomputable def gammaMap {F G : C.Modules} (φ : F ⟶ G) :
    GammaΩ g F →ₗ[Ω] GammaΩ g G :=
  ((ModuleCat.restrictScalars (Stacks.Zeta.globalAlgebraMap g)).map
    ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).map φ)).hom

/-- The value at `⊤` of a section, in `Γ(C, F)` with its `Ω`-structure. -/
noncomputable abbrev topVal {F : C.Modules} (σ : F.sections) : GammaΩ g F := σ.val (op ⊤)

theorem gammaMap_apply {F G : C.Modules} (φ : F ⟶ G) (x : GammaΩ g F) :
    gammaMap g φ x = φ.val.app (op ⊤) x := rfl

theorem gammaMap_comp {F G H : C.Modules} (φ : F ⟶ G) (ψ : G ⟶ H) (x : GammaΩ g F) :
    gammaMap g (φ ≫ ψ) x = gammaMap g ψ (gammaMap g φ x) := rfl

theorem gammaMap_id {F : C.Modules} (x : GammaΩ g F) : gammaMap g (𝟙 F) x = x := rfl

theorem gammaMap_zero {F G : C.Modules} (x : GammaΩ g F) : gammaMap g (0 : F ⟶ G) x = 0 := rfl

theorem gammaMap_add {F G : C.Modules} (φ ψ : F ⟶ G) (x : GammaΩ g F) :
    gammaMap g (φ + ψ) x = gammaMap g φ x + gammaMap g ψ x := rfl

theorem gammaMap_sum {F G : C.Modules} {ι : Type*} (t : Finset ι) (φ : ι → (F ⟶ G))
    (x : GammaΩ g F) : gammaMap g (∑ j ∈ t, φ j) x = ∑ j ∈ t, gammaMap g (φ j) x := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, gammaMap_add, ih]

/-- `Γ` of an isomorphism. -/
noncomputable def gammaEquiv {F G : C.Modules} (e : F ≅ G) : GammaΩ g F ≃ₗ[Ω] GammaΩ g G :=
  { gammaMap g e.hom with
    invFun := gammaMap g e.inv
    left_inv := fun x => by
      change gammaMap g (e.hom ≫ e.inv) x = x
      rw [e.hom_inv_id]; rfl
    right_inv := fun x => by
      change gammaMap g (e.inv ≫ e.hom) x = x
      rw [e.inv_hom_id]; rfl }

theorem gammaEquiv_apply {F G : C.Modules} (e : F ≅ G) (x : GammaΩ g F) :
    gammaEquiv g e x = gammaMap g e.hom x := rfl

/-- `H⁰ = Γ`, `Ω`-linearly. -/
noncomputable def h0Equiv (F : C.Modules) :
    cohomologyOverField Ω g F 0 ≃ₗ[Ω] GammaΩ g F :=
  (cohomologyOverFieldZeroIsoSections Ω g F).toLinearEquiv

theorem eqRec_iso_hom_apply {H : ModuleCat.{0} Ω} {R : CommRingCat.{0}} {S : CommRingCat.{0}}
    (M : ModuleCat.{0} S) (u : CommRingCat.of Ω ⟶ R) (T T' : R ⟶ S) (h : T = T')
    (I : H ≅ (ModuleCat.restrictScalars (u ≫ T).hom).obj M) (a : H) :
    (h ▸ I).hom a = I.hom a := by
  subst h; rfl

theorem h0Equiv_apply (F : C.Modules) (a : cohomologyOverField Ω g F 0) :
    h0Equiv g F a = cohomologyOverFieldZeroEquivSections Ω g F a := by
  unfold h0Equiv cohomologyOverFieldZeroIsoSections
  exact eqRec_iso_hom_apply _ _ _ _ _ _ a

theorem h0Equiv_naturality {F G : C.Modules} (φ : F ⟶ G) (a : cohomologyOverField Ω g F 0) :
    h0Equiv g G ((cohomologyOverFieldMap Ω g φ 0).hom a) = gammaMap g φ (h0Equiv g F a) := by
  rw [h0Equiv_apply, h0Equiv_apply]
  exact cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap Ω g φ a

/-- `ker H⁰(φ) ≃ ker Γ(φ)`. -/
noncomputable def kerH0Equiv {F G : C.Modules} (φ : F ⟶ G) :
    LinearMap.ker (cohomologyOverFieldMap Ω g φ 0).hom ≃ₗ[Ω] LinearMap.ker (gammaMap g φ) :=
  kerEquivOfComm _ _ (h0Equiv g F) (h0Equiv g G) (h0Equiv_naturality g φ)

end Sections

section Tensor

variable {Y : Scheme.{0}}

theorem whiskerLeft_tensorSectionsAt (M : Y.Modules) {N N' : Y.Modules}
    (g : N ⟶ N') (U : Y.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (M ◁ g).val.app (op U) (tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (op U) M N m n) =
      tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (op U) M N' m (g.val.app (op U) n) :=
  Stacks.SheafOfModules.toSheafify_app_map_obj (O := Y.sheaf.obj) (hO := Y.ringCatSheaf.property)
    (M.val ◁ g.val) (op U) _

theorem rightUnitor_inv_tensorSectionsAt (M : Y.Modules) (U : Y.Opens)
    (m : M.val.obj (op U)) :
    (ρ_ M).inv.val.app (op U) m =
      tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (op U) M (𝟙_ Y.Modules) m
        (1 : Γ(Y, U)) :=
  Stacks.AlgebraicGeometry.GradedAlgebraTwist.tensorSections_rightUnitorInvAt _ _ (op U) M m

instance tensorLeft_additive (B : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property B] :
    (tensorLeft B).Additive := by
  have := isEquivalence_tensorLeft Y B
  have : PreservesBinaryBiproducts (tensorLeft B) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

end Tensor

section Free

variable {Y : Scheme.{0}} (h : ℕ)

/-- The inclusions of `𝒪^h`. -/
noncomputable abbrev ιF (j : Fin h) : structureModule Y ⟶ trivialSheaf Y h :=
  SheafOfModules.ιFree j

/-- The projections of `𝒪^h`. -/
noncomputable def πF (j : Fin h) : trivialSheaf Y h ⟶ structureModule Y :=
  (biproduct.isoCoproduct (fun _ : Fin h => structureModule Y)).inv ≫ biproduct.π _ j

theorem biproduct_ι_isoCoproduct_hom (j : Fin h) :
    biproduct.ι (fun _ : Fin h => structureModule Y) j ≫
      (biproduct.isoCoproduct (fun _ : Fin h => structureModule Y)).hom = ιF (Y := Y) h j := by
  simp only [biproduct.isoCoproduct_hom, biproduct.ι_desc]; rfl

theorem ιF_πF (j k : Fin h) :
    ιF (Y := Y) h j ≫ πF h k = if j = k then 𝟙 _ else 0 := by
  have e1 : ιF (Y := Y) h j ≫ πF h k =
      biproduct.ι (fun _ : Fin h => structureModule Y) j ≫
        biproduct.π (fun _ : Fin h => structureModule Y) k := by
    simp only [← biproduct_ι_isoCoproduct_hom, πF]
    exact (Category.assoc _ _ _).trans (congrArg _ (Iso.hom_inv_id_assoc _ _))
  rw [e1]
  split_ifs with hjk
  · subst hjk; exact biproduct.ι_π_self _ _
  · exact biproduct.ι_π_ne _ hjk

theorem sum_πF_ιF : ∑ j, πF (Y := Y) h j ≫ ιF h j = 𝟙 _ := by
  let f : Fin h → Y.Modules := fun _ => structureModule Y
  let e := biproduct.isoCoproduct f
  have : ∑ j, πF (Y := Y) h j ≫ ιF h j =
      e.inv ≫ (∑ j, biproduct.π f j ≫ biproduct.ι f j) ≫ e.hom := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← biproduct_ι_isoCoproduct_hom, πF, Category.assoc]
    rfl
  rw [this, biproduct.total, Category.id_comp, e.inv_hom_id]
  rfl

variable (B : Y.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property B]

/-- `B → B ⊗ 𝒪^h`, the `j`-th inclusion. -/
noncomputable def ιB (j : Fin h) : B ⟶ B ⊗ trivialSheaf Y h :=
  (ρ_ B).inv ≫ B ◁ ιF h j

/-- `B ⊗ 𝒪^h → B`, the `j`-th projection. -/
noncomputable def πB (j : Fin h) : B ⊗ trivialSheaf Y h ⟶ B :=
  B ◁ πF h j ≫ (ρ_ B).hom

theorem ιB_πB (j k : Fin h) : ιB h B j ≫ πB h B k = if j = k then 𝟙 _ else 0 := by
  have e1 : ιB h B j ≫ πB h B k =
      (ρ_ B).inv ≫ (tensorLeft B).map (ιF h j ≫ πF h k) ≫ (ρ_ B).hom := by
    simp only [ιB, πB, Category.assoc]
    exact congrArg (fun φ => (ρ_ B).inv ≫ φ) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (ρ_ B).hom) ((tensorLeft B).map_comp _ _).symm))
  have e2 := ιF_πF (Y := Y) h j k
  rw [e1]
  split_ifs with hjk
  · rw [ite_eq_left hjk] at e2
    erw [e2, (tensorLeft B).map_id, Category.id_comp, Iso.inv_hom_id]
  · rw [ite_eq_right hjk] at e2
    erw [e2, (tensorLeft B).map_zero, zero_comp, comp_zero]

theorem sum_πB_ιB : ∑ j, πB h B j ≫ ιB h B j = 𝟙 _ := by
  have : ∀ j, πB h B j ≫ ιB h B j = (tensorLeft B).map (πF h j ≫ ιF h j) :=
    fun j => by
      simp only [πB, ιB]
      exact (congrArg (fun φ => B ◁ πF h j ≫ φ) (Iso.hom_inv_id_assoc _ _)).trans
        ((tensorLeft B).map_comp _ _).symm
  simp only [this]
  erw [← Functor.map_sum, sum_πF_ιF]
  exact (tensorLeft B).map_id _

variable {Ω : Type} [Field Ω] (g : Y ⟶ Spec (.of Ω))

/-- `Γ(B)^h ≃ Γ(B ⊗ 𝒪^h)`. -/
noncomputable def theta :
    (Fin h → GammaΩ g B) ≃ₗ[Ω]
      GammaΩ g (B ⊗ trivialSheaf Y h) where
  toFun b := ∑ j, gammaMap g (ιB h B j) (b j)
  invFun x j := gammaMap g (πB h B j) x
  map_add' b b' := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c b := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
  left_inv b := by
    funext k
    simp only [map_sum]
    rw [Finset.sum_eq_single k]
    · rw [← gammaMap_comp, ιB_πB, ite_eq_left rfl, gammaMap_id]
    · intro j _ hjk
      rw [← gammaMap_comp, ιB_πB, ite_eq_right hjk, gammaMap_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  right_inv x := by
    simp only
    rw [← gammaMap_id g x]
    conv_rhs => rw [← sum_πB_ιB h B]
    rw [gammaMap_sum]
    rfl

theorem gammaMap_whisker_theta (A : Y.Modules) (a : Fin h → A.sections)
    (b : Fin h → GammaΩ g B) :
    gammaMap g (B ◁ A.freeHomEquiv.symm a) (theta h B g b) =
      ∑ j, tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (op ⊤) B A (b j)
        ((a j).val (op ⊤)) := by
  change gammaMap g (B ◁ A.freeHomEquiv.symm a) (∑ j, gammaMap g (ιB h B j) (b j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu : ιF (Y := Y) h j ≫ A.freeHomEquiv.symm a = A.unitHomEquiv.symm (a j) := by
    have := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (A.freeHomEquiv.symm a) j
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hc : ιB h B j ≫ B ◁ A.freeHomEquiv.symm a = (ρ_ B).inv ≫ B ◁ A.unitHomEquiv.symm (a j) := by
    simp only [ιB, Category.assoc]
    exact congrArg (fun φ => (ρ_ B).inv ≫ φ)
      ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (fun φ => B ◁ φ) hu))
  rw [← gammaMap_comp, hc]
  change (B ◁ A.unitHomEquiv.symm (a j)).val.app (op ⊤) ((ρ_ B).inv.val.app (op ⊤) (b j)) = _
  refine (congrArg (fun z => (B ◁ A.unitHomEquiv.symm (a j)).val.app (op ⊤) z)
    (rightUnitor_inv_tensorSectionsAt B ⊤ (b j))).trans
    ((whiskerLeft_tensorSectionsAt B _ ⊤ (b j) _).trans ?_)
  congr 1
  exact congrArg (fun σ : A.sections => σ.val (op ⊤)) (A.unitHomEquiv.apply_symm_apply (a j))

end Free

section Curve

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

/-- **`ker Γ(B ⊗ (𝒪^h → A)) ≃ ker (Γ(B) ⊗ Γ(A) → Γ(B ⊗ A))`** when the sections `a` defining
`𝒪^h → A` form a basis of `Γ(A)`. -/
noncomputable def kerWhiskerEquiv (h : ℕ) (B A : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property B]
    [FiniteDimensional Ω (GammaΩ g A)]
    (a : Fin h → A.sections) (hb : LinearIndependent Ω (fun j => topVal g (a j)))
    (hcard : Fintype.card (Fin h) = Module.finrank Ω (GammaΩ g A)) :
    LinearMap.ker (gammaMap g (B ◁ A.freeHomEquiv.symm a)) ≃ₗ[Ω]
      LinearMap.ker (RRBridge.mulSections g B A) :=
  let bA : Module.Basis (Fin h) Ω (GammaΩ g A) :=
    Module.Basis.mk hb (hb.span_eq_top_of_card_eq_finrank' hcard).ge
  let P : (Fin h → GammaΩ g B) ≃ₗ[Ω] GammaΩ g B ⊗[Ω] GammaΩ g A :=
    (TensorProduct.piScalarRight Ω Ω (GammaΩ g B) (Fin h)).symm ≪≫ₗ
      LinearEquiv.lTensor _ bA.equivFun.symm
  have hP : ∀ b, P b = ∑ j, b j ⊗ₜ[Ω] topVal g (a j) := by
    intro b
    conv_lhs => rw [← Finset.univ_sum_single b]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P, LinearEquiv.trans_apply, TensorProduct.piScalarRight_symm_single,
      LinearEquiv.lTensor_tmul]
    congr 1
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact Module.Basis.mk_apply _ _ _
  kerEquivOfComm _ _ ((theta h B g).symm ≪≫ₗ P) (LinearEquiv.refl _ _) (fun x => by
    obtain ⟨b, rfl⟩ := (theta h B g).surjective x
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hP, LinearEquiv.refl_apply,
      gammaMap_whisker_theta, map_sum]
    rfl)

set_option synthInstance.maxHeartbeats 400000 in
-- the instance search in the elaboration of this theorem is long
set_option maxHeartbeats 1000000 in
open Stacks.Zeta in
/-- `ker (Γ(𝒪(K - D)) ⊗ Γ(𝒪(D)) → Γ(𝒪(K - D) ⊗ 𝒪(D))) ≃ ker μ₀(C, D)`. -/
theorem nonempty_ker_equiv_ker_petriMap_swap (D K : ClosedPoint C →₀ ℤ)
    (m : GammaΩ g (RRBridge.rep g (K - D)) ⊗[Ω] GammaΩ g (RRBridge.rep g D) →ₗ[Ω]
      GammaΩ g (Scheme.Modules.tensorObj (RRBridge.rep g (K - D)) (RRBridge.rep g D)))
    (hm : ∀ σ τ, m (σ ⊗ₜ τ) =
      tensorSectionsAt C.sheaf.obj C.ringCatSheaf.property (op ⊤)
        (RRBridge.rep g (K - D)) (RRBridge.rep g D) σ τ) :
    letI := ffAlg g
    Nonempty (LinearMap.ker m ≃ₗ[Ω] LinearMap.ker (petriMap g D K)) := by
  let := ffAlg g
  obtain ⟨sM, hsM, fM, hfM, hD⟩ := RRBridge.exists_frame g D
  obtain ⟨sN, hsN, fN, hfN, hD'⟩ := RRBridge.exists_frame g (K - D)
  have h := RRBridge.ker_eq_comap_ker_mul g (RRBridge.rep g (K - D)) (RRBridge.rep g D)
    sN hsN sM hsM hfN hfM m hm
  let e := TensorProduct.congr (RRBridge.sectionsEquivRR g (RRBridge.rep g (K - D)) sN hsN hfN)
    (RRBridge.sectionsEquivRR g (RRBridge.rep g D) sM hsM hfM)
  refine ⟨(LinearEquiv.ofEq _ _ h).trans ((e.ofSubmodules _ _ ?_).trans
    ((RRBridge.kerMulCongr g hD' hD).trans (kerEquivOfComm _ _ (TensorProduct.comm Ω _ _)
      (LinearEquiv.refl _ _) ?_)))⟩
  · exact Submodule.map_comap_eq_of_surjective e.surjective _
  · have hcomp : TensorProduct.lift ((LinearMap.mul Ω C.functionField).compl₁₂
        (rrSpace g (K - D)).subtype (rrSpace g D).subtype) =
        petriMap g D K ∘ₗ (TensorProduct.comm Ω _ _).toLinearMap :=
      TensorProduct.ext' fun a b => mul_comm (a : C.functionField) (b : C.functionField)
    exact fun x => LinearMap.congr_fun hcomp x

theorem finiteDimensional_gamma_rep (D : Stacks.Zeta.ClosedPoint C →₀ ℤ) :
    FiniteDimensional Ω (GammaΩ g (RRBridge.rep g D)) := by
  have hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (RRBridge.rep g D) :=
    (Stacks.Picard.picardRepresentative C.toRingedSpace (Stacks.Zeta.divisorClass g D)).property
  have hcoh := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible C
    (RRBridge.rep g D)
  have := @finiteDimensional_cohomologyOverField_of_isProper Ω _ C g _ (RRBridge.rep g D) hcoh 0
  exact (h0Equiv g _).finiteDimensional

theorem finrank_gamma_rep (D : Stacks.Zeta.ClosedPoint C →₀ ℤ) :
    Module.finrank Ω (GammaΩ g (RRBridge.rep g D)) = h0 g D := by
  obtain ⟨e⟩ := RRBridge.nonempty_h0_equiv_rrSpace g D
  exact (h0Equiv g _).finrank_eq.symm.trans e.finrank_eq

end Curve

instance counit_isIso {Z Y : Scheme.{0}} (i : Z ⟶ Y) [IsClosedImmersion i] :
    IsIso (Scheme.Modules.pullbackPushforwardAdjunction i).counit := by
  have := Stacks.ClosedImmersion.faithful_pushforward i
  have := Stacks.ClosedImmersion.full_pushforward i
  infer_instance

/-- `i^* 𝒪^h ≅ 𝒪^h`. -/
noncomputable def pullbackFreeIso {Z Y : Scheme.{0}} (i : Z ⟶ Y) (h : ℕ) :
    (Scheme.Modules.pullback i).obj (trivialSheaf Y h) ≅ trivialSheaf Z h := by
  have : (TopologicalSpace.Opens.map i.base).Final := final_of_representablyFlat _
  exact SheafOfModules.pullbackObjFreeIso i.toRingCatSheafHom (Fin h)

section Injective

variable {Ω : Type} [Field Ω] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of Ω))

theorem injective_gammaMap_of_h0 {F G : Y.Modules} (φ : F ⟶ G)
    (h : Function.Injective (cohomologyOverFieldMap Ω g φ 0).hom) :
    Function.Injective (gammaMap g φ) := by
  intro x y hxy
  have e : ∀ z, gammaMap g φ z = h0Equiv g G ((cohomologyOverFieldMap Ω g φ 0).hom
      ((h0Equiv g F).symm z)) := fun z => by
    rw [h0Equiv_naturality, LinearEquiv.apply_symm_apply]
  rw [e, e] at hxy
  exact (h0Equiv g F).symm.injective (h ((h0Equiv g G).injective hxy))

/-- `H⁰` of a monomorphism is injective. -/
theorem injective_h0_of_mono {F G : Y.Modules} (m : F ⟶ G) [Mono m] :
    Function.Injective (cohomologyOverFieldMap Ω g m 0).hom := by
  have hS : (ShortComplex.mk m (cokernel.π m) (cokernel.condition m)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel m) inferInstance inferInstance
  exact (exists_cohomologyOverField_longExactSequence Ω g hS).choose_spec.1

/-- If `H⁰(ker ev) = 0`, then `Γ(ev)` is injective. -/
theorem injective_gammaMap_of_subsingleton_kernel {F G : Y.Modules} (ev : F ⟶ G)
    (hz : Subsingleton (cohomologyOverField Ω g (kernel ev) 0)) :
    Function.Injective (gammaMap g ev) := by
  have hS := Costr.shortExact_kernel_image ev
  have hex := (exists_cohomologyOverField_longExactSequence Ω g hS).choose_spec.2.1 0
  have h1 : Function.Injective
      (cohomologyOverFieldMap Ω g (Abelian.factorThruImage ev) 0).hom := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, rfl⟩ := (hex a).1 ha
    rw [Subsingleton.elim b 0, map_zero]
  have h2 := injective_h0_of_mono g (Abelian.image.ι ev)
  have e : ev = Abelian.factorThruImage ev ≫ Abelian.image.ι ev := (Abelian.image.fac ev).symm
  intro x y hxy
  have i1 := injective_gammaMap_of_h0 g _ h1
  have i2 := injective_gammaMap_of_h0 g _ h2
  rw [e, gammaMap_comp, gammaMap_comp] at hxy
  exact i1 (i2 hxy)

end Injective

section XSide

variable {X : Over (Spec (.of ℂ))} [IsProper X.hom]

/-- **The `s_j` are independent** once `H⁰(E^∨) = 0` (`IsLMData`): `X` proper, `Γ(X, 𝒪_X) ≠ 0`. -/
theorem linearIndependent_of_hi_lmDual_eq_zero [Nontrivial Γ(X.left, ⊤)] (M : X.left.Modules)
    {h : ℕ} (s : Fin h → M.sections) (hz : hi X (lmDual M s) 0 = 0) :
    LinearIndependent ℂ (fun j => topVal X.hom (s j)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hfin : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom (trivialSheaf X.left h) 0) := by
    have := trivialSheaf_isCoherent X.left h
    exact finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom _ 0
  have hfinK : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom (lmDual M s) 0) :=
    Module.Finite.of_injective _
      (@injective_h0_of_mono ℂ _ X.left X.hom _ _ (kernel.ι (evalMap M s)) equalizer.ι_mono)
  have hsub : Subsingleton (cohomologyOverField ℂ X.hom (lmDual M s) 0) :=
    Module.finrank_zero_iff.mp hz
  have hinj := injective_gammaMap_of_subsingleton_kernel X.hom (evalMap M s) hsub
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let one : GammaΩ X.hom (structureModule X.left) := (1 : Γ(X.left, ⊤))
  let x : GammaΩ X.hom (trivialSheaf X.left h) := ∑ j, c j • gammaMap X.hom (ιF h j) one
  have hval : ∀ j, gammaMap X.hom (ιF h j ≫ evalMap M s) one = (s j).val (op ⊤) := fun j => by
    have hu : ιF (Y := X.left) h j ≫ evalMap M s = M.unitHomEquiv.symm (s j) := by
      have := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (evalMap M s) j
      exact this.symm.trans (congrArg _ (congrFun (M.freeHomEquiv.apply_symm_apply s) j))
    rw [hu]
    exact congrArg (fun σ : M.sections => σ.val (op ⊤)) (M.unitHomEquiv.apply_symm_apply (s j))
  have hx : gammaMap X.hom (evalMap M s) x = gammaMap X.hom (evalMap M s) 0 := by
    rw [map_zero, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc
    rw [map_smul]
    exact congrArg (c j • ·) (hval j)
  have hx0 := hinj hx
  have hπ : ∀ j k, gammaMap X.hom (πF h k) (gammaMap X.hom (ιF h j) one) =
      if j = k then one else 0 := fun j k => by
    have e := ιF_πF (Y := X.left) h j k
    change gammaMap X.hom (ιF h j ≫ πF h k) one = _
    split_ifs at e ⊢
    · exact congrArg (fun φ => gammaMap X.hom φ one) e
    · exact congrArg (fun φ => gammaMap X.hom φ one) e
  intro k
  have hk : gammaMap X.hom (πF h k) x = c k • one := by
    change gammaMap X.hom (πF h k) (∑ j, c j • gammaMap X.hom (ιF h j) one) = _
    rw [map_sum, Finset.sum_eq_single k]
    · rw [map_smul, hπ, ite_eq_left rfl]
    · intro j _ hjk; rw [map_smul, hπ, ite_eq_right hjk, smul_zero]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  have h0 : c k • one = 0 := hk.symm.trans (by rw [hx0, map_zero])
  exact (smul_eq_zero.mp h0).resolve_right (one_ne_zero (α := Γ(X.left, ⊤)))

end XSide

section Costr

open Stacks.Zeta Costr

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)

/-- The counit `i^* i_* A → A`, an isomorphism (Tag 08KS). -/
noncomputable def counitA :
    (Scheme.Modules.pullback (curveι L t)).obj (pushedLineBundle L t D) ≅ lineBundle L t D :=
  have := counit_isIso (curveι L t)
  @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction (curveι L t)).counit.app
    (lineBundle L t D)) (NatIso.isIso_app_of_isIso
    (Scheme.Modules.pullbackPushforwardAdjunction (curveι L t)).counit (lineBundle L t D))

/-- `ψ : 𝒪_C^h ≅ i^*𝒪_X^h → i^*i_*A ≅ A`, the restriction of the evaluation map. -/
noncomputable def psi : trivialSheaf _ (h0 (curveOf X L t) D) ⟶ lineBundle L t D :=
  (pullbackFreeIso (curveι L t) _).inv ≫
    (Scheme.Modules.pullback (curveι L t)).map (evSeq L t D s).g ≫ (counitA L t D).hom

/-- The sections `a_j ∈ H⁰(C, A)` adjoint to the `s_j`. -/
noncomputable def aSec : Fin (h0 (curveOf X L t) D) → (lineBundle L t D).sections :=
  (lineBundle L t D).freeHomEquiv (psi L t D s)

theorem obsSeq_g_comp :
    (obsSeq L t D K s).g ≫ lineBundle L t (K - D) ◁ (counitA L t D).hom =
      lineBundle L t (K - D) ◁ (pullbackFreeIso (curveι L t) _).hom ≫
        lineBundle L t (K - D) ◁ psi L t D s := by
  refine Eq.trans ?_ (MonoidalCategory.whiskerLeft_comp _ _ _)
  refine (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans ?_
  exact congrArg (fun φ => lineBundle L t (K - D) ◁ φ) (Iso.hom_inv_id_assoc _ _).symm

/-- **The `a_j` are the `s_j`**: `i_* a_j = s_j` as sections of `i_* A`. -/
theorem pushforwardSections_aSec (j : Fin (h0 (curveOf X L t) D)) :
    SheafOfModules.pushforwardSections (curveι L t).toRingCatSheafHom (aSec L t D s j) = s j := by
  have : (TopologicalSpace.Opens.map (curveι L t).base).Final := final_of_representablyFlat _
  let φ := (curveι L t).toRingCatSheafHom
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{0} φ
  let A := lineBundle L t D
  let u := (pushedLineBundle L t D).unitHomEquiv.symm (s j)
  have hu : SheafOfModules.ιFree j ≫ (evSeq L t D s).g = u := by
    have := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (evSeq L t D s).g j
    exact this.symm.trans (congrArg _ (congrFun
      ((pushedLineBundle L t D).freeHomEquiv.apply_symm_apply s) j))
  let p := SheafOfModules.pullbackObjUnitToUnit φ
  let P := SheafOfModules.pullback.{0} φ
  let pFI := pullbackFreeIso (curveι L t) (h0 (curveOf X L t) D)
  let ιF := SheafOfModules.ιFree
    (R := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) j
  let ιX := SheafOfModules.ιFree (R := X.left.ringCatSheaf) j
  have h1 : ιF ≫ pFI.inv = inv p ≫ P.map ιX := by
    refine (IsIso.eq_inv_comp p).2 ?_
    have hm := SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom φ j
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pFI.inv) hm.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (P.map ιX ≫ ·) pFI.hom_inv_id).trans
        (Category.comp_id _))))
  have h2 : ιF ≫ psi L t D s = inv p ≫ (adj.homEquiv _ _).symm u := by
    have e3 : (adj.homEquiv _ _).symm u = P.map u ≫ adj.counit.app A :=
      Adjunction.homEquiv_counit adj _ _ u
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ P.map (evSeq L t D s).g ≫ adj.counit.app A) h1).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (inv p ≫ ·) (Category.assoc _ _ _).symm).trans
      ((congrArg (fun z => inv p ≫ z ≫ adj.counit.app A)
            ((P.map_comp _ _).symm.trans (congrArg P.map hu))).trans
      (congrArg (inv p ≫ ·) e3.symm)))))
  have h3 : SheafOfModules.unitToPushforwardObjUnit φ ≫
      (SheafOfModules.pushforward.{0} φ).map (ιF ≫ psi L t D s) = u := by
    have e4 : SheafOfModules.unitToPushforwardObjUnit φ ≫
        (SheafOfModules.pushforward.{0} φ).map (ιF ≫ psi L t D s) =
        (adj.homEquiv _ _) p ≫
          (SheafOfModules.pushforward.{0} φ).map (inv p ≫ (adj.homEquiv _ _).symm u) := by
      rw [h2]
      exact congrArg (· ≫ _)
        (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ).symm
    exact e4.trans ((adj.homEquiv_naturality_right _ _).symm.trans
      ((congrArg (adj.homEquiv _ _) (IsIso.hom_inv_id_assoc p _)).trans
        ((adj.homEquiv _ _).apply_symm_apply u)))
  exact (SheafOfModules.pushforwardSections_unitHomEquiv φ (ιF ≫ psi L t D s)).trans
    ((congrArg _ h3).trans ((pushedLineBundle L t D).unitHomEquiv.apply_symm_apply (s j)))

/-- The value of `a_j` on `C` is the value of `s_j` on `X`. -/
theorem aSec_val (j : Fin (h0 (curveOf X L t) D)) :
    (aSec L t D s j).val (op ⊤) = (s j).val (op ⊤) :=
  congrArg (fun σ => σ.val (op ⊤)) (pushforwardSections_aSec L t D s j)

/-- `ker H⁰(B ⊗ i^*𝒪_X^h → B ⊗ i^*i_*A) ≃ ker Γ(B ⊗ ψ)`. -/
noncomputable def kerObsEquiv :
    LinearMap.ker (cohomologyOverFieldMap ℂ (curveOf X L t) (obsSeq L t D K s).g 0).hom ≃ₗ[ℂ]
      LinearMap.ker (gammaMap (curveOf X L t) (lineBundle L t (K - D) ◁ psi L t D s)) :=
  (kerH0Equiv (curveOf X L t) _).trans (kerEquivOfComm _ _
    (gammaEquiv (curveOf X L t)
      (MonoidalCategory.whiskerLeftIso (lineBundle L t (K - D)) (pullbackFreeIso (curveι L t) _)))
    (gammaEquiv (curveOf X L t)
      (MonoidalCategory.whiskerLeftIso (lineBundle L t (K - D)) (counitA L t D)))
    (fun x => by
      exact (congrArg (fun φ => gammaMap (curveOf X L t) φ x) (obsSeq_g_comp L t D K s))))

/-- **Osservazione 1.7, given that the `a_j` are independent**:
`H⁰(B ⊗ im r) ≃ ker μ₀(C, D)`, on the thesis's sequence. -/
theorem nonempty_h0_costrSeq_X₃_equiv (hs : IsLMData L t D s)
    (hb : LinearIndependent ℂ (fun j => topVal (curveOf X L t) (aSec L t D s j))) :
    letI := ffAlg (curveOf X L t)
    Nonempty (cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0 ≃ₗ[ℂ]
      LinearMap.ker (petriMap (curveOf X L t) D K)) := by
  let := ffAlg (curveOf X L t)
  have : FiniteDimensional ℂ (GammaΩ (curveOf X L t) (lineBundle L t D)) :=
    finiteDimensional_gamma_rep (curveOf X L t) D
  have hcard : Fintype.card (Fin (h0 (curveOf X L t) D)) =
      Module.finrank ℂ (GammaΩ (curveOf X L t) (lineBundle L t D)) := by
    rw [Fintype.card_fin]
    exact (finrank_gamma_rep (curveOf X L t) D).symm
  have hpsi : psi L t D s = (lineBundle L t D).freeHomEquiv.symm (aSec L t D s) :=
    ((lineBundle L t D).freeHomEquiv.symm_apply_apply _).symm
  obtain ⟨e⟩ := nonempty_ker_equiv_ker_petriMap_swap (curveOf X L t) D K
    (RRBridge.mulSections (curveOf X L t) (RRBridge.rep _ (K - D)) (RRBridge.rep _ D))
    (RRBridge.mulSections_tmul _ _ _)
  refine ⟨(h0ImageEquivKer L t D K s hs).trans ((kerObsEquiv L t D K s).trans
    ((LinearEquiv.ofEq _ _ (by rw [hpsi])).trans
      ((kerWhiskerEquiv (curveOf X L t) _ (lineBundle L t (K - D)) (lineBundle L t D)
        (aSec L t D s) hb hcard).trans e)))⟩

end Costr

end R2
end AbelianPetri

namespace AbelianPetri
namespace R2

section Final

open Stacks.Zeta Costr

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)

theorem topVal_aSec_smul (c : ℂ) (j : Fin (h0 (curveOf X L t) D)) :
    c • topVal (curveOf X L t) (aSec L t D s j) = c • topVal X.hom (s j) := by
  rw [topVal, aSec_val]
  rfl

theorem linearIndependent_aSec
    (hlin : LinearIndependent ℂ (fun j => topVal X.hom (s j))) :
    LinearIndependent ℂ (fun j => topVal (curveOf X L t) (aSec L t D s j)) := by
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc
  refine hlin c (Eq.trans ?_ hc)
  exact Finset.sum_congr rfl fun j _ => (topVal_aSec_smul L t D s (c j) j).symm

include L t in
theorem nontrivial_gammaTop_X : Nontrivial Γ(X.left, ⊤) :=
  RingHom.domain_nontrivial (curveι L t).appTop.hom

/-- **Osservazione 1.7 on the thesis's sequence**: for `X` proper and `IsLMData`,
`H⁰(C, B ⊗ im r) ≃ ker μ₀(C, D)`. -/
theorem nonempty_h0_X₃_equiv_ker_petriMap [IsProper X.hom] (hs : IsLMData L t D s) :
    letI := ffAlg (curveOf X L t)
    Nonempty (cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0 ≃ₗ[ℂ]
      LinearMap.ker (petriMap (curveOf X L t) D K)) := by
  have := nontrivial_gammaTop_X L t
  exact nonempty_h0_costrSeq_X₃_equiv L t D K s hs (linearIndependent_aSec L t D s
    (linearIndependent_of_hi_lmDual_eq_zero _ s hs.2))

end Final

end R2
end AbelianPetri
