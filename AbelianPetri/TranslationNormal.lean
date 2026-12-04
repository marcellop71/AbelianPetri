/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.BNStrata
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishing
import StacksFrontier.AlgebraicGeometry.Bridge.SchemeBridge
import StacksFrontier.AlgebraicGeometry.Modules.LocallyTrivialSections
import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic
import StacksFrontier.AlgebraicGeometry.ZeroSchemeAnnihilation.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Tangent.Defs
import StacksFrontier.AlgebraicGeometry.Variety.Tangent.RelativeEmbeddingDimensionForms
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic
import StacksFrontier.AlgebraicGeometry.PullbackInvertible.RingedSpace

/-! ## Part 1: `T₀X` as a `ℂ`-vector space -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace AbelianPetri
namespace InfBN

/-- `A[ε] → B[ε]` from `A → B`. -/
noncomputable def dualMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    DualNumber A →+* DualNumber B where
  toFun x := TrivSqZeroExt.inl (φ x.fst) + TrivSqZeroExt.inr (φ x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, mul_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem dualMap_fst {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x) :
    (dualMap φ x).fst = φ x.fst := by simp [dualMap]
@[simp] theorem dualMap_snd {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x) :
    (dualMap φ x).snd = φ x.snd := by simp [dualMap]

theorem dualMap_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (φ : A →+* B)
    (ψ : B →+* D) : (dualMap ψ).comp (dualMap φ) = dualMap (ψ.comp φ) := by
  ext x <;> simp

theorem dualMap_id {A : Type} [CommRing A] : dualMap (RingHom.id A) = RingHom.id _ := by
  ext x <;> simp

theorem dualMap_algebraMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    (dualMap φ).comp (algebraMap A (DualNumber A)) = (algebraMap B (DualNumber B)).comp φ := by
  ext x <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem fst_dualMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    (TrivSqZeroExt.fstHom B B B).toRingHom.comp (dualMap φ) =
      φ.comp (TrivSqZeroExt.fstHom A A A).toRingHom :=
  RingHom.ext fun x => by simp

section Origin

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [LocallyOfFiniteType X.hom]

omit [LocallyOfFiniteType X.hom] in
theorem eta_comp : η[X].left ≫ X.hom = 𝟙 _ := by
  simp

/-- The origin, as a closed point. -/
noncomputable def originPt : closedPoints X.left :=
  pointEquivClosedPoint X.hom ⟨η[X].left, eta_comp X⟩

/-- `κ(x₀) ≅ ℂ`. -/
noncomputable def rIso : X.left.residueField (originPt X).1 ≅ CommRingCat.of ℂ :=
  residueFieldIsoBase X.hom _ (originPt X).2

theorem eta_eq : η[X].left = pointOfClosedPoint X.hom _ (originPt X).2 :=
  congrArg Subtype.val ((pointEquivClosedPoint X.hom).left_inv ⟨_, eta_comp X⟩).symm

/-- `Spec κ(x₀)[ε] → Spec ℂ[ε]`. -/
noncomputable abbrev specDualToC : Spec (.of (DualNumber (X.left.residueField (originPt X).1))) ⟶
    Spec (.of (DualNumber ℂ)) :=
  Spec.map (CommRingCat.ofHom (dualMap (rIso X).inv.hom))

/-- `Spec ℂ[ε] → Spec κ(x₀)[ε]`. -/
noncomputable abbrev specDualToK : Spec (.of (DualNumber ℂ)) ⟶
    Spec (.of (DualNumber (X.left.residueField (originPt X).1))) :=
  Spec.map (CommRingCat.ofHom (dualMap (rIso X).hom.hom))

theorem specDualToK_toC : specDualToK X ≫ specDualToC X = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext1
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id]
  rw [dualMap_comp, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, dualMap_id]

theorem specDualToC_toK : specDualToC X ≫ specDualToK X = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext1
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id]
  rw [dualMap_comp, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, dualMap_id]

/-- `Spec ℂ ≅ Spec κ(x₀)` maps: the residue identities. -/
theorem fromSpec_origin : Spec.map (rIso X).inv ≫ η[X].left =
    X.left.fromSpecResidueField (originPt X).1 := by
  rw [eta_eq]
  change Spec.map (rIso X).inv ≫ (Spec.map (rIso X).hom ≫ X.left.fromSpecResidueField _) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rw [Iso.hom_inv_id, Spec.map_id, Category.id_comp]

theorem specMap_rIso_inv : Spec.map (rIso X).inv =
    Spec.map (X.hom.residueFieldMap (originPt X).1) ≫
      (Spec (.of ℂ)).fromSpecResidueField (X.hom (originPt X).1) := by
  rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  exact SpecMap_residueFieldIsoBase_inv X.hom _ _

theorem specDualToC_closed : dualNumberClosedPoint X.left (originPt X).1 ≫ specDualToC X =
    Spec.map (rIso X).inv ≫ dualClosedPoint := by
  rw [dualNumberClosedPoint, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  exact fst_dualMap (rIso X).inv.hom

theorem specDualToK_closed : dualClosedPoint ≫ specDualToK X =
    Spec.map (rIso X).hom ≫ dualNumberClosedPoint X.left (originPt X).1 := by
  rw [dualNumberClosedPoint, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  exact fst_dualMap (rIso X).hom.hom

theorem specDualToC_structure : specDualToC X ≫ dualStructure =
    Spec.map (CommRingCat.ofHom (algebraMap (X.left.residueField (originPt X).1)
      (DualNumber (X.left.residueField (originPt X).1)))) ≫ Spec.map (rIso X).inv := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  exact (dualMap_algebraMap (rIso X).inv.hom)

theorem specDualToK_structure : specDualToK X ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (X.left.residueField (originPt X).1)
        (DualNumber (X.left.residueField (originPt X).1)))) ≫ Spec.map (rIso X).inv =
    dualStructure := by
  rw [← specDualToC_structure, ← Category.assoc, specDualToK_toC, Category.id_comp]

/-- **Tangent vectors at the origin are the dotted arrows of Stacks 0B2A at `x₀`.** -/
noncomputable def tangentEquiv : TangentVector X ≃ DottedTangentArrow X.hom (originPt X).1 where
  toFun ξ := ⟨specDualToC X ≫ ξ.ξ, by
      rw [← Category.assoc, specDualToC_closed, Category.assoc, ξ.origin, fromSpec_origin], by
      rw [Category.assoc, ξ.overC, specDualToC_structure, dualNumberBasePoint, specMap_rIso_inv]⟩
  invFun θ := ⟨specDualToK X ≫ θ.1, by
      rw [Category.assoc, θ.2.2, dualNumberBasePoint, ← specMap_rIso_inv, specDualToK_structure], by
      rw [← Category.assoc, specDualToK_closed, Category.assoc, θ.2.1, ← fromSpec_origin,
        ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]⟩
  left_inv ξ := by
    cases ξ
    simp only [TangentVector.mk.injEq]
    rw [← Category.assoc, specDualToK_toC, Category.id_comp]
  right_inv θ := by
    apply Subtype.ext
    change specDualToC X ≫ specDualToK X ≫ θ.1 = θ.1
    rw [← Category.assoc, specDualToC_toK, Category.id_comp]

/-- The `κ(x₀)`-structure of Stacks 0B2B. -/
noncomputable abbrev dottedStr := dottedTangentArrowModule X.hom (originPt X).1

noncomputable instance : AddCommGroup (TangentVector X) :=
  letI := (dottedStr X).addCommGroup
  (tangentEquiv X).addCommGroup

/-- **`T₀X` as a `ℂ`-vector space** (through `ℂ ≅ κ(x₀)`). -/
noncomputable instance : Module ℂ (TangentVector X) :=
  letI := (dottedStr X).addCommGroup
  letI := (dottedStr X).module
  letI : Module ℂ (DottedTangentArrow X.hom (originPt X).1) :=
    Module.compHom _ (rIso X).inv.hom
  ((tangentEquiv X).addEquiv).module ℂ


/-- `TangentVector X ≃ DottedTangentArrow` is semilinear along `ℂ ≅ κ(x₀)`, so the ranks agree. -/
theorem rank_tangentVector :
    Module.rank ℂ (TangentVector X) =
      Module.rank (X.left.residueField (originPt X).1) (DottedTangentArrow X.hom (originPt X).1) :=
  rank_eq_of_equiv_equiv (rIso X).inv.hom (tangentEquiv X).addEquiv
    (ConcreteCategory.bijective_of_isIso (rIso X).inv)
    (fun _ _ => (tangentEquiv X).apply_symm_apply _)

/-- **`dim T₀X = 2`** for an abelian surface: `X → Spec ℂ` is smooth of relative dimension `2`
(`smoothOfRelativeDimension_two`), so the dotted arrows at `x₀` form a `2`-dimensional
`κ(x₀)`-space (Stacks 0CBK, `finrank_dottedTangentArrow_of_smoothOfRelativeDimension`). -/
theorem finrank_tangentVector [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) :
    Module.finrank ℂ (TangentVector X) = 2 := by
  have := smoothOfRelativeDimension_two X hdim
  have h :=
    Scheme.Hom.finrank_dottedTangentArrow_of_smoothOfRelativeDimension X.hom 2 (originPt X).1
  rw [Module.finrank, rank_tangentVector]
  exact h

end Origin

end InfBN
end AbelianPetri

/-! ## the naturality lemma for normal sections (general: `j`, `σ` with `j ≫ σ = j`) -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
namespace InfBN
namespace Nat

variable {A B C D Y Y' X : Scheme.{0}}

/-- `τ_g : g^* L → j_* ιC^* L` for `j ≫ g = ιC`: restriction of `g^* L` to `C`, identified with
`ιC^* L`. -/
noncomputable def tauN (j : C ⟶ Y) (g : Y ⟶ X) (ιC : C ⟶ X) (h : j ≫ g = ιC) (L : X.Modules) :
    (Scheme.Modules.pullback g).obj L ⟶
      (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback ιC).obj L) :=
  (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _ ≫
    (Scheme.Modules.pushforward j).map ((Scheme.Modules.pullbackComp j g).hom.app L ≫
      (Scheme.Modules.pullbackCongr h).hom.app L)

/-- The transpose along `f ≫ h` is the transpose along `h` of the transpose along `f`. -/
theorem unit_comp_map (f : A ⟶ B) (h : B ⟶ D) (M : D.Modules) (N : A.Modules)
    (ψ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback h).obj M) ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ h)).unit.app M ≫
      (Scheme.Modules.pushforward (f ≫ h)).map ((Scheme.Modules.pullbackComp f h).inv.app M ≫ ψ) ≫
        (Scheme.Modules.pushforwardComp f h).inv.app N =
    (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app M ≫
      (Scheme.Modules.pushforward h).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _ ≫
        (Scheme.Modules.pushforward f).map ψ) := by
  have hu := AlgebraicGeometry.pullbackComp_unit f h M
  have hn := (Scheme.Modules.pushforwardComp f h).hom.naturality ψ
  simp only [Functor.comp_map] at hn
  have hn' : (Scheme.Modules.pushforwardComp f h).hom.app _ ≫
      (Scheme.Modules.pushforward (f ≫ h)).map ψ ≫ (Scheme.Modules.pushforwardComp f h).inv.app N =
      (Scheme.Modules.pushforward h).map ((Scheme.Modules.pushforward f).map ψ) := by
    rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, hu, Category.assoc, Category.assoc,
    Category.assoc, hn', Functor.map_comp]

theorem pushforwardCongr_rfl_inv_app (j : C ⟶ Y) (N : C.Modules) :
    (Scheme.Modules.pushforwardCongr (rfl : j = j)).inv.app N = 𝟙 _ := by
  ext U x
  simp

theorem tauN_congr (j₁ j₂ : C ⟶ Y) (h : j₁ = j₂) (g : Y ⟶ X) (ιC : C ⟶ X) (h₁ : j₁ ≫ g = ιC)
    (h₂ : j₂ ≫ g = ιC) (L : X.Modules) :
    tauN j₂ g ιC h₂ L ≫ (Scheme.Modules.pushforwardCongr h).inv.app _ = tauN j₁ g ιC h₁ L := by
  subst h
  rw [pushforwardCongr_rfl_inv_app, Category.comp_id]

/-- Associativity of the pullback identifications, with the identification to `ιC^* L`. -/
theorem pullbackComp_assoc_congr (j : C ⟶ Y') (σ : Y' ⟶ Y) (g : Y ⟶ X) (ιC : C ⟶ X)
    (h₁ : j ≫ σ ≫ g = ιC) (h₂ : (j ≫ σ) ≫ g = ιC) (L : X.Modules) :
    (Scheme.Modules.pullbackComp j σ).hom.app ((Scheme.Modules.pullback g).obj L) ≫
      (Scheme.Modules.pullbackComp (j ≫ σ) g).hom.app L ≫
        (Scheme.Modules.pullbackCongr h₂).hom.app L =
    (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackComp σ g).hom.app L) ≫
      (Scheme.Modules.pullbackComp j (σ ≫ g)).hom.app L ≫
        (Scheme.Modules.pullbackCongr h₁).hom.app L := by
  subst h₂
  have hassoc := CategoryTheory.NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_associativity j σ g) L
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.comp_obj, Category.id_comp, eqToHom_app] at hassoc
  have k : (Scheme.Modules.pullbackComp j σ).hom.app ((Scheme.Modules.pullback g).obj L) ≫
      (Scheme.Modules.pullbackComp (j ≫ σ) g).hom.app L =
      (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackComp σ g).hom.app L) ≫
        (Scheme.Modules.pullbackComp j (σ ≫ g)).hom.app L ≫ eqToHom (by simp) := by
    rw [← hassoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [reassoc_of% k]
  simp [Scheme.Modules.pullbackCongr, eqToHom_app]

/-- **Naturality of `τ` under a morphism of thickenings `σ : Y' → Y` over `C`** (`j' ≫ σ = j`).
With `ρ : g^* L → σ_* (σ ≫ g)^* L` the pullback along `σ`, `ρ ≫ σ_* τ_{σ ≫ g} = τ_g ≫ e`, where
`e : j_* N ≅ σ_* j'_* N` comes from `j' ≫ σ = j`. -/
theorem tauN_natural (j' : C ⟶ Y') (j : C ⟶ Y) (σ : Y' ⟶ Y) (g : Y ⟶ X) (ιC : C ⟶ X)
    (hσ : j' ≫ σ = j) (hg : j ≫ g = ιC) (hg' : j' ≫ σ ≫ g = ιC) (L : X.Modules) :
    ((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app _ ≫
      (Scheme.Modules.pushforward σ).map ((Scheme.Modules.pullbackComp σ g).hom.app L)) ≫
      (Scheme.Modules.pushforward σ).map (tauN j' (σ ≫ g) ιC hg' L) =
    tauN j g ιC hg L ≫ (Scheme.Modules.pushforwardCongr hσ).inv.app _ ≫
      (Scheme.Modules.pushforwardComp j' σ).inv.app _ := by
  have h₂ : (j' ≫ σ) ≫ g = ιC := by rw [hσ, hg]
  rw [← Category.assoc (tauN j g ιC hg L), tauN_congr (j' ≫ σ) j hσ g ιC h₂ hg L]
  have e1 : (Scheme.Modules.pullbackComp (j' ≫ σ) g).hom.app L ≫
      (Scheme.Modules.pullbackCongr h₂).hom.app L =
      (Scheme.Modules.pullbackComp j' σ).inv.app ((Scheme.Modules.pullback g).obj L) ≫
        ((Scheme.Modules.pullbackComp j' σ).hom.app ((Scheme.Modules.pullback g).obj L) ≫
          (Scheme.Modules.pullbackComp (j' ≫ σ) g).hom.app L ≫
            (Scheme.Modules.pullbackCongr h₂).hom.app L) := by
    rw [Iso.inv_hom_id_app_assoc]
  unfold tauN
  rw [e1]
  simp only [Category.assoc]
  rw [unit_comp_map, pullbackComp_assoc_congr j' σ g ιC hg' h₂ L]
  simp only [← Functor.map_comp]
  congr 2
  rw [← Adjunction.unit_naturality_assoc]
  simp only [Functor.map_comp]

/-- A morphism into a pushforward intertwines multiplication by `a` and by `σ^♯ a`. -/
theorem globalSmul_comp_pushforward (σ : Y ⟶ X) {M : X.Modules} {M' : Y.Modules}
    (ρ : M ⟶ (Scheme.Modules.pushforward σ).obj M') (a : Γ(X, ⊤)) :
    (Stacks.RegularSequence.globalSmulCenter X a).app M ≫ ρ =
      ρ ≫ (Scheme.Modules.pushforward σ).map
        ((Stacks.RegularSequence.globalSmulCenter Y (σ.appTop a)).app M') := by
  ext U m
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app]
  change ρ.app U (X.presheaf.map U.leTop.op a • m) =
    Y.presheaf.map (σ ⁻¹ᵁ U).leTop.op (σ.appTop a) • ρ.app U m
  rw [Scheme.Modules.Hom.app_smul]
  change σ.app U (X.presheaf.map U.leTop.op a) • ρ.app U m = _
  congr 1
  have := Scheme.Hom.naturality σ U.leTop.op
  exact congrArg (fun φ => φ.hom a) this

theorem presheaf_map_top_self {Z : Scheme.{0}} (M : Z.Modules) (i : (⊤ : Z.Opens) ⟶ ⊤)
    (y : Γ(M, ⊤)) : M.presheaf.map i.op y = y := by
  rw [Subsingleton.elim i (𝟙 _)]
  simp

theorem ring_map_top_self {Z : Scheme.{0}} (i : (⊤ : Z.Opens) ⟶ ⊤) (a : Γ(Z, ⊤)) :
    Z.presheaf.map i.op a = a := by
  rw [Subsingleton.elim i (𝟙 _)]
  simp

theorem globalSmulCenter_mul_app (a b : Γ(Y, ⊤)) (M : Y.Modules) :
    (Stacks.RegularSequence.globalSmulCenter Y (a * b)).app M =
      (Stacks.RegularSequence.globalSmulCenter Y b).app M ≫
        (Stacks.RegularSequence.globalSmulCenter Y a).app M := by
  ext U m
  change Y.presheaf.map U.leTop.op (a * b) • m =
    Y.presheaf.map U.leTop.op a • Y.presheaf.map U.leTop.op b • m
  rw [map_mul, mul_smul]

/-- **The normal section `w` of `g` relative to `ε`**: `w = Φ_g(v)` for the `v ∈ H⁰(C, j^* g^* L)`
with `iota v = g^* t` for every `iota : j_* j^* g^* L → g^* L` with `restriction ≫ iota = ε`. -/
def INormal (j : C ⟶ Y) (g : Y ⟶ X) (ιC : C ⟶ X) (hg : j ≫ g = ιC) (L : X.Modules)
    (ε : Γ(Y, ⊤)) (t : Γ(L, ⊤)) (w : Γ((Scheme.Modules.pullback ιC).obj L, ⊤)) : Prop :=
  ∃ v : Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L), ⊤),
    ((Scheme.Modules.pullbackComp j g).hom.app L ≫ (Scheme.Modules.pullbackCongr hg).hom.app L).app
      ⊤ v = w ∧
    ∀ iota : (Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L)) ⟶
          (Scheme.Modules.pullback g).obj L,
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _ ≫ iota =
          (Stacks.RegularSequence.globalSmulCenter Y ε).app _ →
        iota.app ⊤ v = pullbackGlobalSections g L t

theorem iNormal_congr (j : C ⟶ Y) {g₁ g₂ : Y ⟶ X} (h : g₁ = g₂) (ιC : C ⟶ X) (h₁ : j ≫ g₁ = ιC)
    (h₂ : j ≫ g₂ = ιC) (L : X.Modules) (ε : Γ(Y, ⊤)) (t : Γ(L, ⊤))
    (w : Γ((Scheme.Modules.pullback ιC).obj L, ⊤)) (H : INormal j g₁ ιC h₁ L ε t w) :
    INormal j g₂ ιC h₂ L ε t w := by
  subst h
  exact H

/-- **The naturality lemma.** If `σ : Y → Y` fixes `C` (`j ≫ σ = j`) and `σ^♯ ε = a ε`, the
normal section of `σ ≫ g` is `a|_C` times the normal section of `g`. -/
theorem iNormal_scale (j : C ⟶ Y) (σ : Y ⟶ Y) (g : Y ⟶ X) (ιC : C ⟶ X) (hσ : j ≫ σ = j)
    (hg : j ≫ g = ιC) (hg' : j ≫ σ ≫ g = ιC) (L : X.Modules) (ε a : Γ(Y, ⊤))
    (hσε : σ.appTop ε = a * ε) (t : Γ(L, ⊤))
    [hepi : Epi ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
      ((Scheme.Modules.pullback g).obj L))]
    (iota : (Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L)) ⟶
          (Scheme.Modules.pullback g).obj L)
    (hι : (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _ ≫ iota =
      (Stacks.RegularSequence.globalSmulCenter Y ε).app _)
    (w : Γ((Scheme.Modules.pullback ιC).obj L, ⊤)) (hw : INormal j g ιC hg L ε t w) :
    INormal j (σ ≫ g) ιC hg' L ε t (j.appTop a • w) := by
  obtain ⟨v, hvw, hv⟩ := hw
  let Φ := (Scheme.Modules.pullbackComp j g).app L ≪≫ (Scheme.Modules.pullbackCongr hg).app L
  let Φ' := (Scheme.Modules.pullbackComp j (σ ≫ g)).app L ≪≫
    (Scheme.Modules.pullbackCongr hg').app L
  refine ⟨Φ'.inv.app ⊤ (j.appTop a • w), SectionsEqualizer.moduleIso_hom_inv_app Φ' _,
    fun iota' hι' => ?_⟩
  let iN := (Scheme.Modules.pushforward j).map Φ.inv ≫ iota
  let iN' := (Scheme.Modules.pushforward j).map Φ'.inv ≫ iota'
  have hτ : tauN j g ιC hg L ≫ iN = (Stacks.RegularSequence.globalSmulCenter Y ε).app _ := by
    have : ((Scheme.Modules.pullbackComp j g).hom.app L ≫
        (Scheme.Modules.pullbackCongr hg).hom.app L) ≫ Φ.inv = 𝟙 _ := Φ.hom_inv_id
    rw [tauN, Category.assoc, ← Functor.map_comp_assoc, this]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact hι
  have hτ' : tauN j (σ ≫ g) ιC hg' L ≫ iN' =
      (Stacks.RegularSequence.globalSmulCenter Y ε).app _ := by
    have : ((Scheme.Modules.pullbackComp j (σ ≫ g)).hom.app L ≫
        (Scheme.Modules.pullbackCongr hg').hom.app L) ≫ Φ'.inv = 𝟙 _ := Φ'.hom_inv_id
    rw [tauN, Category.assoc, ← Functor.map_comp_assoc, this]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact hι'
  have : IsIso ((Scheme.Modules.pushforward j).map ((Scheme.Modules.pullbackComp j g).hom.app L ≫
      (Scheme.Modules.pullbackCongr hg).hom.app L)) := by
    change IsIso ((Scheme.Modules.pushforward j).map Φ.hom)
    infer_instance
  have : Epi (tauN j g ιC hg L) := by
    unfold tauN
    exact epi_comp _ _
  let ρ := (Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app
      ((Scheme.Modules.pullback g).obj L) ≫
    (Scheme.Modules.pushforward σ).map ((Scheme.Modules.pullbackComp σ g).hom.app L)
  have key : iN ≫ ρ = (Scheme.Modules.pushforwardCongr hσ).inv.app _ ≫
      (Scheme.Modules.pushforwardComp j σ).inv.app _ ≫
        (Scheme.Modules.pushforward σ).map
          (iN' ≫ (Stacks.RegularSequence.globalSmulCenter Y a).app _) := by
    rw [← cancel_epi (tauN j g ιC hg L), reassoc_of% hτ]
    erw [globalSmul_comp_pushforward σ ρ ε]
    rw [hσε, ← reassoc_of% (tauN_natural j j σ g ιC hσ hg hg' L), ← Functor.map_comp,
      reassoc_of% hτ', globalSmulCenter_mul_app]
    rfl
  have hL : (iN ≫ ρ).app ⊤ w = pullbackGlobalSections (σ ≫ g) L t := by
    have hΦ : Φ.inv.app ⊤ (Φ.hom.app ⊤ v) = v := SectionsEqualizer.moduleIso_hom_inv_app Φ.symm v
    have h1 : iN.app ⊤ w = pullbackGlobalSections g L t := by
      change iota.app ⊤ (Φ.inv.app (j ⁻¹ᵁ ⊤) w) = _
      rw [SectionsEqualizer.moduleHom_app_preimage_top j Φ.inv w, ← hvw]
      exact (congrArg (iota.app ⊤) hΦ).trans (hv iota hι)
    change ((Scheme.Modules.pullbackComp σ g).hom.app L).app (σ ⁻¹ᵁ ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app _).app ⊤ (iN.app ⊤ w)) = _
    rw [h1]
    refine (SectionsEqualizer.moduleHom_app_preimage_top σ
      ((Scheme.Modules.pullbackComp σ g).hom.app L) _).trans ?_
    rw [← SectionsEqualizer.pullbackGlobalSections_comp σ g L t,
      SectionsEqualizer.pullbackGlobalSections_unit σ]
  let w' : Γ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback ιC).obj L), ⊤) := w
  have hR : ((Scheme.Modules.pushforwardCongr hσ).inv.app _ ≫
          (Scheme.Modules.pushforwardComp j σ).inv.app _ ≫
            (Scheme.Modules.pushforward σ).map
              (iN' ≫ (Stacks.RegularSequence.globalSmulCenter Y a).app _)).app ⊤ w =
      a • iN'.app ⊤ w' := by
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
      Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardCongr_inv_app_app]
    erw [ConcreteCategory.comp_apply, presheaf_map_top_self, ConcreteCategory.comp_apply,
      Stacks.RegularSequence.globalSmulCenter_app_app, ring_map_top_self,
      SectionsEqualizer.moduleHom_app_preimage_top σ iN']
    rfl
  have h0 : iota'.app ⊤ (Φ'.inv.app ⊤ (j.appTop a • w)) = a • iN'.app ⊤ w' := by
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul iN' a w')
    change _ = iota'.app ⊤ (Φ'.inv.app (j ⁻¹ᵁ ⊤) (j.appTop a • w))
    rw [SectionsEqualizer.moduleHom_app_preimage_top j Φ'.inv]
  exact h0.trans (hR.symm.trans ((congrArg (fun φ => φ.app ⊤ w) key).symm.trans hL))

/-! #### Two parameters: a morphism of thickenings `σ : Y' → Y` and two `ε`'s -/

/-- `Φ : j^* g^* L ≅ ιC^* L`. -/
noncomputable def phiIso (j : C ⟶ Y) (g : Y ⟶ X) (ιC : C ⟶ X) (hg : j ≫ g = ιC) (L : X.Modules) :
    (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L) ≅
      (Scheme.Modules.pullback ιC).obj L :=
  (Scheme.Modules.pullbackComp j g).app L ≪≫ (Scheme.Modules.pullbackCongr hg).app L

/-- `ρ : g^* L → σ_* (σ ≫ g)^* L`. -/
noncomputable def rhoMap (σ : Y' ⟶ Y) (g : Y ⟶ X) (L : X.Modules) :
    (Scheme.Modules.pullback g).obj L ⟶
      (Scheme.Modules.pushforward σ).obj ((Scheme.Modules.pullback (σ ≫ g)).obj L) :=
  (Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app _ ≫
    (Scheme.Modules.pushforward σ).map ((Scheme.Modules.pullbackComp σ g).hom.app L)

theorem rhoMap_pgs (σ : Y' ⟶ Y) (g : Y ⟶ X) (L : X.Modules) (t : Γ(L, ⊤)) :
    (rhoMap σ g L).app ⊤ (pullbackGlobalSections g L t) = pullbackGlobalSections (σ ≫ g) L t := by
  change ((Scheme.Modules.pullbackComp σ g).hom.app L).app (σ ⁻¹ᵁ ⊤)
    (((Scheme.Modules.pullbackPushforwardAdjunction σ).unit.app _).app ⊤
      (pullbackGlobalSections g L t)) = _
  refine (SectionsEqualizer.moduleHom_app_preimage_top σ
    ((Scheme.Modules.pullbackComp σ g).hom.app L) _).trans ?_
  rw [← SectionsEqualizer.pullbackGlobalSections_comp σ g L t,
    SectionsEqualizer.pullbackGlobalSections_unit σ]

/-- **The transfer identity** behind the naturality lemma: for `iota` with
`restriction ≫ iota = ε` on `Y` and `iota'` with `restriction ≫ iota' = ε'` on `Y'`, and
`σ^♯ ε = a ε'`: `ρ (iota (Φ⁻¹ w)) = a • iota' (Φ'⁻¹ w)`. -/
theorem transfer_app (j' : C ⟶ Y') (j : C ⟶ Y) (σ : Y' ⟶ Y) (g : Y ⟶ X) (ιC : C ⟶ X)
    (hσ : j' ≫ σ = j) (hg : j ≫ g = ιC) (hg' : j' ≫ σ ≫ g = ιC) (L : X.Modules)
    (ε : Γ(Y, ⊤)) (ε' a : Γ(Y', ⊤)) (hσε : σ.appTop ε = a * ε')
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
      ((Scheme.Modules.pullback g).obj L))]
    (iota : (Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L)) ⟶
          (Scheme.Modules.pullback g).obj L)
    (hι : (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _ ≫ iota =
      (Stacks.RegularSequence.globalSmulCenter Y ε).app _)
    (iota' : (Scheme.Modules.pushforward j').obj
        ((Scheme.Modules.pullback j').obj ((Scheme.Modules.pullback (σ ≫ g)).obj L)) ⟶
          (Scheme.Modules.pullback (σ ≫ g)).obj L)
    (hι' : (Scheme.Modules.pullbackPushforwardAdjunction j').unit.app _ ≫ iota' =
      (Stacks.RegularSequence.globalSmulCenter Y' ε').app _)
    (w : Γ((Scheme.Modules.pullback ιC).obj L, ⊤)) :
    (rhoMap σ g L).app ⊤ (iota.app ⊤ ((phiIso j g ιC hg L).inv.app ⊤ w)) =
      a • iota'.app ⊤ ((phiIso j' (σ ≫ g) ιC hg' L).inv.app ⊤ w) := by
  let Φ := phiIso j g ιC hg L
  let Φ' := phiIso j' (σ ≫ g) ιC hg' L
  let iN := (Scheme.Modules.pushforward j).map Φ.inv ≫ iota
  let iN' := (Scheme.Modules.pushforward j').map Φ'.inv ≫ iota'
  have hτ : tauN j g ιC hg L ≫ iN = (Stacks.RegularSequence.globalSmulCenter Y ε).app _ := by
    have : ((Scheme.Modules.pullbackComp j g).hom.app L ≫
        (Scheme.Modules.pullbackCongr hg).hom.app L) ≫ Φ.inv = 𝟙 _ := Φ.hom_inv_id
    rw [tauN, Category.assoc, ← Functor.map_comp_assoc, this]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact hι
  have hτ' : tauN j' (σ ≫ g) ιC hg' L ≫ iN' =
      (Stacks.RegularSequence.globalSmulCenter Y' ε').app _ := by
    have : ((Scheme.Modules.pullbackComp j' (σ ≫ g)).hom.app L ≫
        (Scheme.Modules.pullbackCongr hg').hom.app L) ≫ Φ'.inv = 𝟙 _ := Φ'.hom_inv_id
    rw [tauN, Category.assoc, ← Functor.map_comp_assoc, this]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact hι'
  have : IsIso ((Scheme.Modules.pushforward j).map ((Scheme.Modules.pullbackComp j g).hom.app L ≫
      (Scheme.Modules.pullbackCongr hg).hom.app L)) := by
    change IsIso ((Scheme.Modules.pushforward j).map Φ.hom)
    infer_instance
  have : Epi (tauN j g ιC hg L) := by
    unfold tauN
    exact epi_comp _ _
  let ρ := rhoMap σ g L
  have key : iN ≫ ρ = (Scheme.Modules.pushforwardCongr hσ).inv.app _ ≫
      (Scheme.Modules.pushforwardComp j' σ).inv.app _ ≫
        (Scheme.Modules.pushforward σ).map
          (iN' ≫ (Stacks.RegularSequence.globalSmulCenter Y' a).app _) := by
    rw [← cancel_epi (tauN j g ιC hg L), reassoc_of% hτ]
    erw [globalSmul_comp_pushforward σ ρ ε]
    rw [hσε, ← reassoc_of% (tauN_natural j' j σ g ιC hσ hg hg' L), ← Functor.map_comp,
      reassoc_of% hτ', globalSmulCenter_mul_app]
    rfl
  let w' : Γ((Scheme.Modules.pushforward j').obj ((Scheme.Modules.pullback ιC).obj L), ⊤) := w
  have hR : ((Scheme.Modules.pushforwardCongr hσ).inv.app _ ≫
          (Scheme.Modules.pushforwardComp j' σ).inv.app _ ≫
            (Scheme.Modules.pushforward σ).map
              (iN' ≫ (Stacks.RegularSequence.globalSmulCenter Y' a).app _)).app ⊤ w =
      a • iN'.app ⊤ w' := by
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
      Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardCongr_inv_app_app]
    erw [ConcreteCategory.comp_apply, presheaf_map_top_self, ConcreteCategory.comp_apply,
      Stacks.RegularSequence.globalSmulCenter_app_app, ring_map_top_self,
      SectionsEqualizer.moduleHom_app_preimage_top σ iN']
    rfl
  have hl : (iN ≫ ρ).app ⊤ w = ρ.app ⊤ (iota.app ⊤ (Φ.inv.app ⊤ w)) := by
    change ρ.app ⊤ (iota.app ⊤ (Φ.inv.app (j ⁻¹ᵁ ⊤) w)) = _
    rw [SectionsEqualizer.moduleHom_app_preimage_top j Φ.inv w]
  have hr : iN'.app ⊤ w' = iota'.app ⊤ (Φ'.inv.app ⊤ w) := by
    change iota'.app ⊤ (Φ'.inv.app (j' ⁻¹ᵁ ⊤) w) = _
    rw [SectionsEqualizer.moduleHom_app_preimage_top j' Φ'.inv w]
  rw [← hr]
  exact hl.symm.trans ((congrArg (fun φ => φ.app ⊤ w) key).trans hR)

/-- **The naturality lemma, two parameters.** If `g^* t = iota₁ (Φ⁻¹ w₁) + iota₂ (Φ⁻¹ w₂)` with
`restriction ≫ iotaₖ = εₖ`, and `σ : Y' → Y` over `C` has `σ^♯ εₖ = aₖ ε'`, then the normal section
of `σ ≫ g` (relative to `ε'`) is `a₁|_C w₁ + a₂|_C w₂`. -/
theorem iNormal_transfer₂ (j' : C ⟶ Y') (j : C ⟶ Y) (σ : Y' ⟶ Y) (g : Y ⟶ X) (ιC : C ⟶ X)
    (hσ : j' ≫ σ = j) (hg : j ≫ g = ιC) (hg' : j' ≫ σ ≫ g = ιC) (L : X.Modules)
    (ε₁ ε₂ : Γ(Y, ⊤)) (ε' a₁ a₂ : Γ(Y', ⊤)) (h₁ : σ.appTop ε₁ = a₁ * ε')
    (h₂ : σ.appTop ε₂ = a₂ * ε') (t : Γ(L, ⊤))
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
      ((Scheme.Modules.pullback g).obj L))]
    (iota₁ iota₂ : (Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj L)) ⟶
          (Scheme.Modules.pullback g).obj L)
    (hι₁ : (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _ ≫ iota₁ =
      (Stacks.RegularSequence.globalSmulCenter Y ε₁).app _)
    (hι₂ : (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _ ≫ iota₂ =
      (Stacks.RegularSequence.globalSmulCenter Y ε₂).app _)
    (w₁ w₂ : Γ((Scheme.Modules.pullback ιC).obj L, ⊤))
    (ht : iota₁.app ⊤ ((phiIso j g ιC hg L).inv.app ⊤ w₁) +
      iota₂.app ⊤ ((phiIso j g ιC hg L).inv.app ⊤ w₂) = pullbackGlobalSections g L t) :
    INormal j' (σ ≫ g) ιC hg' L ε' t (j'.appTop a₁ • w₁ + j'.appTop a₂ • w₂) := by
  let Φ' := phiIso j' (σ ≫ g) ιC hg' L
  refine ⟨Φ'.inv.app ⊤ (j'.appTop a₁ • w₁ + j'.appTop a₂ • w₂),
    SectionsEqualizer.moduleIso_hom_inv_app Φ' _, fun iota' hι' => ?_⟩
  have hs : ∀ (a : Γ(Y', ⊤)) (w : Γ((Scheme.Modules.pullback ιC).obj L, ⊤)),
      iota'.app ⊤ (Φ'.inv.app ⊤ (j'.appTop a • w)) = a • iota'.app ⊤ (Φ'.inv.app ⊤ w) := by
    intro a w
    rw [Scheme.Modules.Hom.app_smul]
    let x : Γ((Scheme.Modules.pushforward j').obj
      ((Scheme.Modules.pullback j').obj ((Scheme.Modules.pullback (σ ≫ g)).obj L)), ⊤) :=
      Φ'.inv.app ⊤ w
    exact Scheme.Modules.Hom.app_smul iota' a x
  have hadd : ∀ x y : Γ((Scheme.Modules.pullback ιC).obj L, ⊤),
      iota'.app ⊤ (Φ'.inv.app ⊤ (x + y)) =
        iota'.app ⊤ (Φ'.inv.app ⊤ x) + iota'.app ⊤ (Φ'.inv.app ⊤ y) := by
    intro x y
    let x' : Γ((Scheme.Modules.pushforward j').obj
      ((Scheme.Modules.pullback j').obj ((Scheme.Modules.pullback (σ ≫ g)).obj L)), ⊤) :=
      Φ'.inv.app ⊤ x
    let y' : Γ((Scheme.Modules.pushforward j').obj
      ((Scheme.Modules.pullback j').obj ((Scheme.Modules.pullback (σ ≫ g)).obj L)), ⊤) :=
      Φ'.inv.app ⊤ y
    have h : (Φ'.inv.app ⊤ (x + y) : Γ((Scheme.Modules.pushforward j').obj
      ((Scheme.Modules.pullback j').obj ((Scheme.Modules.pullback (σ ≫ g)).obj L)), ⊤)) =
        x' + y' := map_add _ x y
    rw [h]
    exact map_add _ x' y'
  refine Eq.trans ?_ (rhoMap_pgs σ g L t)
  rw [← ht, map_add (ConcreteCategory.hom ((rhoMap σ g L).app ⊤)),
    transfer_app j' j σ g ιC hσ hg hg' L ε₁ ε' a₁ h₁ iota₁ hι₁ iota' hι' w₁,
    transfer_app j' j σ g ιC hσ hg hg' L ε₂ ε' a₂ h₂ iota₂ hι₂ iota' hι' w₂, hadd, hs, hs]
  rfl

end Nat
end InfBN
end AbelianPetri

/-! ## Part 2: the normal map of the translations -/

/-!
# The normal map of the translations through `iota`

For `ξ` a tangent vector at the origin, `g = transMap ξ : C[ε] → X` is `(c, ε) ↦ c + εξ` and
`M = g^* L`. Multiplication by `ε` on `M` factors as `M → j_* j^* M →iota M` (`j : C → C[ε]` the
closed fibre), `iota` is a monomorphism, and `g^* t`, which vanishes on `C`, is `iota u` for a
unique
`u ∈ H⁰(C, j^* M) = H⁰(C, N_C)`: `nTrans ξ := u`. The two exactness facts of `M` over `ℂ[ε]`
(`EpsExact`) are proved (`epsExact`, from `kerEps` and `torsEps`). Part 1 is `T₀X` as a
`ℂ`-space with `dim T₀X = 2` (`finrank_tangentVector`); the end proves
`TranslationsIndependentConcrete` from `∂ ∘ nTrans = dφ_L` (`ConnectingNTrans`) and
`T₀K(L) = 0` (`TangentKernelZero`).

`shear^* (p^* L)` is not `p^* L` (class `ε · dφ_L(ξ)`), and a section of `M` vanishing on `C` need
not be `ε •` a global section, so `u` is defined through `iota`, not through a global lift.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Zeta
open scoped MonObj

namespace AbelianPetri
namespace InfBN

variable {X : Over (Spec (.of ℂ))} [GrpObj X] (L : X.left.Modules) (t : Γ(L, ⊤))

/-- `C[ε] → X`, `(c, ε) ↦ c + ε ξ`. -/
noncomputable def transMap (ξ : TangentVector X) :
    pullback (curveOf X L t) dualStructure ⟶ X.left :=
  curveEps L t ≫ ξ.translate ≫ pullback.fst X.hom dualStructure

/-- The closed fibre `C → C[ε]`. -/
noncomputable def closedC :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme ⟶
      pullback (curveOf X L t) dualStructure :=
  pullback.lift (𝟙 _) (curveOf X L t ≫ dualClosedPoint) (by
    rw [Category.id_comp, Category.assoc, dualClosedPoint_comp_dualStructure', Category.comp_id])

omit [GrpObj X] in
theorem closedC_curveEps : closedC L t ≫ curveEps L t = curveι L t ≫ (sigmaO X).left := by
  apply pullback.hom_ext
  · simp only
        [Category.assoc, closedC, curveEps, pullback.lift_fst, pullback.lift_fst_assoc, sigmaO,
      Over.homMk_left, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, closedC, curveEps, pullback.lift_snd, sigmaO, Over.homMk_left]
    rfl

/-- On the closed fibre the translation is the inclusion of `C`. -/
theorem closedC_transMap (ξ : TangentVector X) : closedC L t ≫ transMap L t ξ = curveι L t := by
  rw [transMap, reassoc_of% closedC_curveEps, reassoc_of% sigma_translate]
  simp [sigmaO]

omit [GrpObj X] in
/-- `t|_C = 0`. -/
theorem curveι_t_eq_zero
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] :
    pullbackGlobalSections (curveι L t) L t = 0 := by
  rw [← restrictionUnit_top L t t]
  obtain ⟨s, hs⟩ : ∃ s : L.sections, s.eval (op ⊤) = t :=
    ⟨_, Stacks.Divisors.sectionsOfTop_eval_top L t⟩
  have h := Stacks.Tag0C6KSectionIdeal.restrictionUnit_app_eq_zero X.left L s ⊤
  rw [hs] at h
  exact h


/-! ### `ε`-factorisation in an abelian category -/


theorem exists_eps_factor {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {M N : 𝒜} (e : M ⟶ M) (r : M ⟶ N)
    (hz1 : e ≫ r = 0) (h1 : (ShortComplex.mk e r hz1).Exact) [Epi r]
    (hz2 : e ≫ e = 0) (h2 : (ShortComplex.mk e e hz2).Exact) :
    ∃ iota : N ⟶ M, r ≫ iota = e ∧ Mono iota ∧
      ∀ {Z : 𝒜} (σ : Z ⟶ M), σ ≫ r = 0 → ∃ k : Z ⟶ N, k ≫ iota = σ := by
  have hc := h1.gIsCokernel
  obtain ⟨iota, hι⟩ := CokernelCofork.IsColimit.desc' hc e hz2
  have hiota' : r ≫ iota = e := hι
  have hιr : iota ≫ r = 0 := by
    rw [← cancel_epi r, ← Category.assoc, hiota', hz1, comp_zero]
  have hmono : Mono iota := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z a ha
    obtain ⟨Z', π, hπ, b, hb⟩ := surjective_up_to_refinements_of_epi r a
    have : b ≫ e = 0 := by rw [← hiota', ← Category.assoc, ← hb, Category.assoc, ha, comp_zero]
    obtain ⟨Z'', π', hπ', c, hc'⟩ := h2.exact_up_to_refinements b this
    rw [← cancel_epi π, ← cancel_epi π', comp_zero, comp_zero, hb, ← Category.assoc, hc']
    simp only [Category.assoc]
    change c ≫ e ≫ r = 0
    rw [hz1, comp_zero]
  refine ⟨iota, hiota', hmono, fun σ hσ => ?_⟩
  -- `(iota, r)` is exact: compare with `(e, r)`
  let φ : ShortComplex.mk e r hz1 ⟶ ShortComplex.mk iota r hιr :=
    { τ₁ := r, τ₂ := 𝟙 _, τ₃ := 𝟙 _, comm₁₂ := by simp [hiota'], comm₂₃ := by simp }
  have hex : (ShortComplex.mk iota r hιr).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h1
  have hk := hex.fIsKernel
  obtain ⟨k, hk'⟩ := KernelFork.IsLimit.lift' hk σ hσ
  exact ⟨k, hk'⟩


/-! ### Global sections as maps from `𝒪` -/

section Top


variable {Y : Scheme.{0}}

/-- `1 ∈ Γ(𝒪_Y, ⊤)` as a section of the unit module. -/
noncomputable abbrev oneTop (Y : Scheme.{0}) :
    (SheafOfModules.unit Y.ringCatSheaf).val.obj (op ⊤) :=
  (1 : Γ(Y, ⊤))

/-- The morphism `𝒪_Y ⟶ F` of a global section. -/
noncomputable def homOfTop (F : Y.Modules) (x : Γ(F, ⊤)) :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ F :=
  F.unitHomEquiv.symm (Stacks.Divisors.sectionsOfTop F x)

theorem homOfTop_top (F : Y.Modules) (x : Γ(F, ⊤)) :
    (homOfTop F x).val.app (op ⊤) (oneTop Y) = x := by
  rw [homOfTop]
  erw [SheafOfModules.unitHomEquiv_symm_val_app_one]
  exact Stacks.Divisors.sectionsOfTop_eval_top F x

theorem hom_ext_top {F : Y.Modules} (k₁ k₂ : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ F)
    (h : k₁.val.app (op ⊤) (oneTop Y) = k₂.val.app (op ⊤) (oneTop Y)) : k₁ = k₂ := by
  apply F.unitHomEquiv.injective
  apply Subtype.ext
  funext U
  have e : ∀ k : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ F, (F.unitHomEquiv k).val U =
      F.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op (k.val.app (op ⊤) (oneTop Y)) := by
    intro k
    change k.val.app U (1 : Y.presheaf.obj U) = _
    rw [← PresheafOfModules.naturality_apply]
    congr 1
    exact (map_one (Y.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom).symm
  rw [e, e, h]

theorem homOfTop_comp_eq (F G : Y.Modules) (x : Γ(F, ⊤)) (f : F ⟶ G) :
    homOfTop F x ≫ f = homOfTop G (f.app ⊤ x) := by
  apply hom_ext_top
  rw [homOfTop_top]
  change f.val.app (op ⊤) ((homOfTop F x).val.app (op ⊤) (oneTop Y)) = _
  rw [homOfTop_top]
  rfl


end Top

/-! ### `iota` and the normal section -/

variable {X : Over (Spec (.of ℂ))} [GrpObj X] (L : X.left.Modules) (t : Γ(L, ⊤))

/-- `ε` as a function on `C[ε]`. -/
noncomputable abbrev epsY : Γ(pullback (curveOf X L t) dualStructure, ⊤) :=
  (pullback.snd (curveOf X L t) dualStructure).appTop.hom Sard.epsT

/-- `M = g^* L` on `C[ε]`. -/
noncomputable abbrev transBundle (ξ : TangentVector X) :
    (pullback (curveOf X L t) dualStructure).Modules :=
  (Scheme.Modules.pullback (transMap L t ξ)).obj L

/-- Multiplication by `ε` on `M`. -/
noncomputable abbrev epsMap (ξ : TangentVector X) : transBundle L t ξ ⟶ transBundle L t ξ :=
  (Stacks.RegularSequence.globalSmulCenter _ (epsY L t)).app (transBundle L t ξ)

/-- Restriction `M → j_* j^* M` to the closed fibre. -/
noncomputable abbrev unitC (ξ : TangentVector X) :
    transBundle L t ξ ⟶ (Scheme.Modules.pushforward (closedC L t)).obj
      ((Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).unit.app (transBundle L t ξ)

/-- **Named (true, general): `M` over `ℂ[ε]`.** For an invertible (more generally `ℂ[ε]`-flat,
quasi-coherent) `M` on `C[ε]`: `M →ε M → j_* j^* M` is exact with the restriction an epimorphism
(`C` is cut out by `ε`; restriction to a closed subscheme of a quasi-coherent module is onto, with
kernel `ε M`), and `M →ε M →ε M` is exact (locally `M ≅ A[ε]` and `ker ε = ε A[ε]`). -/
def EpsExact : Prop :=
  ∀ ξ : TangentVector X,
    (∃ hz : epsMap L t ξ ≫ unitC L t ξ = 0, (ShortComplex.mk _ _ hz).Exact) ∧
    Epi (unitC L t ξ) ∧
    (∃ hz : epsMap L t ξ ≫ epsMap L t ξ = 0, (ShortComplex.mk _ _ hz).Exact)

/-- `j^* M ≅ N_C` on global sections (`j ≫ g = curveι`). -/
noncomputable def transN (ξ : TangentVector X)
    (v : Γ((Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ), ⊤)) :
    Γ(normalBundle L t, ⊤) :=
  ((Scheme.Modules.pullbackCongr (closedC_transMap L t ξ)).hom.app L).app ⊤
    (((Scheme.Modules.pullbackComp (closedC L t) (transMap L t ξ)).hom.app L).app ⊤ v)

theorem iso_app_top_eq_zero {Y : Scheme} {F G : Y.Modules} (e : F ≅ G) (y : Γ(F, ⊤))
    (h : e.hom.app ⊤ y = 0) : y = 0 := by
  have h1 := SectionsEqualizer.moduleIso_hom_inv_app e.symm y
  simp only [Iso.symm_hom, Iso.symm_inv] at h1
  rw [← h1, h, map_zero]

/-- `g^* t` vanishes on the closed fibre. -/
theorem unitC_pullback_t
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (ξ : TangentVector X) :
    (unitC L t ξ).app ⊤ (pullbackGlobalSections (transMap L t ξ) L t) = 0 := by
  have h : transN L t ξ (pullbackGlobalSections (closedC L t) _
      (pullbackGlobalSections (transMap L t ξ) L t)) = 0 := by
    rw [transN, SectionsEqualizer.pullbackGlobalSections_comp,
      SectionsEqualizer.pullbackGlobalSections_congr, curveι_t_eq_zero]
  have h' :=
    iso_app_top_eq_zero ((Scheme.Modules.pullbackComp (closedC L t) (transMap L t ξ)).app L) _
    (iso_app_top_eq_zero ((Scheme.Modules.pullbackCongr (closedC_transMap L t ξ)).app L) _ h)
  rw [SectionsEqualizer.pullbackGlobalSections_unit] at h'
  exact h'

/-- **`u` is the normal section of the translation by `ξ`**: `u` is the image in `N_C` of the
`v ∈ H⁰(C, j^* M)` with `iota v = g^* t`, for the `iota : j_* j^* M → M` with `restriction ≫ iota =
ε`. -/
def IsTranslationNormal (ξ : TangentVector X) (u : H0N L t) : Prop :=
  ∃ v : Γ((Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ), ⊤),
    u = (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom
      (transN L t ξ v) ∧
    ∀ iota : (Scheme.Modules.pushforward (closedC L t)).obj
        ((Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ)) ⟶ transBundle L t ξ,
      unitC L t ξ ≫ iota = epsMap L t ξ → iota.app ⊤ v = pullbackGlobalSections (transMap L t ξ) L t

/-- **Existence and uniqueness of the normal section** from `EpsExact`. -/
theorem existsUnique_translationNormal
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (h : EpsExact L t) (ξ : TangentVector X) : ∃! u : H0N L t, IsTranslationNormal L t ξ u := by
  obtain ⟨⟨hz1, h1⟩, hepi, ⟨hz2, h2⟩⟩ := h ξ
  obtain ⟨iota, hι, hmono, hlift⟩ := exists_eps_factor _ _ hz1 h1 hz2 h2
  set σ := pullbackGlobalSections (transMap L t ξ) L t
  obtain ⟨k, hk⟩ := hlift (homOfTop (transBundle L t ξ) σ)
    ((homOfTop_comp_eq _ _ σ (unitC L t ξ)).trans (hom_ext_top _ _
      ((homOfTop_top _ _).trans (by rw [unitC_pullback_t]; rfl))))
  have hval : ∀ v, iota.app ⊤ v = σ → v = k.val.app (op ⊤) (oneTop _) := by
    intro v hv
    have : homOfTop _ v = k := (cancel_mono iota).1
      ((homOfTop_comp_eq _ _ v iota).trans ((congrArg (homOfTop _) hv).trans hk.symm))
    exact (homOfTop_top _ v).symm.trans (congrArg (fun f => f.val.app (op ⊤) (oneTop _)) this)
  have hιeq : ∀ iota', unitC L t ξ ≫ iota' = epsMap L t ξ → iota' = iota := fun iota' h' =>
    (cancel_epi (unitC L t ξ)).1 (h'.trans hι.symm)
  refine ⟨_, ⟨k.val.app (op ⊤) (oneTop _), rfl, fun iota' h' => ?_⟩, ?_⟩
  · rw [hιeq iota' h']
    exact (congrArg (fun f => f.val.app (op ⊤) (oneTop _)) hk).trans (homOfTop_top _ σ)
  · rintro u ⟨v, rfl, hv⟩
    rw [hval v (hv iota hι)]

open Classical in
/-- **The normal map of the translations**, `ξ ↦ (D_ξ t)|_C`. -/
noncomputable def nTrans (ξ : TangentVector X) : H0N L t :=
  if h : ∃ u, IsTranslationNormal L t ξ u then h.choose else 0

theorem nTrans_spec [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (h : EpsExact L t) (ξ : TangentVector X) : IsTranslationNormal L t ξ (nTrans L t ξ) := by
  have he : ∃ u, IsTranslationNormal L t ξ u := (existsUnique_translationNormal L t h ξ).exists
  rw [nTrans, dite_eq_left he]
  exact he.choose_spec

theorem nTrans_eq [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (h : EpsExact L t) (ξ : TangentVector X) (u : H0N L t) (hu : IsTranslationNormal L t ξ u) :
    nTrans L t ξ = u :=
  (existsUnique_translationNormal L t h ξ).unique (nTrans_spec L t h ξ) hu

/-! ### `EpsExact` from two facts about the structure sheaf of `C[ε]` -/

section EpsExactProof

/-- `ε` restricted to an open of `C[ε]`. -/
noncomputable abbrev epsAt (U : (pullback (curveOf X L t) dualStructure).Opens) :
    (pullback (curveOf X L t) dualStructure).ringCatSheaf.obj.obj (Opposite.op U) :=
  (pullback (curveOf X L t) dualStructure).ringCatSheaf.obj.map (TopologicalSpace.Opens.leTop U).op
    (epsY L t)

instance : IsClosedImmersion (closedC L t) := by
  have : IsClosedImmersion dualClosedPoint :=
    IsClosedImmersion.spec_of_surjective _ fun x => ⟨TrivSqZeroExt.inl x, by simp⟩
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_closedFibre (curveOf X L t)).flip
    inferInstance

omit [GrpObj X] in
theorem closedC_appTop_eps : (closedC L t).appTop (epsY L t) = 0 := by
  have h1 : closedC L t ≫ pullback.snd (curveOf X L t) dualStructure =
      curveOf X L t ≫ dualClosedPoint := pullback.lift_snd _ _ _
  have h2 : dualClosedPoint.appTop Sard.epsT = 0 := by
    have := congrArg (fun φ => φ.hom DualNumber.eps)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    rw [Sard.epsT]
    erw [← this]
    simp
  change
      ((pullback.snd (curveOf X L t) dualStructure).appTop ≫ (closedC L t).appTop).hom Sard.epsT = 0
  rw [← Scheme.Hom.comp_appTop, h1, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
      RingHom.comp_apply,
    h2, map_zero]

omit [GrpObj X] in
/-- `ε` lies in the kernel of `𝒪_{C[ε]} → j_* 𝒪_C` on every open. -/
theorem eps_mem_ker (U : (pullback (curveOf X L t) dualStructure).Opens) :
    epsAt L t U ∈ RingHom.ker ((closedC L t).toLRSHom.c.app (Opposite.op U)).hom := by
  change ((closedC L t).toLRSHom.c.app (Opposite.op U)).hom (epsAt L t U) = 0
  have h := congrArg (fun φ => φ.hom (epsY L t))
    ((closedC L t).toLRSHom.c.naturality (TopologicalSpace.Opens.leTop U).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  have h0 : ((closedC L t).toLRSHom.c.app (Opposite.op ⊤)).hom (epsY L t) = 0 :=
    closedC_appTop_eps L t
  erw [h, h0, map_zero]

/-- **Named (true): the kernel of `𝒪_{C[ε]} → j_* 𝒪_C` is `ε 𝒪_{C[ε]}` on affine opens**
(`Γ(V) = A[ε] → A`). -/
def KerEps : Prop :=
  ∀ (V : (pullback (curveOf X L t) dualStructure).affineOpens)
    (a : (pullback (curveOf X L t) dualStructure).ringCatSheaf.obj.obj (Opposite.op V.1)),
    a ∈ RingHom.ker ((closedC L t).toLRSHom.c.app (Opposite.op V.1)).hom →
      ∃ b, a = epsAt L t V.1 * b

/-- **Named (true): `ε`-torsion of `𝒪_{C[ε]}` is `ε 𝒪_{C[ε]}` on affine opens** (`A[ε]`). -/
def TorsEps : Prop :=
  ∀ (V : (pullback (curveOf X L t) dualStructure).affineOpens)
    (a : (pullback (curveOf X L t) dualStructure).ringCatSheaf.obj.obj (Opposite.op V.1)),
    epsAt L t V.1 * a = 0 → ∃ b, a = epsAt L t V.1 * b

omit [GrpObj X] in
theorem eps_zero_of_ann (F : (pullback (curveOf X L t) dualStructure).Modules)
    (h : ∀ (U : (pullback (curveOf X L t) dualStructure).Opens)
      (a : (pullback (curveOf X L t) dualStructure).ringCatSheaf.obj.obj (Opposite.op U)),
      a ∈ RingHom.ker ((closedC L t).toLRSHom.c.app (Opposite.op U)).hom →
        ∀ m : F.val.obj (Opposite.op U), a • m = 0) :
    (Stacks.RegularSequence.globalSmulCenter _ (epsY L t)).app F = 0 := by
  ext U m
  exact h _ _ (eps_mem_ker L t _) m

omit [GrpObj X] in
theorem ker_res {U V : (pullback (curveOf X L t) dualStructure).Opens}
    (hVU : V ≤ U)
        (a : (pullback (curveOf X L t) dualStructure).ringCatSheaf.obj.obj (Opposite.op U))
    (ha : a ∈ RingHom.ker ((closedC L t).toLRSHom.c.app (Opposite.op U)).hom) :
    (pullback (curveOf X L t) dualStructure).ringCatSheaf.obj.map (homOfLE hVU).op a ∈
      RingHom.ker ((closedC L t).toLRSHom.c.app (Opposite.op V)).hom := by
  change ((closedC L t).toLRSHom.c.app (Opposite.op V)).hom _ = 0
  have ha' : ((closedC L t).toLRSHom.c.app (Opposite.op U)).hom a = 0 := ha
  refine
      (congrArg (fun φ => φ.hom a) ((closedC L t).toLRSHom.c.naturality (homOfLE hVU).op)).trans ?_
  simp only [CommRingCat.hom_comp]
  exact (congrArg (CommRingCat.Hom.hom _) ha').trans (map_zero _)

omit [GrpObj X] in
theorem epsAt_mul_self (U : (pullback (curveOf X L t) dualStructure).Opens) :
    epsAt L t U * epsAt L t U = 0 := by
  have : epsY L t * epsY L t = 0 := by
    rw [epsY, ← map_mul, Sard.epsT, ← map_mul, DualNumber.eps_mul_eps, map_zero, map_zero]
  change ((pullback (curveOf X L t) dualStructure).presheaf.map
      (TopologicalSpace.Opens.leTop U).op).hom (epsY L t) *
    ((pullback (curveOf X L t) dualStructure).presheaf.map
      (TopologicalSpace.Opens.leTop U).op).hom (epsY L t) = 0
  rw [← map_mul, this, map_zero]

/-- **`EpsExact` from `KerEps` and `TorsEps`.** -/
theorem epsExact_of
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (hK : KerEps L t) (hT : TorsEps L t) : EpsExact L t := by
  intro ξ
  have hN := eps_zero_of_ann L t ((Scheme.Modules.pushforward (closedC L t)).obj
      ((Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ)))
    ((Stacks.Tag08KS.essImage_pushforward_iff_of_isClosedImmersion (closedC L t) _).mp
      ⟨_, ⟨Iso.refl _⟩⟩)
  have hf : epsMap L t ξ ≫ unitC L t ξ = 0 := by
    have := (Stacks.RegularSequence.globalSmulCenter _ (epsY L t)).naturality (unitC L t ξ)
    erw [epsMap, ← this, hN, comp_zero]
  have hQ : (Stacks.RegularSequence.globalSmulCenter _ (epsY L t)).app
      (cokernel (epsMap L t ξ)) = 0 := by
    rw [← cancel_epi (cokernel.π (epsMap L t ξ)), comp_zero]
    have := (Stacks.RegularSequence.globalSmulCenter _ (epsY L t)).naturality
      (cokernel.π (epsMap L t ξ))
    erw [this]
    exact cokernel.condition _
  have hannQ : ∀ (U : (pullback (curveOf X L t) dualStructure).Opens)
      (a : (pullback (curveOf X L t) dualStructure).ringCatSheaf.obj.obj (Opposite.op U)),
      a ∈ RingHom.ker ((closedC L t).toLRSHom.c.app (Opposite.op U)).hom →
        ∀ m : (cokernel (epsMap L t ξ)).val.obj (Opposite.op U), a • m = 0 := by
    intro U a ha m
    apply Scheme.Modules.eq_zero_of_locally_affine (cokernel (epsMap L t ξ)) (a • m)
    intro V hVU
    have hres := (cokernel (epsMap L t ξ)).val.map_smul (homOfLE hVU).op a m
    erw [hres]
    obtain ⟨b, hb⟩ := hK V _ (ker_res L t hVU a ha)
    rw [hb, mul_smul]
    have h0 := congrArg (fun f => f.val.app (Opposite.op V.1)
      (b • (cokernel (epsMap L t ξ)).val.map (homOfLE hVU).op m)) hQ
    exact h0
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)).unit.app
      (cokernel (epsMap L t ξ))) :=
    (Stacks.Tag08KS.isIso_unit_app_iff_of_isClosedImmersion (closedC L t) _).mpr hannQ
  obtain ⟨e, he⟩ := Stacks.RegularSectionSequence.exists_cokernelIso_of_isIso_unit_app
    (Scheme.Modules.pullbackPushforwardAdjunction (closedC L t)) (epsMap L t ξ) hf
  have hz2 : epsMap L t ξ ≫ epsMap L t ξ = 0 := by
    ext U m
    let εU : Γ(pullback (curveOf X L t) dualStructure, U) := epsAt L t U
    change εU • εU • m = 0
    rw [← mul_smul]
    have h0 : εU * εU = 0 := epsAt_mul_self L t U
    rw [h0, zero_smul]
  refine ⟨⟨hf, ?_⟩, ?_, ⟨hz2, ?_⟩⟩
  · let φ : ShortComplex.mk (epsMap L t ξ) (cokernel.π _) (cokernel.condition _) ⟶
        ShortComplex.mk _ _ hf :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := e.hom, comm₁₂ := by simp, comm₂₃ := by simp [he] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
  · have : unitC L t ξ = cokernel.π _ ≫ e.hom := he.symm
    rw [this]
    infer_instance
  · refine Scheme.Modules.exact_of_affinewise _
      (fun W => Nonempty
          (Γ(transBundle L t ξ, W.1) ≃ₗ[Γ(pullback (curveOf X L t) dualStructure, W.1)]
        Γ(pullback (curveOf X L t) dualStructure, W.1))) ?_ ?_
    · intro x U hx
      obtain ⟨W', hxW', hW'⟩ :=
        Stacks.Tag0C6KZeroSchemeAnnihilation.exists_local_section_linearEquiv
        _ (transBundle L t ξ) x
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
        (pullback (curveOf X L t) dualStructure).isBasis_affineOpens.exists_subset_of_mem_open
          (show x ∈ (U ⊓ W' : TopologicalSpace.Opens _) from ⟨hx, hxW'⟩) (U ⊓ W').isOpen
      exact ⟨⟨W, hW⟩, hW' W (le_trans hWU inf_le_right), hxW, le_trans hWU inf_le_left⟩
    · rintro W ⟨e⟩ β hβ
      let εW : Γ(pullback (curveOf X L t) dualStructure, W.1) := epsAt L t W.1
      have hβ' : εW • β = 0 := hβ
      have h1 : εW * e β = 0 := by
        have := congrArg e hβ'
        rw [map_smul, map_zero] at this
        exact this
      obtain ⟨b, hb⟩ := hT W (e β) h1
      let b' : Γ(pullback (curveOf X L t) dualStructure, W.1) := b
      refine ⟨e.symm b', ?_⟩
      have h2 : e.symm (εW • b') = εW • e.symm b' := e.symm.map_smul εW b'
      have h3 : εW • b' = e β := by rw [hb]; rfl
      change εW • e.symm b' = β
      exact h2.symm.trans (by rw [h3, e.symm_apply_apply])


omit [GrpObj X] in
/-- **`TorsEps`**: `Γ(V)` is flat over `ℂ[ε]` (`C[ε] → Spec ℂ[ε]` is a base change of
`C → Spec ℂ`), so `ker(ε ·) = ε Γ(V)` (`Sard.EpsSeq.ker_eps_smul`). -/
theorem torsEps : TorsEps L t := by
  intro V a ha
  let g := pullback.snd (curveOf X L t) dualStructure
  let φV := Stacks.Coherent.baseSectionHom (DualNumber ℂ) g V.1
  let : Algebra (DualNumber ℂ) Γ(pullback (curveOf X L t) dualStructure, V.1) := φV.toAlgebra
  have : Module.Flat (DualNumber ℂ) Γ(pullback (curveOf X L t) dualStructure, V.1) :=
    Sard.EpsSeq.flat_baseSectionHom' g V
  let a' : Γ(pullback (curveOf X L t) dualStructure, V.1) := a
  have hφ : φV DualNumber.eps = epsAt L t V.1 := rfl
  have h0 : (DualNumber.eps : DualNumber ℂ) • a' = 0 := by
    rw [Algebra.smul_def]
    exact (congrArg (· * a') hφ).trans ha
  obtain ⟨b, hb⟩ :=
    Sard.EpsSeq.ker_eps_smul (M := Γ(pullback (curveOf X L t) dualStructure, V.1)) a' h0
  refine ⟨b, ?_⟩
  rw [Algebra.smul_def] at hb
  exact hb.trans (congrArg (· * b) hφ)

omit [GrpObj X] in
/-- **`KerEps`**: `C` is the fibre of `C[ε] → Spec ℂ[ε]` over `ε = 0`, so the kernel of
`Γ(V) → Γ(C, j⁻¹ V)` is `ε Γ(V)` (`Sard.EpsSeq.ker_eq_baseIdealSheaf'`). -/
theorem kerEps : KerEps L t := by
  intro V a ha
  obtain ⟨-, hker⟩ := Sard.EpsSeq.ker_eq_baseIdealSheaf' (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
    (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩) (pullback.snd (curveOf X L t) dualStructure) (closedC L t)
    (curveOf X L t) (isPullback_closedFibre (curveOf X L t))
  have h1 : (closedC L t).ker.ideal V = RingHom.ker ((closedC L t).app V.1).hom :=
    Scheme.Hom.ker_apply _ V
  have h2 := congrArg (fun I => Scheme.IdealSheafData.ideal I V) hker
  simp only [pow_one] at h2
  rw [Stacks.Coherent.baseIdealSheaf_ideal_eq_map] at h2
  have hmem : a ∈ (closedC L t).ker.ideal V := by rw [h1]; exact ha
  rw [h2, show RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom = Sard.EpsSeq.epsIdeal from rfl,
    Sard.EpsSeq.epsIdeal_eq_span, Ideal.map_span, Set.image_singleton] at hmem
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨b, hb.symm.trans (mul_comm _ _)⟩

/-- **`EpsExact`, unconditionally.** -/
theorem epsExact [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] :
    EpsExact L t :=
  epsExact_of L t (kerEps L t) (torsEps L t)

end EpsExactProof

/-- **Named (true): the concrete translations are independent modulo the restrictions.**
Proved below from `ConnectingNTrans` (`∂ ∘ nTrans = dφ_L`) and `TangentKernelZero` (`T₀K(L) = 0`),
with `dim T₀X = 2` and `restrictionCodim` (`translationsIndependentConcrete_of`). -/
def TranslationsIndependentConcrete (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules) :
    Prop :=
  TranslationsIndependentFor X L (nTrans L)


/-! ### `TranslationsIndependentConcrete` from `∂ ∘ nTrans = dφ_L` and `T₀K(L) = 0` -/

section Independence

/-- `H¹(X, 𝒪_X)`. -/
noncomputable abbrev H1O (X : Over (Spec (.of ℂ))) : Type :=
  cohomologyOverField ℂ X.hom (SheafOfModules.unit X.left.ringCatSheaf) 1

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom] (L : X.left.Modules)

/-- **Named: `∂ ∘ nTrans = dφ_L`.** `D : T₀X → H¹(𝒪_X)` stands for `±dφ_L`, `ξ ↦ ξ ⌟ c₁(L)`.
For every curve `C = V(t)` there is a map `∂ : H⁰(C, N_C) → H¹(𝒪_X)` exact after the restriction
`H⁰(X, L) → H⁰(C, N_C)` (the connecting map of `0 → 𝒪_X → L → L|_C → 0`: its kernel is the
span of the restrictions) with `∂ (nTrans ξ) = D ξ`. The connecting map is not exposed by the
library (`exists_cohomologyOverField_longExactSequence` gives it existentially, through a private
`restrictToBase`), so `∂` is fixed by its kernel, which is all that is used. -/
def ConnectingNTrans (D : TangentVector X →ₗ[ℂ] H1O X) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)], ∃ δ : H0N L t →ₗ[ℂ] H1O X,
    LinearMap.ker δ = Submodule.span ℂ (Set.range (normalOfLinear L t)) ∧
      ∀ ξ : TangentVector X, δ (nTrans L t ξ) = D ξ

/-- **Named (narrow): `T₀K(L) = 0`**, the kernel of `D = dφ_L` (the tangent space at the origin
of `K(L) = ker φ_L`) is zero: `K(L)` is finite, hence étale in characteristic `0`. -/
def TangentKernelZero (D : TangentVector X →ₗ[ℂ] H1O X) : Prop :=
  LinearMap.ker D = ⊥

/-- **`TranslationsIndependentConcrete` from `∂ ∘ nTrans = dφ_L`, `T₀K(L) = 0`, `dim T₀X = 2`
and the codimension bound.** Modulo the restrictions `W`, `∂` descends to `H⁰(N_C)/W → H¹(𝒪_X)`
and carries the span of the classes of `nTrans` onto `range dφ_L`, of dimension `dim T₀X = 2`. -/
theorem translationsIndependentConcrete_of [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (D : TangentVector X →ₗ[ℂ] H1O X)
    (hD : ConnectingNTrans L D) (hK : TangentKernelZero D) :
    TranslationsIndependentConcrete X L := by
  intro t _
  obtain ⟨δ, hker, hδ⟩ := hD t
  obtain ⟨hfin, -⟩ := restrictionCodim hdim L hamp t
  set W := Submodule.span ℂ (Set.range (normalOfLinear L t))
  let δ' : (H0N L t ⧸ W) →ₗ[ℂ] H1O X := W.liftQ δ hker.ge
  set S := Submodule.span ℂ (W.mkQ '' Set.range (nTrans L t))
  have hcomp : (fun ξ => δ' (W.mkQ (nTrans L t ξ))) = D := funext fun ξ => hδ ξ
  have hmap : S.map δ' = LinearMap.range D := by
    rw [Submodule.map_span, ← Set.image_comp, ← Set.range_comp]
    change Submodule.span ℂ (Set.range (fun ξ => δ' (W.mkQ (nTrans L t ξ)))) = _
    rw [hcomp, ← LinearMap.coe_range, Submodule.span_eq]
  have h2 : Module.finrank ℂ (LinearMap.range D) = 2 := by
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hK), finrank_tangentVector X hdim]
  unfold TranslationsIndependent
  calc 2 = Module.finrank ℂ (S.map δ') := by rw [hmap, h2]
    _ ≤ Module.finrank ℂ S := Submodule.finrank_map_le δ' S

end Independence


/-! ### `∃ D, ConnectingNTrans ∧ TangentKernelZero` from the narrow statements -/

section KernelReduction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom] (L : X.left.Modules)

/-- `W_t`: the span of the restrictions `s|_C`. -/
noncomputable abbrev restrSpan (t : Γ(L, ⊤)) : Submodule ℂ (H0N L t) :=
  Submodule.span ℂ (Set.range (normalOfLinear L t))

/-- **`dφ_L` with values in `Pic(X[ε])`**: `ξ ↦ [shear_ξ^* p^* L] − [p^* L]`, the class of the
first-order deformation `shear_ξ^* p^* L ⊗ p^* L^∨` of `𝒪_X` (`KL.phi` over `ℂ[ε]`). -/
noncomputable def dPhiPic [Stacks.Ample.IsInvertibleModule X.left L] (ξ : TangentVector X) :=
  Stacks.SheafOfModules.pullbackPicardClass (ξ.translate ≫ pullback.fst X.hom dualStructure) L
      (KL.hInv X L) -
    Stacks.SheafOfModules.pullbackPicardClass (pullback.fst X.hom dualStructure) L (KL.hInv X L)

/-- **Named (narrow): `T₀K(L) = 0`.** A tangent vector `ξ` at the origin with
`shear_ξ^* p^* L ≅ p^* L` on `X[ε]` (a `ℂ[ε]`-point of `K(L) = ker φ_L` over the origin) is `0`.
True: `K(L)` is finite for `L` ample and reduced in characteristic `0` (Cartier), so its tangent
space at `0` vanishes. -/
def TangentKernelZeroPic [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ ξ : TangentVector X, dPhiPic L ξ = 0 → ξ = 0

/-- **Named: `ξ ↦ [nTrans ξ]` is `ℂ`-linear modulo the restrictions.** -/
def NTransLinearModW : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)],
    ∃ N : TangentVector X →ₗ[ℂ] (H0N L t ⧸ restrSpan L t),
      ∀ ξ, N ξ = (restrSpan L t).mkQ (nTrans L t ξ)

/-- **Named: a translation whose normal section is a restriction preserves `L`.** If
`nTrans ξ = s|_C`, the translate of `C` and `V(t + ε s)` are the same first-order deformation
of `C ⊂ X` (an embedded deformation is determined by its normal section), so
`shear_ξ^* p^* L ≅ 𝒪(V(shear_ξ^* t)) = 𝒪(V(t + ε s)) ≅ p^* L`. -/
def NormalRestrictionShear [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] (ξ : TangentVector X),
    nTrans L t ξ ∈ restrSpan L t → dPhiPic L ξ = 0

/-- **`∃ D, ConnectingNTrans L D ∧ TangentKernelZero D`** from linearity, the shear bridge and
`T₀K(L) = 0`. On each curve `ξ ↦ [nTrans ξ]` is an isomorphism `T₀X ≃ H⁰(N_C)/W`
(injective, and `dim H⁰(N_C)/W ≤ 2 = dim T₀X`); `D` is any injective `T₀X → H¹(𝒪_X)`
(`h¹(𝒪_X) ≥ 2`, `h1StructureTwo`) and `∂ = D ∘ [nTrans]⁻¹ ∘ mkQ`. -/
theorem exists_connectingNTrans [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hlin : NTransLinearModW L) (hbr : NormalRestrictionShear L) (hK : TangentKernelZeroPic L) :
    ∃ D : TangentVector X →ₗ[ℂ] H1O X, ConnectingNTrans L D ∧ TangentKernelZero D := by
  have hT := finrank_tangentVector X hdim
  have : FiniteDimensional ℂ (TangentVector X) :=
    Module.finite_of_finrank_pos (by rw [hT]; norm_num)
  have hH : 2 ≤ Module.finrank ℂ (H1O X) := h1StructureTwo X hdim L hamp
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := H1O X) hH
  let b := Module.finBasisOfFinrankEq ℂ (TangentVector X) hT
  let D : TangentVector X →ₗ[ℂ] H1O X :=
    (Fintype.linearCombination ℂ f) ∘ₗ b.equivFun.toLinearMap
  have hDinj : Function.Injective D :=
    hf.fintypeLinearCombination_injective.comp b.equivFun.injective
  refine ⟨D, fun t _ => ?_, LinearMap.ker_eq_bot.mpr hDinj⟩
  obtain ⟨N, hN⟩ := hlin t
  obtain ⟨hfin, hQ⟩ := restrictionCodim hdim L hamp t
  have hNinj : Function.Injective N := by
    refine (injective_iff_map_eq_zero N).2 fun ξ h => hK ξ (hbr t ξ ?_)
    rw [hN, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact h
  have hle := LinearMap.finrank_le_finrank_of_injective hNinj
  have hQ' : Module.finrank ℂ (H0N L t ⧸ restrSpan L t) ≤ 2 := hQ
  have heq : Module.finrank ℂ (TangentVector X) = Module.finrank ℂ (H0N L t ⧸ restrSpan L t) := by
    omega
  have hNsurj : Function.Surjective N :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hNinj
  let e := LinearEquiv.ofBijective N ⟨hNinj, hNsurj⟩
  let δ : H0N L t →ₗ[ℂ] H1O X := (D ∘ₗ e.symm.toLinearMap) ∘ₗ (restrSpan L t).mkQ
  refine ⟨δ, ?_, fun ξ => ?_⟩
  · have hk : LinearMap.ker (D ∘ₗ e.symm.toLinearMap) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (hDinj.comp e.symm.injective)
    rw [LinearMap.ker_comp_of_ker_eq_bot _ hk, Submodule.ker_mkQ]
  · have h1 : (restrSpan L t).mkQ (nTrans L t ξ) = e ξ := (hN ξ).symm
    change D (e.symm ((restrSpan L t).mkQ (nTrans L t ξ))) = D ξ
    rw [h1, e.symm_apply_apply]

/-- **`TranslationsIndependentConcrete` from the narrow statements.** -/
theorem translationsIndependentConcrete_of_kernel [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hlin : NTransLinearModW L) (hbr : NormalRestrictionShear L) (hK : TangentKernelZeroPic L) :
    TranslationsIndependentConcrete X L := by
  obtain ⟨D, hD, hDK⟩ := exists_connectingNTrans L hdim hamp hlin hbr hK
  exact translationsIndependentConcrete_of L hdim hamp D hD hDK

end KernelReduction


/-! ### the three inputs split into geometric statements -/

section GeometricInputs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom] (L : X.left.Modules)

/-! #### Linearity -/

/-- **Named: `nTrans` is additive** (`(ξ + η)` translates by the sum in the group law at first
order; `T₀X` addition is the pushout `Spec κ[ε₁, ε₂]`, Stacks 0B2B). -/
def NTransAdd : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] (ξ ζ : TangentVector X),
    nTrans L t (ξ + ζ) = nTrans L t ξ + nTrans L t ζ

/-- **Named: `nTrans` is `ℂ`-homogeneous** (`c • ξ` is `ξ` precomposed with `ε ↦ c ε`). -/
def NTransSMul : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] (c : ℂ) (ξ : TangentVector X),
    nTrans L t (c • ξ) = c • nTrans L t ξ

theorem nTransLinearModW_of (ha : NTransAdd L) (hs : NTransSMul L) : NTransLinearModW L := by
  intro t _
  refine ⟨{ toFun := fun ξ => (restrSpan L t).mkQ (nTrans L t ξ),
            map_add' := fun ξ ζ => by rw [ha t ξ ζ, map_add],
            map_smul' := fun c ξ => by rw [hs t c ξ, map_smul]; rfl }, fun _ => rfl⟩

/-! #### The shear bridge -/

/-- `shear_ξ^* p^* L` on `X[ε]`. -/
noncomputable abbrev shearBundle (ξ : TangentVector X) : (pullback X.hom dualStructure).Modules :=
  (Scheme.Modules.pullback (ξ.translate ≫ pullback.fst X.hom dualStructure)).obj L

/-- `V(shear_ξ^* t) ⊂ X[ε]`: the translate of `C` by `εξ`. -/
noncomputable abbrev shearZero (t : Γ(L, ⊤)) (ξ : TangentVector X) :
    (pullback X.hom dualStructure).IdealSheafData :=
  Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure) (shearBundle L ξ)
    (Sard.pullbackGlobal (ξ.translate ≫ pullback.fst X.hom dualStructure) L t)

/-- `V(t + ε s) ⊂ X[ε]`. -/
noncomputable abbrev linZero (t s : Γ(L, ⊤)) : (pullback X.hom dualStructure).IdealSheafData :=
  Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure) (Sard.epsBundle X L)
    (Sard.pullbackGlobal (pullback.fst X.hom dualStructure) L t +
      Sard.epsFn X • Sard.pullbackGlobal (pullback.fst X.hom dualStructure) L s)

/-- **Named: an embedded first-order deformation is determined by its normal section.** If
`nTrans ξ` is (in the span of) the restrictions, the translate `V(shear_ξ^* t)` is some
`V(t + ε s)`: both are flat over `ℂ[ε]` with closed fibre `C`, and their normal sections agree
(`H⁰(N_C)` = embedded deformations of `C ⊂ X`; normal section of `V(t + ε s)` is `±s|_C`). -/
def EmbeddedNormalUnique : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] (ξ : TangentVector X),
    nTrans L t ξ ∈ restrSpan L t → ∃ s : Γ(L, ⊤), shearZero L t ξ = linZero L t s

/-- **Named: a Cartier divisor determines its line bundle.** If `V(shear_ξ^* t) = V(t + ε s)`
(both regular sections, `t ≠ 0` on the curve, `X[ε]` flat over `ℂ[ε]`), then
`shear_ξ^* p^* L ≅ 𝒪(Z) ≅ p^* L`, i.e. `dφ_L(ξ) = 0`. -/
def ZeroSchemeBundleShear [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] (ξ : TangentVector X) (s : Γ(L, ⊤)),
    shearZero L t ξ = linZero L t s → dPhiPic L ξ = 0

omit [LocallyOfFiniteType X.hom] in
theorem normalRestrictionShear_of [Stacks.Ample.IsInvertibleModule X.left L]
    (hu : EmbeddedNormalUnique L) (hb : ZeroSchemeBundleShear L) : NormalRestrictionShear L := by
  intro t _ ξ hξ
  obtain ⟨s, hs⟩ := hu t ξ hξ
  exact hb t ξ s hs

/-! #### `T₀K(L) = 0` from the length of `R²pr₁_* M` at the origin -/

/-- `R² pr₁_* M` (`M` the Mumford bundle); canseq's `R2`. -/
noncomputable abbrev R2M : X.left.Modules :=
  KL.RPush (CartesianMonoidalCategory.fst X X).left 2 (KL.mumfordBundle X L)

/-- `ℂ` acting on a stalk through `Γ(X, 𝒪_X)`; canseq's `stalkC`. -/
noncomputable abbrev stalkCM (F : X.left.Modules) (x : X.left) :
    Module ℂ ((Scheme.Modules.presheaf F).stalk x) :=
  Module.compHom _ (((X.left.presheaf.Γgerm x).hom : Γ(X.left, ⊤) →+* _).comp
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ ⊤ (by simp)).hom)

/-- **Named (the Cartier input, canseq's `MumfordRTwoStalkLength` at the origin):** the stalk of
`R² pr₁_* M` at `0` has length `≤ 1`. -/
def StalkLengthOrigin : Prop :=
  letI := stalkCM (R2M L) (originPt X).1
  Module.length ℂ ((Scheme.Modules.presheaf (R2M L)).stalk (originPt X).1) ≤ 1

/-- **Named: a first-order point of `K(L)` lengthens the stalk at `0`.** For `ξ ≠ 0` with
`dφ_L(ξ) = 0`, `M` restricted to `Spec ℂ[ε] × X` along `ξ` is `p^* (t_ξ^* L ⊗ L^∨)`, trivial, so by
top-degree base change `R² pr₁_* M ⊗ 𝒪/𝔪_ξ ≅ H²(X[ε], 𝒪) ≅ ℂ[ε]` has length `2`. -/
def TangentStalkLength [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ ξ : TangentVector X, ξ ≠ 0 → dPhiPic L ξ = 0 →
    letI := stalkCM (R2M L) (originPt X).1
    2 ≤ Module.length ℂ ((Scheme.Modules.presheaf (R2M L)).stalk (originPt X).1)

theorem tangentKernelZeroPic_of [Stacks.Ample.IsInvertibleModule X.left L]
    (hl : StalkLengthOrigin L) (ht : TangentStalkLength L) : TangentKernelZeroPic L := by
  intro ξ hξ
  by_contra hne
  have h2 := ht ξ hne hξ
  have h1 : _ ≤ (1 : ℕ∞) := hl
  have := h2.trans h1
  norm_num at this

/-- **`TranslationsIndependentConcrete` from the five geometric statements.** -/
theorem translationsIndependentConcrete_of_geometric [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L)
    (ha : NTransAdd L) (hs : NTransSMul L) (hu : EmbeddedNormalUnique L)
    (hb : ZeroSchemeBundleShear L) (hl : StalkLengthOrigin L) (ht : TangentStalkLength L) :
    TranslationsIndependentConcrete X L :=
  translationsIndependentConcrete_of_kernel L hdim hamp (nTransLinearModW_of L ha hs)
    (normalRestrictionShear_of L hu hb) (tangentKernelZeroPic_of L hl ht)

end GeometricInputs


/-! ### `c • ξ` is `ξ` precomposed with `ε ↦ c ε` -/

section Scale

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom]

/-- `Spec ℂ[ε] → Spec ℂ[ε]`, `ε ↦ c ε`. -/
noncomputable abbrev scaleC (c : ℂ) : Spec (.of (DualNumber ℂ)) ⟶ Spec (.of (DualNumber ℂ)) :=
  scaleDualNumberMap ℂ c

theorem scaleC_dualStructure (c : ℂ) : scaleC c ≫ dualStructure = dualStructure := by
  rw [scaleC, scaleDualNumberMap, dualStructure, ← Spec.map_comp]
  congr 1
  ext1
  exact (scaleDualNumber ℂ c).comp_algebraMap

theorem dualClosedPoint_scaleC (c : ℂ) : dualClosedPoint ≫ scaleC c = dualClosedPoint := by
  rw [scaleC, scaleDualNumberMap, dualClosedPoint, ← Spec.map_comp]
  congr 1
  ext1
  refine RingHom.ext fun x => ?_
  simp [scaleDualNumber, TrivSqZeroExt.fst_map]

theorem scale_conj (c : ℂ) :
    specDualToK X ≫ scaleDualNumberMap _ ((rIso X).inv.hom c) ≫ specDualToC X = scaleC c := by
  have hi : ∀ y : ℂ, (rIso X).hom.hom ((rIso X).inv.hom y) = y := fun y => by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  rw [scaleC, scaleDualNumberMap, scaleDualNumberMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  refine RingHom.ext fun x => ?_
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [scaleDualNumber, TrivSqZeroExt.fst_map, hi]
  · simp [scaleDualNumber, TrivSqZeroExt.snd_map, hi, smul_eq_mul, map_mul]

theorem smul_ξ (c : ℂ) (ξ : TangentVector X) : (c • ξ).ξ = scaleC c ≫ ξ.ξ := by
  have h := (dottedStr X).smul_apply ((rIso X).inv.hom c) (tangentEquiv X ξ)
  change specDualToK X ≫ (((rIso X).inv.hom c) • tangentEquiv X ξ).1 = _
  erw [h]
  change specDualToK X ≫ scaleDualNumberMap _ _ ≫ specDualToC X ≫ ξ.ξ = _
  rw [← Category.assoc, ← Category.assoc, Category.assoc (specDualToK X), scale_conj]


/-- `X[ε] → X[ε]`, `(x, ε) ↦ (x, c ε)`. -/
noncomputable abbrev scaleX (c : ℂ) : pullback X.hom dualStructure ⟶ pullback X.hom dualStructure :=
  pullback.map X.hom dualStructure X.hom dualStructure (𝟙 _) (scaleC c) (𝟙 _) (by simp)
    (by rw [Category.comp_id, scaleC_dualStructure])

/-- `scaleX` over `ℂ`. -/
noncomputable abbrev scaleXO (c : ℂ) : XeO X ⟶ XeO X :=
  Over.homMk (scaleX c) (by simp [XeO])

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem scaleXO_prO (c : ℂ) : scaleXO c ≫ prO X = prO X := by
  ext1
  simp [prO]

theorem scaleXO_v (c : ℂ) (ξ : TangentVector X) : scaleXO c ≫ ξ.v = (c • ξ).v := by
  ext1
  simp [TangentVector.v, smul_ξ]

theorem scaleX_translate (c : ℂ) (ξ : TangentVector X) :
    scaleX c ≫ ξ.translate ≫ pullback.fst X.hom dualStructure =
      (c • ξ).translate ≫ pullback.fst X.hom dualStructure := by
  have h : scaleXO c ≫ (prO X * ξ.v) = prO X * (c • ξ).v := by
    rw [MonObj.comp_mul, scaleXO_prO, scaleXO_v]
  have h' := congrArg CommaMorphism.left h
  simp only [Over.comp_left] at h'
  rw [TangentVector.translate, TangentVector.translate, shear_fst, shear_fst]
  exact h'

variable (L : X.left.Modules) (t : Γ(L, ⊤))

/-- `C[ε] → C[ε]`, `(x, ε) ↦ (x, c ε)`. -/
noncomputable abbrev scaleCurve (c : ℂ) :
    pullback (curveOf X L t) dualStructure ⟶ pullback (curveOf X L t) dualStructure :=
  pullback.map (curveOf X L t) dualStructure (curveOf X L t) dualStructure (𝟙 _) (scaleC c) (𝟙 _)
    (by simp) (by rw [Category.comp_id, scaleC_dualStructure])

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem scaleCurve_curveEps (c : ℂ) :
    scaleCurve L t c ≫ curveEps L t = curveEps L t ≫ scaleX c := by
  apply pullback.hom_ext <;> simp [curveEps]

/-- **`g_{cξ} = σ_c ≫ g_ξ`.** -/
theorem transMap_smul (c : ℂ) (ξ : TangentVector X) :
    transMap L t (c • ξ) = scaleCurve L t c ≫ transMap L t ξ := by
  rw [transMap, transMap, reassoc_of% scaleCurve_curveEps, scaleX_translate]

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem closedC_scaleCurve (c : ℂ) : closedC L t ≫ scaleCurve L t c = closedC L t := by
  apply pullback.hom_ext
  · simp [closedC]
  · simp only [closedC, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [dualClosedPoint_scaleC]

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem scaleCurve_eps (c : ℂ) :
    (scaleCurve L t c).appTop (epsY L t) =
      (pullback.snd (curveOf X L t) dualStructure).appTop.hom
        ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom (c • DualNumber.eps)) := by
  have h1 : scaleCurve L t c ≫ pullback.snd (curveOf X L t) dualStructure =
      pullback.snd (curveOf X L t) dualStructure ≫ scaleC c := pullback.lift_snd _ _ _
  have h2 : (scaleC c).appTop ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom DualNumber.eps) =
      (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom (c • DualNumber.eps) := by
    have := congrArg (fun φ => φ.hom DualNumber.eps)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (scaleDualNumber ℂ c).toRingHom))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    erw [← this]
    congr 1
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [scaleDualNumber]
  change ((pullback.snd (curveOf X L t) dualStructure).appTop ≫ (scaleCurve L t c).appTop).hom
    Sard.epsT = _
  rw [← Scheme.Hom.comp_appTop, h1, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
      RingHom.comp_apply,
    Sard.epsT, h2]

end Scale

/-! ### `NTransSMul` from the naturality lemma -/

section NTransScale

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom] (L : X.left.Modules)
  (t : Γ(L, ⊤))

/-- `c` as a function on `C[ε]`. -/
noncomputable abbrev cY (c : ℂ) : Γ(pullback (curveOf X L t) dualStructure, ⊤) :=
  (pullback.snd (curveOf X L t) dualStructure).appTop.hom
    ((Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom (algebraMap ℂ (DualNumber ℂ) c))

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem scaleCurve_eps' (c : ℂ) :
    (scaleCurve L t c).appTop (epsY L t) = cY L t c * epsY L t := by
  have hce : (c • DualNumber.eps : DualNumber ℂ) =
      algebraMap ℂ (DualNumber ℂ) c * DualNumber.eps := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  rw [scaleCurve_eps, hce, map_mul, map_mul]

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem closedC_cY (c : ℂ) :
    (closedC L t).appTop (cY L t c) =
      (curveOf X L t).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c) := by
  have h1 : (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom (algebraMap ℂ (DualNumber ℂ) c) =
      dualStructure.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c) := by
    have := congrArg (fun φ => φ.hom c)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    exact this
  have h2 : closedC L t ≫ pullback.snd (curveOf X L t) dualStructure ≫ dualStructure =
      curveOf X L t := by
    rw [← pullback.condition, closedC, pullback.lift_fst_assoc, Category.id_comp]
  rw [cY, h1]
  change ((dualStructure.appTop ≫ (pullback.snd (curveOf X L t) dualStructure).appTop) ≫
    (closedC L t).appTop).hom _ = _
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h2]

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem cohIso_inv_smul (c : ℂ) (w : Γ(normalBundle L t, ⊤)) :
    c • (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom w =
      (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom
        ((curveOf X L t).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c) • w) := by
  have key : ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (curveOf X L t).appLE ⊤ ⊤ (by simp)).hom c =
      (curveOf X L t).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c) := by
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
    have h := Scheme.Hom.appLE_eq_app (curveOf X L t) (U := ⊤)
    exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c)) h
  refine (LinearMap.map_smul
    (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom c
        w).symm.trans ?_
  congr 1
  exact congrArg (fun r => r • w) key

/-- **`NTransSMul`, proved**: `nTrans (c • ξ) = c • nTrans ξ`. `g_{cξ} = σ_c ≫ g_ξ` with
`σ_c : ε ↦ c ε` fixing `C` and `σ_c^♯ ε = c ε`, so the naturality lemma (`Nat.iNormal_scale`)
multiplies the normal section by `c|_C`. -/
theorem nTransSMul [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] :
    NTransSMul L := by
  intro t _ c ξ
  have E := epsExact L t
  obtain ⟨⟨hz1, h1⟩, hepi, ⟨hz2, h2⟩⟩ := E ξ
  obtain ⟨iota, hι, -, -⟩ := exists_eps_factor _ _ hz1 h1 hz2 h2
  obtain ⟨v, hu, hv⟩ := nTrans_spec L t E ξ
  have hw : Nat.INormal (closedC L t) (transMap L t ξ) (curveι L t) (closedC_transMap L t ξ) L
      (epsY L t) t (transN L t ξ v) := ⟨v, rfl, hv⟩
  have hg' : closedC L t ≫ scaleCurve L t c ≫ transMap L t ξ = curveι L t := by
    rw [← Category.assoc, closedC_scaleCurve, closedC_transMap]
  have H := Nat.iNormal_scale (closedC L t) (scaleCurve L t c) (transMap L t ξ) (curveι L t)
    (closedC_scaleCurve L t c) (closedC_transMap L t ξ) hg' L (epsY L t) (cY L t c)
    (scaleCurve_eps' L t c) t iota hι _ hw
  obtain ⟨v', hv'w, hv'⟩ := Nat.iNormal_congr (closedC L t) (transMap_smul L t c ξ).symm
    (curveι L t) hg' (closedC_transMap L t (c • ξ)) L (epsY L t) t _ H
  refine nTrans_eq L t E (c • ξ) _ ⟨v', ?_, hv'⟩
  rw [hu, cohIso_inv_smul]
  congr 1
  change _ = ((Scheme.Modules.pullbackComp (closedC L t) (transMap L t (c • ξ))).hom.app L ≫
    (Scheme.Modules.pullbackCongr (closedC_transMap L t (c • ξ))).hom.app L).app ⊤ v'
  rw [hv'w, closedC_cY]

end NTransScale

/-! ### `NTransAdd` through `ℂ[ε₁, ε₂]` and the two-parameter naturality lemma -/

section NTransAddSec

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom] (L : X.left.Modules)
  (t : Γ(L, ⊤))

/-- `Spec ℂ[ε₁, ε₂] → Spec ℂ`. -/
noncomputable abbrev ddStructure : Spec (.of (DoubleDualNumber ℂ)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (DoubleDualNumber ℂ)))

/-- `Spec ℂ[ε] → Spec ℂ[ε₁, ε₂]`, `εᵢ ↦ f(eᵢ) ε` (Stacks' first / second / sum maps are
`f = fst, snd, fst + snd`). -/
noncomputable abbrev ddMap (f : ℂ × ℂ →ₗ[ℂ] ℂ) :
    Spec (.of (DualNumber ℂ)) ⟶ Spec (.of (DoubleDualNumber ℂ)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f : DoubleDualNumber ℂ →ₐ[ℂ] DualNumber ℂ))

theorem ddMap_first : ddMap (LinearMap.fst ℂ ℂ ℂ) = firstDualNumberInclusion ℂ := rfl
theorem ddMap_second : ddMap (LinearMap.snd ℂ ℂ ℂ) = secondDualNumberInclusion ℂ := rfl
theorem ddMap_sum :
    ddMap (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) = sumDualNumberMap ℂ := rfl

theorem ddMap_structure (f : ℂ × ℂ →ₗ[ℂ] ℂ) : ddMap f ≫ ddStructure = dualStructure := by
  rw [ddMap, ddStructure, dualStructure, ← Spec.map_comp]
  congr 1
  ext1
  exact (TrivSqZeroExt.map f : DoubleDualNumber ℂ →ₐ[ℂ] DualNumber ℂ).comp_algebraMap

theorem dualClosedPoint_ddMap (f g : ℂ × ℂ →ₗ[ℂ] ℂ) :
    dualClosedPoint ≫ ddMap f = dualClosedPoint ≫ ddMap g := by
  rw [ddMap, ddMap, dualClosedPoint, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- `C[ε] → C[ε₁, ε₂]` over `ddMap f`. -/
noncomputable abbrev inclY (f : ℂ × ℂ →ₗ[ℂ] ℂ) :
    pullback (curveOf X L t) dualStructure ⟶ pullback (curveOf X L t) ddStructure :=
  pullback.map (curveOf X L t) dualStructure (curveOf X L t) ddStructure (𝟙 _) (ddMap f) (𝟙 _)
    (by simp) (by rw [Category.comp_id, ddMap_structure])

/-- The closed fibre `C → C[ε₁, ε₂]`. -/
noncomputable abbrev closedC2 :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme ⟶
      pullback (curveOf X L t) ddStructure :=
  closedC L t ≫ inclY L t (LinearMap.fst ℂ ℂ ℂ)

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem closedC_inclY (f : ℂ × ℂ →ₗ[ℂ] ℂ) : closedC L t ≫ inclY L t f = closedC2 L t := by
  apply pullback.hom_ext
  · simp [closedC2]
  · simp only [closedC2, closedC, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [dualClosedPoint_ddMap f (LinearMap.fst ℂ ℂ ℂ)]

/-- `v₁ ε₁ + v₂ ε₂` as a function on `C[ε₁, ε₂]`. -/
noncomputable abbrev eps2 (v : ℂ × ℂ) : Γ(pullback (curveOf X L t) ddStructure, ⊤) :=
  (pullback.snd (curveOf X L t) ddStructure).appTop.hom
    ((Scheme.ΓSpecIso (.of (DoubleDualNumber ℂ))).inv.hom (TrivSqZeroExt.inr v))

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem inclY_eps (f : ℂ × ℂ →ₗ[ℂ] ℂ) (v : ℂ × ℂ) :
    (inclY L t f).appTop (eps2 L t v) = cY L t (f v) * epsY L t := by
  have h1 : inclY L t f ≫ pullback.snd (curveOf X L t) ddStructure =
      pullback.snd (curveOf X L t) dualStructure ≫ ddMap f := pullback.lift_snd _ _ _
  have h2 : (ddMap f).appTop
      ((Scheme.ΓSpecIso (.of (DoubleDualNumber ℂ))).inv.hom (TrivSqZeroExt.inr v)) =
      (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv.hom (TrivSqZeroExt.inr (f v)) := by
    have := congrArg (fun φ => φ.hom (TrivSqZeroExt.inr v : DoubleDualNumber ℂ))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (TrivSqZeroExt.map f : DoubleDualNumber ℂ →ₐ[ℂ] DualNumber ℂ).toRingHom))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    erw [← this]
    congr 1
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  have hce : (TrivSqZeroExt.inr (f v) : DualNumber ℂ) =
      algebraMap ℂ (DualNumber ℂ) (f v) * DualNumber.eps := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  change ((pullback.snd (curveOf X L t) ddStructure).appTop ≫ (inclY L t f).appTop).hom
    ((Scheme.ΓSpecIso (.of (DoubleDualNumber ℂ))).inv.hom (TrivSqZeroExt.inr v)) = _
  rw [← Scheme.Hom.comp_appTop, h1, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply, h2, hce, map_mul, map_mul]

/-- **Named (true, flatness over `ℂ[ε₁, ε₂]`): the two-parameter normal decomposition.** For
`G : C[ε₁, ε₂] → X` restricting to `C ⊂ X`, restriction `G^* L → j_* j^* G^* L` is onto with kernel
`ε₁ G^* L + ε₂ G^* L ≅ j_* N ⊕ j_* N` (`iotaₖ` with `restriction ≫ iotaₖ = εₖ`), and `G^* t`, which
vanishes on `C`, is `iota₁ w₁ + iota₂ w₂`. The two-variable `EpsExact`. -/
def TwoParamDecomp : Prop :=
  ∀ (t : Γ(L, ⊤)) (G : pullback (curveOf X L t) ddStructure ⟶ X.left)
    (hG : closedC2 L t ≫ G = curveι L t),
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app
      ((Scheme.Modules.pullback G).obj L)) ∧
    ∃ iota₁ iota₂ : (Scheme.Modules.pushforward (closedC2 L t)).obj
        ((Scheme.Modules.pullback (closedC2 L t)).obj ((Scheme.Modules.pullback G).obj L)) ⟶
          (Scheme.Modules.pullback G).obj L,
      (Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app _ ≫ iota₁ =
        (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t (1, 0))).app _ ∧
      (Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app _ ≫ iota₂ =
        (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t (0, 1))).app _ ∧
      ∃ w₁ w₂ : Γ(normalBundle L t, ⊤),
        iota₁.app ⊤ ((Nat.phiIso (closedC2 L t) G (curveι L t) hG L).inv.app ⊤ w₁) +
          iota₂.app ⊤ ((Nat.phiIso (closedC2 L t) G (curveι L t) hG L).inv.app ⊤ w₂) =
            pullbackGlobalSections G L t

/-- **Named (true, Stacks 0B2B + the group law): the two-parameter translation.** For tangent
vectors `ξ, ζ` there is `G : C[ε₁, ε₂] → X`, `(c, ε₁, ε₂) ↦ c + μ(ε₁, ε₂)` with `μ` the arrow of
Stacks' `add_apply`, restricting to `g_ξ`, `g_ζ`, `g_{ξ+ζ}` along the first, second and sum maps. -/
def TwoParamTrans : Prop :=
  ∀ (t : Γ(L, ⊤)) (ξ ζ : TangentVector X),
    ∃ G : pullback (curveOf X L t) ddStructure ⟶ X.left,
      inclY L t (LinearMap.fst ℂ ℂ ℂ) ≫ G = transMap L t ξ ∧
      inclY L t (LinearMap.snd ℂ ℂ ℂ) ≫ G = transMap L t ζ ∧
      inclY L t (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) ≫ G = transMap L t (ξ + ζ)

omit [LocallyOfFiniteType X.hom] in
theorem nTrans_of_iNormal
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (ξ : TangentVector X) (w : Γ(normalBundle L t, ⊤))
    (H : Nat.INormal (closedC L t) (transMap L t ξ) (curveι L t) (closedC_transMap L t ξ) L
      (epsY L t) t w) :
    nTrans L t ξ =
      (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom w := by
  obtain ⟨v, hvw, hv⟩ := H
  exact nTrans_eq L t (epsExact L t) ξ _ ⟨v, by rw [← hvw]; rfl, hv⟩

omit [LocallyOfFiniteType X.hom] in
theorem nTrans_inclY [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (G : pullback (curveOf X L t) ddStructure ⟶ X.left) (hG : closedC2 L t ≫ G = curveι L t)
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app
      ((Scheme.Modules.pullback G).obj L))]
    (iota₁ iota₂ : (Scheme.Modules.pushforward (closedC2 L t)).obj
        ((Scheme.Modules.pullback (closedC2 L t)).obj ((Scheme.Modules.pullback G).obj L)) ⟶
          (Scheme.Modules.pullback G).obj L)
    (hι₁ : (Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app _ ≫ iota₁ =
        (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t (1, 0))).app _)
    (hι₂ : (Scheme.Modules.pullbackPushforwardAdjunction (closedC2 L t)).unit.app _ ≫ iota₂ =
        (Stacks.RegularSequence.globalSmulCenter _ (eps2 L t (0, 1))).app _)
    (w₁ w₂ : Γ(normalBundle L t, ⊤))
    (ht : iota₁.app ⊤ ((Nat.phiIso (closedC2 L t) G (curveι L t) hG L).inv.app ⊤ w₁) +
          iota₂.app ⊤ ((Nat.phiIso (closedC2 L t) G (curveι L t) hG L).inv.app ⊤ w₂) =
            pullbackGlobalSections G L t)
    (f : ℂ × ℂ →ₗ[ℂ] ℂ) (ξ : TangentVector X) (hξ : inclY L t f ≫ G = transMap L t ξ) :
    nTrans L t ξ =
      (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom
        ((curveOf X L t).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv.hom (f (1, 0))) • w₁ +
          (curveOf X L t).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv.hom (f (0, 1))) • w₂) := by
  have hg' : closedC L t ≫ inclY L t f ≫ G = curveι L t := by
    rw [← Category.assoc, closedC_inclY, hG]
  have H := Nat.iNormal_transfer₂ (closedC L t) (closedC2 L t) (inclY L t f) G (curveι L t)
    (closedC_inclY L t f) hG hg' L (eps2 L t (1, 0)) (eps2 L t (0, 1)) (epsY L t)
    (cY L t (f (1, 0))) (cY L t (f (0, 1))) (inclY_eps L t f (1, 0)) (inclY_eps L t f (0, 1)) t
    iota₁ iota₂ hι₁ hι₂ w₁ w₂ ht
  have H' := Nat.iNormal_congr (closedC L t) hξ (curveι L t) hg' (closedC_transMap L t ξ) L
    (epsY L t) t _ H
  rw [nTrans_of_iNormal L t ξ _ H', closedC_cY, closedC_cY]

set_option maxHeartbeats 1000000 in
-- the elaboration of this proof is long
/-- **`NTransAdd` from the two-parameter translation and decomposition.** Restricting the
two-parameter normal section `(w₁, w₂)` of `G` along `ε₁ ↦ ε, ε₂ ↦ 0`, `ε₁ ↦ 0, ε₂ ↦ ε` and
`ε₁, ε₂ ↦ ε` (`Nat.iNormal_transfer₂`) gives `nTrans ξ = w₁`, `nTrans ζ = w₂`,
`nTrans (ξ + ζ) = w₁ + w₂`. -/
theorem nTransAdd_of [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (h1 : TwoParamTrans L) (h2 : TwoParamDecomp L) : NTransAdd L := by
  intro t _ ξ ζ
  obtain ⟨G, hG1, hG2, hGs⟩ := h1 t ξ ζ
  have hG : closedC2 L t ≫ G = curveι L t := by
    rw [closedC2, Category.assoc, hG1, closedC_transMap]
  obtain ⟨hepi, iota₁, iota₂, hι₁, hι₂, w₁, w₂, ht⟩ := h2 t G hG
  have e1 := @nTrans_inclY _ _ L t _ G hG hepi iota₁ iota₂ hι₁ hι₂ w₁ w₂ ht
    (LinearMap.fst ℂ ℂ ℂ) ξ hG1
  have e2 := @nTrans_inclY _ _ L t _ G hG hepi iota₁ iota₂ hι₁ hι₂ w₁ w₂ ht
    (LinearMap.snd ℂ ℂ ℂ) ζ hG2
  have e3 := @nTrans_inclY _ _ L t _ G hG hepi iota₁ iota₂ hι₁ hι₂ w₁ w₂ ht
    (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) (ξ + ζ) hGs
  have v1 : (LinearMap.fst ℂ ℂ ℂ) ((1 : ℂ), (0 : ℂ)) = 1 := rfl
  have v2 : (LinearMap.fst ℂ ℂ ℂ) ((0 : ℂ), (1 : ℂ)) = 0 := rfl
  have v3 : (LinearMap.snd ℂ ℂ ℂ) ((1 : ℂ), (0 : ℂ)) = 0 := rfl
  have v4 : (LinearMap.snd ℂ ℂ ℂ) ((0 : ℂ), (1 : ℂ)) = 1 := rfl
  have v5 : (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) ((1 : ℂ), (0 : ℂ)) = 1 := by simp
  have v6 : (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) ((0 : ℂ), (1 : ℂ)) = 1 := by simp
  rw [v1, v2] at e1
  rw [v3, v4] at e2
  rw [v5, v6] at e3
  rw [e1, e2, e3]
  refine Eq.trans ?_ (LinearMap.map_add
    (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom _ _)
  congr 1
  simp only [map_one, map_zero, one_smul, zero_smul, add_zero, zero_add]
  rfl


/-! #### `TwoParamTrans`, from Stacks' `add_apply` and the group law -/

/-- `A[ε₁, ε₂] → B[ε₁, ε₂]` from `A → B`. -/
noncomputable def ddRingMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    DoubleDualNumber A →+* DoubleDualNumber B where
  toFun x := TrivSqZeroExt.inl (φ x.fst) + TrivSqZeroExt.inr (φ x.snd.1, φ x.snd.2)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, mul_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem ddRingMap_fst {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x) :
    (ddRingMap φ x).fst = φ x.fst := by simp [ddRingMap]
@[simp] theorem ddRingMap_snd {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x) :
    (ddRingMap φ x).snd = (φ x.snd.1, φ x.snd.2) := by simp [ddRingMap]

/-- `Spec ℂ[ε₁, ε₂] → Spec κ(x₀)[ε₁, ε₂]`. -/
noncomputable abbrev ddToK :
    Spec (.of (DoubleDualNumber ℂ)) ⟶
      Spec (.of (DoubleDualNumber (X.left.residueField (originPt X).1))) :=
  Spec.map (CommRingCat.ofHom (ddRingMap (rIso X).hom.hom))

theorem ddMap_first_conj :
    ddMap (LinearMap.fst ℂ ℂ ℂ) ≫ ddToK (X := X) =
      specDualToK X ≫ firstDualNumberInclusion _ := by
  rw [ddMap, firstDualNumberInclusion, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  refine RingHom.ext fun x => ?_
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [firstDualNumberProjection, TrivSqZeroExt.fst_map,
    TrivSqZeroExt.snd_map]

theorem ddMap_second_conj :
    ddMap (LinearMap.snd ℂ ℂ ℂ) ≫ ddToK (X := X) =
      specDualToK X ≫ secondDualNumberInclusion _ := by
  rw [ddMap, secondDualNumberInclusion, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  refine RingHom.ext fun x => ?_
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [secondDualNumberProjection, TrivSqZeroExt.fst_map,
    TrivSqZeroExt.snd_map]

theorem ddMap_sum_conj :
    ddMap (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) ≫ ddToK (X := X) =
      specDualToK X ≫ sumDualNumberMap _ := by
  rw [ddMap, sumDualNumberMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  refine RingHom.ext fun x => ?_
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [sumDualNumberProjection, TrivSqZeroExt.fst_map,
    TrivSqZeroExt.snd_map]

theorem add_ξ (ξ ζ : TangentVector X) :
    (ξ + ζ).ξ = specDualToK X ≫
      (letI := (dottedStr X).addCommGroup; tangentEquiv X ξ + tangentEquiv X ζ).1 := rfl

/-- **The arrow `μ' : Spec ℂ[ε₁, ε₂] → X` restricting to `ξ`, `ζ`, `ξ + ζ`** (Stacks' `add_apply`,
transported along `ℂ ≅ κ(x₀)`). -/
theorem exists_mu (ξ ζ : TangentVector X) :
    ∃ μ' : Spec (.of (DoubleDualNumber ℂ)) ⟶ X.left,
      ddMap (LinearMap.fst ℂ ℂ ℂ) ≫ μ' = ξ.ξ ∧ ddMap (LinearMap.snd ℂ ℂ ℂ) ≫ μ' = ζ.ξ ∧
        ddMap (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) ≫ μ' = (ξ + ζ).ξ := by
  let := (dottedStr X).addCommGroup
  obtain ⟨m0, h1, h2, h3⟩ := (dottedStr X).add_apply (tangentEquiv X ξ) (tangentEquiv X ζ)
  have back : ∀ θ : TangentVector X, specDualToK X ≫ (tangentEquiv X θ).1 = θ.ξ := fun θ => by
    change specDualToK X ≫ specDualToC X ≫ θ.ξ = θ.ξ
    rw [← Category.assoc, specDualToK_toC, Category.id_comp]
  refine ⟨ddToK (X := X) ≫ m0, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ddMap_first_conj, Category.assoc, h1, back]
  · rw [← Category.assoc, ddMap_second_conj, Category.assoc, h2, back]
  · rw [← Category.assoc, ddMap_sum_conj, Category.assoc, ← h3, add_ξ]

omit [LocallyOfFiniteType X.hom] in
/-- `μ'` lies over `ℂ`: a map `Spec ℂ[ε₁, ε₂] → Spec ℂ` is determined by its two restrictions. -/
theorem mu_over (μ' : Spec (.of (DoubleDualNumber ℂ)) ⟶ X.left) (ξ ζ : TangentVector X)
    (h1 : ddMap (LinearMap.fst ℂ ℂ ℂ) ≫ μ' = ξ.ξ) (h2 : ddMap (LinearMap.snd ℂ ℂ ℂ) ≫ μ' = ζ.ξ) :
    μ' ≫ X.hom = ddStructure := by
  have e1 : ddMap (LinearMap.fst ℂ ℂ ℂ) ≫ μ' ≫ X.hom = dualStructure := by
    rw [← Category.assoc, h1, ξ.overC]
  have e2 : ddMap (LinearMap.snd ℂ ℂ ℂ) ≫ μ' ≫ X.hom = dualStructure := by
    rw [← Category.assoc, h2, ζ.overC]
  rw [← Spec.map_preimage (μ' ≫ X.hom)] at e1 e2 ⊢
  rw [ddMap, dualStructure, ← Spec.map_comp] at e1 e2
  have f1 := Spec.map_injective e1
  have f2 := Spec.map_injective e2
  rw [ddStructure]
  congr 1
  ext1
  refine RingHom.ext fun x => ?_
  have g1 := congrArg (fun ψ => ψ.hom x) f1
  have g2 := congrArg (fun ψ => ψ.hom x) f2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at g1 g2
  simp only [CommRingCat.hom_ofHom]
  refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_)
  · have := congrArg TrivSqZeroExt.fst g1
    simpa [TrivSqZeroExt.fst_map, TrivSqZeroExt.algebraMap_eq_inl] using this
  · have := congrArg TrivSqZeroExt.snd g1
    simpa [TrivSqZeroExt.snd_map, TrivSqZeroExt.algebraMap_eq_inl] using this
  · have := congrArg TrivSqZeroExt.snd g2
    simpa [TrivSqZeroExt.snd_map, TrivSqZeroExt.algebraMap_eq_inl] using this

/-- `C[ε]` over `ℂ`. -/
noncomputable abbrev CeO : Over (Spec (.of ℂ)) :=
  Over.mk (pullback.fst (curveOf X L t) dualStructure ≫ curveOf X L t)

/-- `C[ε₁, ε₂]` over `ℂ`. -/
noncomputable abbrev Ce2O : Over (Spec (.of ℂ)) :=
  Over.mk (pullback.fst (curveOf X L t) ddStructure ≫ curveOf X L t)

/-- `(c, ε) ↦ c`, over `ℂ`. -/
noncomputable abbrev curvePt : CeO L t ⟶ X :=
  Over.homMk (pullback.fst (curveOf X L t) dualStructure ≫ curveι L t) (by
    simp [curveOf])

/-- `(c, ε) ↦ ξ(ε)`, over `ℂ`. -/
noncomputable abbrev epsPt (φ : Spec (.of (DualNumber ℂ)) ⟶ X.left)
    (hφ : φ ≫ X.hom = dualStructure) :
    CeO L t ⟶ X :=
  Over.homMk (pullback.snd (curveOf X L t) dualStructure ≫ φ) (by
    simp only [Over.mk_hom, Category.assoc, hφ]
    exact pullback.condition.symm)

/-- `C[ε] → X[ε]` over `ℂ`. -/
noncomputable abbrev curveEpsO : CeO L t ⟶ XeO X :=
  Over.homMk (curveEps L t) (by simp [curveEps, curveOf])

omit [LocallyOfFiniteType X.hom] in
/-- **`g_ξ` is the group-law product `c · ξ(ε)`.** -/
theorem transMap_eq_mul (ξ : TangentVector X) :
    transMap L t ξ = (curvePt L t * epsPt L t ξ.ξ ξ.overC).left := by
  have h1 : curveEpsO L t ≫ prO X = curvePt L t := by
    ext1
    change curveEps L t ≫ pullback.fst X.hom dualStructure = pullback.fst _ _ ≫ curveι L t
    exact pullback.lift_fst _ _ _
  have h2 : curveEpsO L t ≫ ξ.v = epsPt L t ξ.ξ ξ.overC := by
    ext1
    change curveEps L t ≫ pullback.snd X.hom dualStructure ≫ ξ.ξ = pullback.snd _ _ ≫ ξ.ξ
    rw [← Category.assoc, curveEps, pullback.lift_snd]
  rw [transMap, TangentVector.translate, shear_fst, ← h1, ← h2, ← MonObj.comp_mul]
  rfl

/-- `C[ε] → C[ε₁, ε₂]` over `ℂ`. -/
noncomputable abbrev inclO (f : ℂ × ℂ →ₗ[ℂ] ℂ) : CeO L t ⟶ Ce2O L t :=
  Over.homMk (inclY L t f) (by simp)

/-- **`TwoParamTrans`, proved**: `G = c · μ'(ε₁, ε₂)` with `μ'` from Stacks' `add_apply`. -/
theorem twoParamTrans : TwoParamTrans L := by
  intro t ξ ζ
  obtain ⟨μ', h1, h2, h3⟩ := exists_mu ξ ζ
  have hμ := mu_over μ' ξ ζ h1 h2
  let A2 : Ce2O L t ⟶ X :=
    Over.homMk (pullback.fst (curveOf X L t) ddStructure ≫ curveι L t) (by simp [curveOf])
  let B2 : Ce2O L t ⟶ X :=
    Over.homMk (pullback.snd (curveOf X L t) ddStructure ≫ μ') (by
      simp only [Over.mk_hom, Category.assoc, hμ]
      exact pullback.condition.symm)
  have key : ∀ (f : ℂ × ℂ →ₗ[ℂ] ℂ) (θ : TangentVector X), ddMap f ≫ μ' = θ.ξ →
      inclY L t f ≫ (A2 * B2).left = transMap L t θ := by
    intro f θ hθ
    have hA : inclO L t f ≫ A2 = curvePt L t := by
      ext1
      change inclY L t f ≫ pullback.fst _ ddStructure ≫ curveι L t =
        pullback.fst (curveOf X L t) dualStructure ≫ curveι L t
      rw [← Category.assoc, inclY, pullback.lift_fst, Category.comp_id]
    have hB : inclO L t f ≫ B2 = epsPt L t θ.ξ θ.overC := by
      ext1
      change inclY L t f ≫ pullback.snd _ ddStructure ≫ μ' =
        pullback.snd (curveOf X L t) dualStructure ≫ θ.ξ
      rw [← Category.assoc, inclY, pullback.lift_snd, Category.assoc, hθ]
    rw [transMap_eq_mul, ← hA, ← hB, ← MonObj.comp_mul]
    rfl
  exact ⟨(A2 * B2).left, key _ ξ h1, key _ ζ h2, key _ (ξ + ζ) h3⟩

/-- **`NTransAdd` from `TwoParamDecomp` alone.** -/
theorem nTransAdd_of_decomp
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (h2 : TwoParamDecomp L) : NTransAdd L :=
  nTransAdd_of L (twoParamTrans L) h2

end NTransAddSec


/-! ### a regular section's zero scheme determines the bundle -/

section BundleOfZero

/-- A global section `a` of `M` is regular (multiplication by it is injective on every open). -/
def SecRegular {Y : Scheme.{0}} (M : Y.Modules) (a : Γ(M, ⊤)) : Prop :=
  ∀ U : Y.Opens, Function.Injective fun r : Γ(Y, U) =>
    r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a

/-- **Two invertible modules with regular sections cutting the same zero scheme are isomorphic**:
both are `𝒪(Z)` (`invertibleSheafIsoZeroScheme`, `L ≅ L^∨∨ ≅ ℐ_Z^∨`, Stacks 01X0). -/
theorem nonempty_iso_of_zeroScheme_eq {Y : Scheme.{0}} (M M' : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M']
    (a : Γ(M, ⊤)) (a' : Γ(M', ⊤)) (ha : SecRegular M a) (ha' : SecRegular M' a')
    (h : Stacks.RegularSectionSequence.zeroScheme Y M a =
      Stacks.RegularSectionSequence.zeroScheme Y M' a') :
    Nonempty (M ≅ M') := by
  have h' : zeroScheme Y M a = zeroScheme Y M' a' := h
  exact ⟨invertibleSheafIsoZeroScheme M a ha ≪≫
    eqToIso (congrArg Stacks.Divisors.invertibleSheaf' h') ≪≫
    (invertibleSheafIsoZeroScheme M' a' ha').symm⟩

end BundleOfZero

section ShearBundle

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom] (L : X.left.Modules)

/-- **Named (standard): the two sections are regular.** `shear_ξ^* p^* t` (`shear_ξ` an
automorphism, `p` flat, `t ≠ 0` on the integral `X`) and `t + ε s` (`X[ε]` flat over `ℂ[ε]`, a
lift of the regular `t`). -/
def ShearSectionsRegular : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] (ξ : TangentVector X) (s : Γ(L, ⊤)),
    SecRegular (shearBundle L ξ)
        (Sard.pullbackGlobal (ξ.translate ≫ pullback.fst X.hom dualStructure) L t) ∧
      SecRegular (Sard.epsBundle X L)
        (Sard.pullbackGlobal (pullback.fst X.hom dualStructure) L t +
          Sard.epsFn X • Sard.pullbackGlobal (pullback.fst X.hom dualStructure) L s)

omit [LocallyOfFiniteType X.hom] in
/-- **`ZeroSchemeBundleShear` from regularity.** -/
theorem zeroSchemeBundleShear_of [Stacks.Ample.IsInvertibleModule X.left L]
    (hr : ShearSectionsRegular L) : ZeroSchemeBundleShear L := by
  intro t _ ξ s h
  obtain ⟨h1, h2⟩ := hr t ξ s
  have : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property (shearBundle L ξ) :=
    Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback
      (ξ.translate ≫ pullback.fst X.hom dualStructure).toLRSHom.toShHom L
  have : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property (Sard.epsBundle X L) :=
    Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback
      (pullback.fst X.hom dualStructure).toLRSHom.toShHom L
  obtain ⟨e⟩ := nonempty_iso_of_zeroScheme_eq _ _ _ _ h1 h2 h
  rw [dPhiPic, sub_eq_zero]
  refine (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨?_⟩
  exact ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app L).symm ≪≫ e ≪≫
    (Stacks.ProjectiveBundleQuotients.pullbackIso _).app L

end ShearBundle


/-! ### regularity from the closed fibre -/

section ClosedFibre

variable {Z : Scheme.{0}} (f : Z ⟶ Spec (.of ℂ))

/-- The closed fibre `Z → Z[ε]`. -/
noncomputable abbrev jF : Z ⟶ pullback f dualStructure :=
  pullback.lift (𝟙 Z) (f ≫ dualClosedPoint) (by
    rw [Category.id_comp, Category.assoc, dualClosedPoint_comp_dualStructure', Category.comp_id])

/-- `ε` on an open of `Z[ε]`. -/
noncomputable abbrev epsG (U : (pullback f dualStructure).Opens) : Γ(pullback f dualStructure, U) :=
  (pullback f dualStructure).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    ((pullback.snd f dualStructure).appTop.hom Sard.epsT)

instance jF_isClosedImmersion : IsClosedImmersion (jF f) := by
  have : IsClosedImmersion dualClosedPoint :=
    IsClosedImmersion.spec_of_surjective _ fun x => ⟨TrivSqZeroExt.inl x, by simp⟩
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_closedFibre f).flip
    inferInstance

theorem jF_appTop_eps : (jF f).appTop
    ((pullback.snd f dualStructure).appTop.hom Sard.epsT) = 0 := by
  have h1 : jF f ≫ pullback.snd f dualStructure = f ≫ dualClosedPoint := pullback.lift_snd _ _ _
  have h2 : dualClosedPoint.appTop Sard.epsT = 0 := by
    have := congrArg (fun φ => φ.hom DualNumber.eps)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    rw [Sard.epsT]
    erw [← this]
    simp
  change ((pullback.snd f dualStructure).appTop ≫ (jF f).appTop).hom Sard.epsT = 0
  rw [← Scheme.Hom.comp_appTop, h1, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
      RingHom.comp_apply,
    h2, map_zero]

theorem jF_app_eps (U : (pullback f dualStructure).Opens) : (jF f).app U (epsG f U) = 0 := by
  have h := congrArg (fun φ => φ.hom ((pullback.snd f dualStructure).appTop.hom Sard.epsT))
    ((jF f).toLRSHom.c.naturality (homOfLE (le_top : U ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  have h0 : ((jF f).toLRSHom.c.app (Opposite.op ⊤)).hom
      ((pullback.snd f dualStructure).appTop.hom Sard.epsT) = 0 := jF_appTop_eps f
  change ((jF f).toLRSHom.c.app (Opposite.op U)).hom _ = 0
  erw [h, h0, map_zero]

theorem epsG_mul_self (U : (pullback f dualStructure).Opens) : epsG f U * epsG f U = 0 := by
  have : (pullback.snd f dualStructure).appTop.hom Sard.epsT *
      (pullback.snd f dualStructure).appTop.hom Sard.epsT = 0 := by
    rw [← map_mul, Sard.epsT, ← map_mul, DualNumber.eps_mul_eps, map_zero, map_zero]
  rw [epsG, ← map_mul, this, map_zero]

theorem kerEps_gen (V : (pullback f dualStructure).affineOpens)
    (a : Γ(pullback f dualStructure, V.1))
    (ha : (jF f).app V.1 a = 0) : ∃ b, a = epsG f V.1 * b := by
  obtain ⟨-, hker⟩ := Sard.EpsSeq.ker_eq_baseIdealSheaf' (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
    (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩) (pullback.snd f dualStructure) (jF f) f
    (isPullback_closedFibre f)
  have h1 : (jF f).ker.ideal V = RingHom.ker ((jF f).app V.1).hom := Scheme.Hom.ker_apply _ V
  have h2 := congrArg (fun I => Scheme.IdealSheafData.ideal I V) hker
  simp only [pow_one] at h2
  rw [Stacks.Coherent.baseIdealSheaf_ideal_eq_map] at h2
  have hmem : a ∈ (jF f).ker.ideal V := by rw [h1]; exact ha
  rw [h2, show RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom = Sard.EpsSeq.epsIdeal from rfl,
    Sard.EpsSeq.epsIdeal_eq_span, Ideal.map_span, Set.image_singleton] at hmem
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨b, hb.symm.trans (mul_comm _ _)⟩

/-- **Regularity from the closed fibre**: on `Z[ε]` (flat over `ℂ[ε]`), a section of an invertible
module whose restriction to the closed fibre `Z` is regular is regular. -/
theorem secRegular_of_closedFibre (M : (pullback f dualStructure).Modules)
    [Stacks.SheafOfModules.IsInvertible (pullback f dualStructure).presheaf
      (pullback f dualStructure).ringCatSheaf.property M]
    (a : Γ(M, ⊤))
    (h : SecRegular ((Scheme.Modules.pullback (jF f)).obj M) (Sard.pullbackGlobal (jF f) M a)) :
    SecRegular M a := by
  let u := (Scheme.Modules.pullbackPushforwardAdjunction (jF f)).unit.app M
  let N := (Scheme.Modules.pullback (jF f)).obj M
  have hpg : ∀ W : (pullback f dualStructure).Opens,
      u.app W (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a) =
        N.presheaf.map (homOfLE (le_top : (jF f) ⁻¹ᵁ W ≤ ⊤)).op
            (Sard.pullbackGlobal (jF f) M a) := by
    intro W
    have := congrArg (fun φ => φ a) (u.mapPresheaf.naturality (homOfLE (le_top : W ≤ ⊤)).op)
    exact this
  have hj : ∀ (W : (pullback f dualStructure).Opens) (r : Γ(pullback f dualStructure, W)),
      u.app W (r • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a) = 0 → (jF f).app W r = 0 := by
    intro W r hr
    rw [Scheme.Modules.Hom.app_smul, hpg] at hr
    refine h ((jF f) ⁻¹ᵁ W) ?_
    change _ = (0 : Γ(Z, (jF f) ⁻¹ᵁ W)) • _
    rw [zero_smul]
    exact hr
  have haff : ∀ (W : (pullback f dualStructure).affineOpens) (r : Γ(pullback f dualStructure, W.1)),
      r • M.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op a = 0 → r = 0 := by
    intro W r hr
    obtain ⟨b, rfl⟩ := kerEps_gen f W r (hj W.1 r (by rw [hr, map_zero]))
    let φW := Stacks.Coherent.baseSectionHom (DualNumber ℂ) (pullback.snd f dualStructure) W.1
    let : Module (DualNumber ℂ) Γ(M, W.1) := Module.compHom Γ(M, W.1) φW
    let : Algebra (DualNumber ℂ) Γ(pullback f dualStructure, W.1) := φW.toAlgebra
    have : IsScalarTower (DualNumber ℂ) Γ(pullback f dualStructure, W.1) Γ(M, W.1) :=
      ⟨fun x y m => by
        change (φW x * y) • m = φW x • y • m
        rw [mul_smul]⟩
    have : Module.Flat (DualNumber ℂ) Γ(pullback f dualStructure, W.1) :=
      Sard.EpsSeq.flat_baseSectionHom' (pullback.snd f dualStructure) W
    have : Module.Flat Γ(pullback f dualStructure, W.1) Γ(M, W.1) :=
      Sard.EpsSeq.flat_sections_of_isInvertible' M W
    have : Module.Flat (DualNumber ℂ) Γ(M, W.1) :=
      Module.Flat.trans (DualNumber ℂ) Γ(pullback f dualStructure, W.1) Γ(M, W.1)
    have hφ : φW DualNumber.eps = epsG f W.1 := rfl
    have h0 : (DualNumber.eps : DualNumber ℂ) •
        (b • M.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op a) = 0 := by
      change φW DualNumber.eps • (b • M.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op a) = 0
      rw [hφ, smul_smul]
      exact hr
    obtain ⟨m, hm⟩ := Sard.EpsSeq.ker_eps_smul (M := Γ(M, W.1)) _ h0
    have hm' : b • M.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op a = epsG f W.1 • m := hm
    have hb : (jF f).app W.1 b = 0 := by
      refine hj W.1 b ?_
      rw [hm', Scheme.Modules.Hom.app_smul]
      have hz : ∀ x : Γ(N, (jF f) ⁻¹ᵁ W.1), (jF f).app W.1 (epsG f W.1) • x = 0 := fun x => by
        rw [jF_app_eps, zero_smul]
      exact hz _
    obtain ⟨c, rfl⟩ := kerEps_gen f W b hb
    rw [← mul_assoc, epsG_mul_self, zero_mul]
  intro U r r' hrr
  have hsub : (r - r') • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr hrr
  refine sub_eq_zero.mp ?_
  refine Scheme.Modules.eq_zero_of_locally_affine (SheafOfModules.unit _) (U := U) (r - r') ?_
  intro V hVU
  refine haff V _ ?_
  have := congrArg (M.presheaf.map (homOfLE hVU).op) hsub
  rw [Scheme.Modules.map_smul, map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at this
  exact this

end ClosedFibre

section ShearRegular

theorem secRegular_of_iso {Y : Scheme.{0}} {F G : Y.Modules} (e : F ≅ G) (a : Γ(F, ⊤))
    (h : SecRegular G (e.hom.app ⊤ a)) : SecRegular F a := by
  intro U r r' hrr
  have hn : G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.hom.app ⊤ a) =
      e.hom.app U (F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a) :=
    (congrArg (fun φ => φ a) (e.hom.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op)).symm
  apply h U
  change r • G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.hom.app ⊤ a) =
    r' • G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.hom.app ⊤ a)
  rw [hn, ← Scheme.Modules.Hom.app_smul, ← Scheme.Modules.Hom.app_smul]
  exact congrArg (e.hom.app U) hrr

theorem pgs_id {Y : Scheme.{0}} (F : Y.Modules) (s : Γ(F, ⊤)) :
    ((Scheme.Modules.pullbackId Y).hom.app F).app ⊤ (pullbackGlobalSections (𝟙 Y) F s) = s := by
  have h : ((Scheme.Modules.pullbackId Y).hom.app F).app (𝟙 Y ⁻¹ᵁ ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y)).unit.app F).app ⊤ s) = s :=
    congrArg (fun (t : F ⟶ (Scheme.Modules.pushforward (𝟙 Y)).obj F) => t.app ⊤ s)
      (pullbackId_unit F)
  exact (congrArg (fun z => ((Scheme.Modules.pullbackId Y).hom.app F).app ⊤ z)
      (SectionsEqualizer.pullbackGlobalSections_unit (𝟙 Y) F s)).trans
    ((SectionsEqualizer.moduleHom_app_preimage_top (𝟙 Y)
      ((Scheme.Modules.pullbackId Y).hom.app F) _).symm.trans h)

variable {Z : Scheme.{0}} (f : Z ⟶ Spec (.of ℂ)) (L : Z.Modules)
  [Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L]

/-- **A section of `g^* L` on `Z[ε]` whose closed-fibre restriction is that of `g^* t`, with
`j ≫ g = 𝟙` and `t` regular, is regular.** -/
theorem secRegular_of_closed_eq (g : pullback f dualStructure ⟶ Z) (hg : jF f ≫ g = 𝟙 Z)
    (t : Γ(L, ⊤)) (ht : SecRegular L t) (a : Γ((Scheme.Modules.pullback g).obj L, ⊤))
    (ha : Sard.pullbackGlobal (jF f) _ a = Sard.pullbackGlobal (jF f) _
        (Sard.pullbackGlobal g L t)) :
    SecRegular ((Scheme.Modules.pullback g).obj L) a := by
  have : Stacks.SheafOfModules.IsInvertible (pullback f dualStructure).presheaf
      (pullback f dualStructure).ringCatSheaf.property ((Scheme.Modules.pullback g).obj L) :=
    Stacks.RingedSpace.modulePullback_isInvertible g.toLRSHom.toShHom L
  refine secRegular_of_closedFibre f _ a ?_
  let e := (Scheme.Modules.pullbackComp (jF f) g).app L ≪≫
    (Scheme.Modules.pullbackCongr hg).app L ≪≫ (Scheme.Modules.pullbackId Z).app L
  refine secRegular_of_iso e _ ?_
  have he : e.hom.app ⊤ (Sard.pullbackGlobal (jF f) _ (Sard.pullbackGlobal g L t)) = t := by
    rw [Sard.pullbackGlobal_eq_pgs, Sard.pullbackGlobal_eq_pgs]
    change ((Scheme.Modules.pullbackId Z).hom.app L).app ⊤
      (((Scheme.Modules.pullbackCongr hg).hom.app L).app ⊤
        (((Scheme.Modules.pullbackComp (jF f) g).hom.app L).app ⊤
          (pullbackGlobalSections (jF f) _ (pullbackGlobalSections g L t)))) = t
    rw [SectionsEqualizer.pullbackGlobalSections_comp,
        SectionsEqualizer.pullbackGlobalSections_congr,
      pgs_id]
  rw [ha, he]
  exact ht

end ShearRegular

section ShearRegularX

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom] (L : X.left.Modules)

omit [LocallyOfFiniteType X.hom] in
theorem jF_translate_fst (ξ : TangentVector X) :
    jF X.hom ≫ ξ.translate ≫ pullback.fst X.hom dualStructure = 𝟙 X.left := by
  have h := sigma_translate ξ
  change (sigmaO X).left ≫ ξ.translate ≫ pullback.fst X.hom dualStructure = 𝟙 X.left
  rw [reassoc_of% h]
  simp [sigmaO]

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem jF_fst : jF X.hom ≫ pullback.fst X.hom dualStructure = 𝟙 X.left := pullback.lift_fst _ _ _

omit [LocallyOfFiniteType X.hom] in
/-- **`ShearSectionsRegular`**: both sections restrict on the closed fibre `X` to `t ≠ 0`, regular
on the integral `X`; regularity lifts to `X[ε]` (`secRegular_of_closedFibre`). -/
theorem shearSectionsRegular [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2)
    [Stacks.Ample.IsInvertibleModule X.left L] : ShearSectionsRegular L := by
  have : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.property L :=
    KL.hInv X L
  intro t _ ξ s
  have htreg : SecRegular L t := by
    have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L
      (Stacks.Divisors.sectionsOfTop L t)
      (by rw [Stacks.Divisors.sectionsOfTop_eval_top]; exact ne_zero_of_isCurve X L hdim t)
    intro U
    have := injective_smul_res_of_isRegularSection L _ hs U
    rwa [Stacks.Divisors.sectionsOfTop_eval_top] at this
  refine ⟨secRegular_of_closed_eq X.hom L _ (jF_translate_fst ξ) t htreg _ rfl,
    secRegular_of_closed_eq X.hom L _ jF_fst t htreg _ ?_⟩
  rw [Sard.pullbackGlobal_add, Sard.pullbackGlobal_smul]
  have h0 : (jF X.hom).appTop.hom (Sard.epsFn X) = 0 := jF_appTop_eps X.hom
  rw [h0, zero_smul, add_zero]

omit [LocallyOfFiniteType X.hom] in
/-- **`ZeroSchemeBundleShear`, proved** (abelian surface, `L` ample). -/
theorem zeroSchemeBundleShear [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2)
    [Stacks.Ample.IsInvertibleModule X.left L] : ZeroSchemeBundleShear L :=
  zeroSchemeBundleShear_of L (shearSectionsRegular L hdim)

omit [LocallyOfFiniteType X.hom] in
/-- **`NormalRestrictionShear` from `EmbeddedNormalUnique` alone.** -/
theorem normalRestrictionShear_of_unique [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) [Stacks.Ample.IsInvertibleModule X.left L]
    (hu : EmbeddedNormalUnique L) : NormalRestrictionShear L :=
  normalRestrictionShear_of L hu (zeroSchemeBundleShear L hdim)

end ShearRegularX

end InfBN

/-- **`OpenPareschi18Split` for the concrete `nT`**: on every setting, the vanishing clauses for
`nTrans` and its independence (`EpsExact`, which makes `nTrans` the normal section, is proved:
`epsExact`). -/
theorem openPareschi18Split_of_concrete
    (h : OnEverySetting fun X _ _ L _ n =>
      InfBN.Pareschi18Vanishing X L n (InfBN.nTrans L) ∧
          InfBN.TranslationsIndependentConcrete X L) :
    OpenPareschi18Split := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  obtain ⟨hv, hi⟩ := h X hdim L hamp n hn hh0 hNS
  exact ⟨InfBN.nTrans L, hv, hi⟩

/-- **`OpenPareschi18Split` from the vanishing clauses, `∂ ∘ nTrans = dφ_L` and `T₀K(L) = 0`.** -/
theorem openPareschi18Split_of_dPhi
    (h : OnEverySetting fun X _ _ L _ n =>
      InfBN.Pareschi18Vanishing X L n (InfBN.nTrans L) ∧
        ∃ D : InfBN.TangentVector X →ₗ[ℂ] InfBN.H1O X,
          InfBN.ConnectingNTrans L D ∧ InfBN.TangentKernelZero D) :
    OpenPareschi18Split := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  obtain ⟨hv, D, hD, hK⟩ := h X hdim L hamp n hn hh0 hNS
  exact ⟨InfBN.nTrans L, hv, InfBN.translationsIndependentConcrete_of L hdim hamp D hD hK⟩

/-- **`OpenPareschi18Split` from the vanishing clauses and the narrow kernel statements.** -/
theorem openPareschi18Split_of_kernel
    (h : OnEverySetting fun X _ _ L _ n =>
      InfBN.Pareschi18Vanishing X L n (InfBN.nTrans L) ∧ InfBN.NTransLinearModW L ∧
        InfBN.NormalRestrictionShear L ∧ InfBN.TangentKernelZeroPic L) :
    OpenPareschi18Split := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  obtain ⟨hv, hlin, hbr, hK⟩ := h X hdim L hamp n hn hh0 hNS
  exact ⟨InfBN.nTrans L, hv,
    InfBN.translationsIndependentConcrete_of_kernel L hdim hamp hlin hbr hK⟩

end AbelianPetri

/-! ## `EmbeddedNormalUnique`

Let `τ = translate η`, `p : X[ε] → X`, `C[ε] = C × Spec ℂ[ε]`.
* `-ξ` is `ξ` followed by the inversion (Stacks `tangentArrow_zsmul_val` at `d = -1`), so
  `translate (-η)` is the inverse of `translate η`.
* If `nTrans η = s|_C` then `(curveEps ≫ τ)^*(p^*t - ε p^*s) = 0`: on `C[ε]`,
  `transMap^* t = iota v` and `ε • transMap^* s = iota (s|_C)`, and `transN v = s|_C`.
  So `V(t - ε s) ⊇ τ(C[ε])`, i.e. `linZero t (-s) ≤ shearZero (-η)` as ideals.
* The reverse inclusion is local algebra on `W = p⁻¹ V` (`V` trivialising `L`): there
  `shearZero = (β f)`, `linZero = (α f + ε α h)`, with `π ∘ α = π ∘ β = id`, `ker π = ε R`,
  `ε² = 0` (`π` the closed fibre, `α = p^♯`, `β = (τ ≫ p)^♯`): `ring_key`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite CartesianMonoidalCategory
  MonoidalCategory
open scoped MonObj

namespace AbelianPetri
namespace InfBN
namespace ENU

/-! ### The ring lemma -/

/-- **Inclusion of first-order deformations with the same closed fibre, one of them constant.**
`R` with `ε² = 0`, `π : R → A` with kernel `ε R`, `β` a section of `π`. If `G` lifts `f` and lies
in `(β f)`, then `β f ∈ (G)`. -/
theorem ring_key {R A : Type*} [CommRing R] [CommRing A] (π : R →+* A) (β : A →+* R)
    (hπβ : ∀ a, π (β a) = a) (ε : R) (hε : ε * ε = 0) (hπε : π ε = 0)
    (hker : ∀ r, π r = 0 → ∃ b, r = ε * b) (f : A) (G : R) (hG : π G = f)
    (hmem : G ∈ Ideal.span {β f}) : β f ∈ Ideal.span {G} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨r, hr⟩ := hker (G - β f) (by rw [map_sub, hG, hπβ, sub_self])
  have hπd : π (c - 1) * f = 0 := by
    have h1 : (c - 1) * β f = ε * r := by rw [sub_mul, one_mul, hc, hr]
    have := congrArg π h1
    rwa [map_mul, map_mul, hπβ, hπε, zero_mul] at this
  obtain ⟨e, he⟩ := hker ((c - 1) - β (π (c - 1))) (by rw [map_sub, hπβ, sub_self])
  have hdf : (c - 1) * β f = ε * e * β f := by
    have hd : c - 1 = β (π (c - 1)) + ε * e := by rw [← he]; ring
    rw [hd, add_mul, ← map_mul, hπd, map_zero, zero_add]
  have hεG : ε * β f = ε * G := by
    have : ε * (G - β f) = 0 := by rw [hr, ← mul_assoc, hε, zero_mul]
    rw [mul_sub, sub_eq_zero] at this
    exact this.symm
  refine Ideal.mem_span_singleton'.mpr ⟨1 - e * ε, ?_⟩
  linear_combination (-1 : R) * hc + hdf + e * hεG

/-! ### `-ξ` is `ξ` followed by the inversion -/

variable {X : Over (Spec (.of ℂ))} [GrpObj X]

theorem dotted_neg_val (s : Spec (.of ℂ)) (θ : DottedTangentArrow X.hom ((η[X]).left s)) :
    (-θ).val = θ.val ≫ ι[X].left := by
  rw [← neg_one_zsmul, Stacks.Groupoids.tangentArrow_zsmul_val X s θ (-1), zpow_neg_one]
  simp [Hom.inv_def]

variable [LocallyOfFiniteType X.hom]

theorem neg_ξ (ξ : TangentVector X) : (-ξ).ξ = ξ.ξ ≫ ι[X].left := by
  have h := dotted_neg_val (X := X) (IsLocalRing.closedPoint ℂ) (tangentEquiv X ξ)
  have h2 : (-ξ).ξ = specDualToK X ≫ ((tangentEquiv X ξ).val ≫ ι[X].left) := by
    change specDualToK X ≫ (-(tangentEquiv X ξ)).val = _
    exact congrArg (specDualToK X ≫ ·) h
  rw [h2]
  change specDualToK X ≫ (specDualToC X ≫ ξ.ξ) ≫ ι[X].left = _
  rw [← Category.assoc, ← Category.assoc, specDualToK_toC, Category.id_comp]

theorem neg_v (ξ : TangentVector X) : (-ξ).v = ξ.v⁻¹ := by
  ext1
  simp [TangentVector.v, neg_ξ, Hom.inv_def]

theorem translate_neg_comp (ξ : TangentVector X) : ξ.translate ≫ (-ξ).translate = 𝟙 _ := by
  have h := congrArg CommaMorphism.left (shearO_shearO_inv X ξ.v ξ.factorsSnd)
  change shear X ξ.v ≫ shear X (-ξ).v = 𝟙 _
  rw [neg_v]
  exact h

theorem neg_translate_comp (ξ : TangentVector X) : (-ξ).translate ≫ ξ.translate = 𝟙 _ := by
  have h := congrArg CommaMorphism.left
    (shearO_shearO_inv X ξ.v⁻¹ (factorsSnd_inv X ξ.v ξ.factorsSnd))
  rw [inv_inv] at h
  change shear X (-ξ).v ≫ shear X ξ.v = 𝟙 _
  rw [neg_v]
  exact h

/-! ### Points: the translation is the identity on the underlying space -/

theorem dualClosedPoint_surj : Function.Surjective dualClosedPoint.base := by
  intro y
  have hs : Function.Surjective (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom :=
    fun z => ⟨TrivSqZeroExt.inl z, rfl⟩
  have h1 :=
    _root_.range_comap_of_surjective (f := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) (hf := hs)
  have h2 : PrimeSpectrum.zeroLocus
      (RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom : Set (DualNumber ℂ)) = Set.univ := by
    rw [PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro x hx
    have hx' : x.fst = 0 := hx
    refine mem_nilradical.2 ⟨2, ?_⟩
    rw [pow_two]
    ext <;> simp [hx']
  have : y ∈ Set.range (PrimeSpectrum.comap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) := by
    rw [h1, h2]; trivial
  obtain ⟨x, hx⟩ := this
  exact ⟨x, hx⟩

omit [LocallyOfFiniteType X.hom] [GrpObj X] in
theorem jF_surj : Function.Surjective (jF X.hom).base := by
  have : Surjective dualClosedPoint := ⟨dualClosedPoint_surj⟩
  have : Surjective (jF X.hom) :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_closedFibre X.hom).flip
      inferInstance
  exact this.surj

omit [LocallyOfFiniteType X.hom] in
theorem translate_base (ξ : TangentVector X) :
    ∀ y, ξ.translate.base y = y := by
  intro y
  obtain ⟨x, rfl⟩ := jF_surj (X := X) y
  have h : jF X.hom ≫ ξ.translate = jF X.hom := sigma_translate ξ
  change (jF X.hom ≫ ξ.translate).base x = _
  rw [h]

omit [LocallyOfFiniteType X.hom] in
theorem preimage_translate_fst (ξ : TangentVector X) (V : X.left.Opens) :
    (ξ.translate ≫ pullback.fst X.hom dualStructure) ⁻¹ᵁ V =
      pullback.fst X.hom dualStructure ⁻¹ᵁ V := by
  ext y
  change (pullback.fst X.hom dualStructure).base (ξ.translate.base y) ∈ V ↔ _
  rw [translate_base]
  rfl

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem preimage_jF_fst (V : X.left.Opens) :
    jF X.hom ⁻¹ᵁ (pullback.fst X.hom dualStructure ⁻¹ᵁ V) = V := by
  ext x
  have : (pullback.fst X.hom dualStructure).base ((jF X.hom).base x) = x := by
    change (jF X.hom ≫ pullback.fst X.hom dualStructure).base x = x
    rw [jF_fst]
    rfl
  change (pullback.fst X.hom dualStructure).base ((jF X.hom).base x) ∈ V ↔ x ∈ V
  rw [this]

theorem appLE_id_eq {A : Scheme.{0}} (h : A ⟶ A) (hh : h = 𝟙 A) (V : A.Opens) (e : V ≤ h ⁻¹ᵁ V)
    (a : Γ(A, V)) : h.appLE V V e a = a := by
  subst hh
  have h1 : (𝟙 A : A ⟶ A).appLE V V e = 𝟙 _ := by
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact (Category.id_comp _).trans
      ((congrArg A.presheaf.map (Subsingleton.elim _ _)).trans (A.presheaf.map_id _))
  rw [h1]
  rfl

/-! ### `transN` -/

section Main

variable (L : X.left.Modules)
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]

omit [LocallyOfFiniteType X.hom]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] in
theorem transN_add (t : Γ(L, ⊤)) (ξ : TangentVector X)
    (v w : Γ((Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ), ⊤)) :
    transN L t ξ (v + w) = transN L t ξ v + transN L t ξ w := by
  simp only [transN, map_add]

omit [LocallyOfFiniteType X.hom]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] in
theorem transN_eq_zero (t : Γ(L, ⊤)) (ξ : TangentVector X)
    (v : Γ((Scheme.Modules.pullback (closedC L t)).obj (transBundle L t ξ), ⊤))
    (h : transN L t ξ v = 0) : v = 0 :=
  iso_app_top_eq_zero ((Scheme.Modules.pullbackComp (closedC L t) (transMap L t ξ)).app L) _
    (iso_app_top_eq_zero ((Scheme.Modules.pullbackCongr (closedC_transMap L t ξ)).app L) _ h)

omit [LocallyOfFiniteType X.hom]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] in
theorem transN_pgs (t : Γ(L, ⊤)) (ξ : TangentVector X) (a : Γ(L, ⊤)) :
    transN L t ξ (pullbackGlobalSections (closedC L t) _
      (pullbackGlobalSections (transMap L t ξ) L a)) = pullbackGlobalSections (curveι L t) L a := by
  rw [transN, SectionsEqualizer.pullbackGlobalSections_comp,
    SectionsEqualizer.pullbackGlobalSections_congr]

/-! ### The section `t - ε s` vanishes on the translate `τ(C[ε])` -/

omit [LocallyOfFiniteType X.hom] in
/-- **On `C[ε]`**: if `nTrans ν = s|_C`, then `g^* t - ε g^* s = 0` (`g = transMap ν`). -/
theorem vanish (t : Γ(L, ⊤)) (ν : TangentVector X) (s : Γ(L, ⊤))
    (hν : nTrans L t ν = normalOfLinear L t s) :
    pullbackGlobalSections (transMap L t ν) L t +
      epsY L t • pullbackGlobalSections (transMap L t ν) L (-s) = 0 := by
  have E := epsExact L t
  obtain ⟨⟨hz1, h1⟩, hepi, ⟨hz2, h2⟩⟩ := E ν
  obtain ⟨iota, hι, -, -⟩ := exists_eps_factor _ _ hz1 h1 hz2 h2
  obtain ⟨v, hu, hv⟩ := nTrans_spec L t E ν
  have hvt := hv iota hι
  have hy : iota.app ⊤ (pullbackGlobalSections (closedC L t) (transBundle L t ν)
      (pullbackGlobalSections (transMap L t ν) L (-s))) =
        epsY L t • pullbackGlobalSections (transMap L t ν) L (-s) := by
    have h5 : iota.app ⊤ ((unitC L t ν).app ⊤ (pullbackGlobalSections (transMap L t ν) L (-s))) =
        (epsMap L t ν).app ⊤ (pullbackGlobalSections (transMap L t ν) L (-s)) := by
      rw [← hι]; rfl
    have h6 : (epsMap L t ν).app ⊤ (pullbackGlobalSections (transMap L t ν) L (-s)) =
        epsY L t • pullbackGlobalSections (transMap L t ν) L (-s) := by
      change (pullback (curveOf X L t) dualStructure).presheaf.map
        (⊤ : (pullback (curveOf X L t) dualStructure).Opens).leTop.op (epsY L t) •
          pullbackGlobalSections (transMap L t ν) L (-s) = _
      rw [Nat.ring_map_top_self]
    rw [← h6, ← h5]
    exact congrArg (iota.app ⊤) (SectionsEqualizer.pullbackGlobalSections_unit (closedC L t)
      (transBundle L t ν) _)
  have hsum : v + pullbackGlobalSections (closedC L t) (transBundle L t ν)
      (pullbackGlobalSections (transMap L t ν) L (-s)) = 0 := by
    apply transN_eq_zero L t ν
    rw [transN_add, transN_pgs]
    have h4 : transN L t ν v = pullbackGlobalSections (curveι L t) L s := by
      have h7 : (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom
          (transN L t ν v) =
          (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom
            (pullbackGlobalSections (curveι L t) L s) := hu.symm.trans hν
      have hc : ∀ x, (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).hom.hom
          ((cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).inv.hom x) = x :=
        fun x => by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
            LinearMap.id_apply]
      have :=
        congrArg (cohomologyOverFieldZeroLinearIso ℂ (curveOf X L t) (normalBundle L t)).hom.hom h7
      exact (hc _).symm.trans (this.trans (hc _))
    rw [h4, map_neg, add_neg_cancel]
  rw [← hvt, ← hy]
  have h8 := congrArg (fun z => (iota.app ⊤) z) hsum
  exact (map_add (ConcreteCategory.hom (Scheme.Modules.Hom.app iota ⊤)) v _).symm.trans
    (h8.trans (map_zero _))

omit [LocallyOfFiniteType X.hom]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] in
omit [GrpObj X] in
theorem ker_curveEps (t : Γ(L, ⊤)) : (curveEps L t).ker =
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).comap
        (pullback.fst X.hom dualStructure) := by
  rw [← (isPullback_curveEps L t).isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]

omit [LocallyOfFiniteType X.hom]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] in
theorem appTop_epsFn (t : Γ(L, ⊤)) (ν : TangentVector X) :
    (curveEps L t ≫ ν.translate).appTop (Sard.epsFn X) = epsY L t := by
  have hs : (curveEps L t ≫ ν.translate) ≫ pullback.snd X.hom dualStructure =
      pullback.snd (curveOf X L t) dualStructure := by
    rw [Category.assoc, shear_snd, curveEps, pullback.lift_snd]
  change ((pullback.snd X.hom dualStructure).appTop ≫ (curveEps L t ≫ ν.translate).appTop).hom
    Sard.epsT = _
  rw [← Scheme.Hom.comp_appTop, hs]

omit [LocallyOfFiniteType X.hom] in
/-- The pull-back of `p^* t - ε p^* s` along `curveEps ≫ translate ν` is zero. -/
theorem vanish_eps (t : Γ(L, ⊤)) (ν : TangentVector X) (s : Γ(L, ⊤))
    (hν : nTrans L t ν = normalOfLinear L t s) :
    pullbackGlobalSections (curveEps L t) _ (pullbackGlobalSections ν.translate (Sard.epsBundle X L)
      (pullbackGlobalSections (pullback.fst X.hom dualStructure) L t +
        Sard.epsFn X • pullbackGlobalSections (pullback.fst X.hom dualStructure) L (-s))) = 0 := by
  have hc1 := SectionsEqualizer.pullbackGlobalSections_comp (curveEps L t) ν.translate
    (Sard.epsBundle X L) (pullbackGlobalSections (pullback.fst X.hom dualStructure) L t +
        Sard.epsFn X • pullbackGlobalSections (pullback.fst X.hom dualStructure) L (-s))
  refine iso_app_top_eq_zero ((Scheme.Modules.pullbackComp (curveEps L t) ν.translate).app
    (Sard.epsBundle X L)) _ (hc1.trans ?_)
  have hcomp : (curveEps L t ≫ ν.translate) ≫ pullback.fst X.hom dualStructure =
      transMap L t ν := by
    rw [transMap, Category.assoc]
  have hc : ∀ a : Γ(L, ⊤),
      ((Scheme.Modules.pullbackCongr hcomp).hom.app L).app ⊤
        (((Scheme.Modules.pullbackComp (curveEps L t ≫ ν.translate)
          (pullback.fst X.hom dualStructure)).hom.app L).app ⊤
          (pullbackGlobalSections (curveEps L t ≫ ν.translate) _
            (pullbackGlobalSections (pullback.fst X.hom dualStructure) L a))) =
        pullbackGlobalSections (transMap L t ν) L a := fun a => by
    rw [SectionsEqualizer.pullbackGlobalSections_comp,
        SectionsEqualizer.pullbackGlobalSections_congr]
  refine iso_app_top_eq_zero ((Scheme.Modules.pullbackComp (curveEps L t ≫ ν.translate)
    (pullback.fst X.hom dualStructure)).app L) _
    (iso_app_top_eq_zero ((Scheme.Modules.pullbackCongr hcomp).app L) _ ?_)
  simp only [Iso.app_hom, map_add, SectionsEqualizer.pullbackGlobalSections_smul,
    Scheme.Modules.Hom.app_smul]
  rw [hc, hc, appTop_epsFn]
  exact vanish L t ν s hν

/-! ### `V(t - ε s) ⊇ translate (-ν) ⁻¹ (C[ε])` -/

theorem lin_le_shear (t : Γ(L, ⊤)) (ν : TangentVector X) (s : Γ(L, ⊤))
    (hν : nTrans L t ν = normalOfLinear L t s) : linZero L t (-s) ≤ shearZero L t (-ν) := by
  have hE : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property (Sard.epsBundle X L) :=
    isInvertible_pullbackObj _ _
  have hE' : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property
      ((Scheme.Modules.pullback ν.translate).obj (Sard.epsBundle X L)) :=
    isInvertible_pullbackObj _ _
  have hlin : linZero L t (-s) = zeroScheme _ (Sard.epsBundle X L)
      (pullbackGlobalSections (pullback.fst X.hom dualStructure) L t +
        Sard.epsFn X • pullbackGlobalSections (pullback.fst X.hom dualStructure) L (-s)) := by
    simp only [linZero, Sard.pullbackGlobal_eq_pgs]
    rfl
  have hsh : shearZero L t (-ν) = (Stacks.RegularSectionSequence.zeroScheme X.left L t).comap
      ((-ν).translate ≫ pullback.fst X.hom dualStructure) := by
    simp only [shearZero, Sard.pullbackGlobal_eq_pgs]
    exact GoodNeighbourhood.zeroScheme_pullback_eq_comap _ L t
  have h1 := (factorsThrough_ideal_iff_ideal_le_ker _ _).1
    ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _ _ _ _).1 (vanish_eps L t ν s hν))
  have h1' : (linZero L t (-s)).comap ν.translate ≤
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).comap
        (pullback.fst X.hom dualStructure) := by
    rw [hlin, ← GoodNeighbourhood.zeroScheme_pullback_eq_comap, ← ker_curveEps]
    exact h1
  have h2 := Scheme.IdealSheafData.comap_mono (f := (-ν).translate) h1'
  simp only [← Scheme.IdealSheafData.comap_comp, neg_translate_comp,
    Scheme.IdealSheafData.comap_id] at h2
  rw [hsh]
  exact h2

/-! ### The reverse inclusion, locally -/

omit [LocallyOfFiniteType X.hom] in
theorem shear_le_lin_local (t : Γ(L, ⊤)) (ζ : TangentVector X) (s : Γ(L, ⊤))
    (h : linZero L t s ≤ shearZero L t ζ) (V : X.left.affineOpens)
    (e : Γ(L, V.1) ≃ₗ[Γ(X.left, V.1)] Γ(X.left, V.1))
    (W : (pullback X.hom dualStructure).affineOpens)
    (hW : W.1 = pullback.fst X.hom dualStructure ⁻¹ᵁ V.1) :
    (shearZero L t ζ).ideal W ≤ (linZero L t s).ideal W := by
  have : L.IsQuasicoherent := Stacks.Divisors.isQuasicoherent_of_isInvertible L
  have hE : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property (Sard.epsBundle X L) :=
    isInvertible_pullbackObj _ _
  have hS : SheafOfModules.IsInvertible (pullback X.hom dualStructure).sheaf.obj
      (pullback X.hom dualStructure).ringCatSheaf.property (shearBundle L ζ) :=
    isInvertible_pullbackObj _ _
  have hWp : W.1 ≤ pullback.fst X.hom dualStructure ⁻¹ᵁ V.1 := hW.le
  have hWg : W.1 ≤ (ζ.translate ≫ pullback.fst X.hom dualStructure) ⁻¹ᵁ V.1 := by
    rw [preimage_translate_fst, hW]
  have hVj : V.1 ≤ jF X.hom ⁻¹ᵁ W.1 := by rw [hW, preimage_jF_fst]
  have hjV : jF X.hom ⁻¹ᵁ W.1 ≤ V.1 := by rw [hW, preimage_jF_fst]
  obtain ⟨e', he'⟩ := Stacks.Divisors.exists_linearEquiv_pullbackSection
    (pullback.fst X.hom dualStructure) L V.2 W.2 hWp e
  have hsh : (shearZero L t ζ).ideal W = Ideal.span
      {(ζ.translate ≫ pullback.fst X.hom dualStructure).appLE V.1 W.1 hWg
        (e (L.presheaf.map (homOfLE le_top).op t))} := by
    have := Stacks.Divisors.zeroScheme_ideal_pullbackGlobalSections
      (ζ.translate ≫ pullback.fst X.hom dualStructure) L V W hWg e t
    simp only [shearZero, Sard.pullbackGlobal_eq_pgs]
    exact this
  have hlin : (linZero L t s).ideal W = Ideal.span
      {(pullback.fst X.hom dualStructure).appLE V.1 W.1 hWp
          (e (L.presheaf.map (homOfLE le_top).op t)) +
        (pullback X.hom dualStructure).presheaf.map (homOfLE le_top).op (Sard.epsFn X) *
          (pullback.fst X.hom dualStructure).appLE V.1 W.1 hWp
            (e (L.presheaf.map (homOfLE le_top).op s))} := by
    simp only [linZero, Sard.pullbackGlobal_eq_pgs]
    refine zeroScheme_ideal_of_trivialization _ _ _ W e' _ ?_
    rw [map_add, Scheme.Modules.map_smul, map_add, map_smul,
      Stacks.Divisors.map_pullbackGlobalSections _ L hWp,
      Stacks.Divisors.map_pullbackGlobalSections _ L hWp, he', he', smul_eq_mul]
  have key : ∀ z : Γ(X.left, jF X.hom ⁻¹ᵁ W.1),
      X.left.presheaf.map (homOfLE hjV).op (X.left.presheaf.map (homOfLE hVj).op z) = z := by
    intro z
    rw [← CommRingCat.comp_apply, ← Functor.map_comp,
      Subsingleton.elim ((homOfLE hVj).op ≫ (homOfLE hjV).op) (𝟙 _),
      CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  have hπβ : ∀ a, ((jF X.hom).appLE W.1 V.1 hVj)
      (((ζ.translate ≫ pullback.fst X.hom dualStructure).appLE V.1 W.1 hWg) a) = a := by
    intro a
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    exact appLE_id_eq _ (jF_translate_fst ζ) _ _ a
  have hπα : ∀ a, ((jF X.hom).appLE W.1 V.1 hVj)
      (((pullback.fst X.hom dualStructure).appLE V.1 W.1 hWp) a) = a := by
    intro a
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    exact appLE_id_eq _ jF_fst _ _ a
  have hπε : ((jF X.hom).appLE W.1 V.1 hVj)
      ((pullback X.hom dualStructure).presheaf.map (homOfLE le_top).op (Sard.epsFn X)) = 0 := by
    change (X.left.presheaf.map (homOfLE hVj).op) ((jF X.hom).app W.1 (epsG X.hom W.1)) = 0
    rw [jF_app_eps, map_zero]
  have hker : ∀ r, ((jF X.hom).appLE W.1 V.1 hVj) r = 0 → ∃ b,
      r = (pullback X.hom dualStructure).presheaf.map (homOfLE le_top).op (Sard.epsFn X) * b := by
    intro r hr
    have hr0 : (jF X.hom).app W.1 r = 0 := by
      rw [← key ((jF X.hom).app W.1 r)]
      have hr2 : X.left.presheaf.map (homOfLE hVj).op ((jF X.hom).app W.1 r) = 0 := hr
      rw [hr2, map_zero]
    exact kerEps_gen X.hom W r hr0
  have hmem := h W (by rw [hlin]; exact Ideal.mem_span_singleton_self _)
  rw [hsh] at hmem
  have hG : ((jF X.hom).appLE W.1 V.1 hVj)
      ((pullback.fst X.hom dualStructure).appLE V.1 W.1 hWp
          (e (L.presheaf.map (homOfLE le_top).op t)) +
        (pullback X.hom dualStructure).presheaf.map (homOfLE le_top).op (Sard.epsFn X) *
          (pullback.fst X.hom dualStructure).appLE V.1 W.1 hWp
            (e (L.presheaf.map (homOfLE le_top).op s))) =
        e (L.presheaf.map (homOfLE le_top).op t) := by
    rw [map_add, map_mul, hπα, hπα, hπε, zero_mul, add_zero]
  have hk := ring_key ((jF X.hom).appLE W.1 V.1 hVj).hom
    ((ζ.translate ≫ pullback.fst X.hom dualStructure).appLE V.1 W.1 hWg).hom hπβ _
    (epsG_mul_self X.hom W.1) hπε hker _ _ hG hmem
  rw [hsh, hlin]
  exact (Ideal.span_singleton_le_iff_mem _).2 hk

omit [LocallyOfFiniteType X.hom] in
theorem shear_le_lin (t : Γ(L, ⊤)) (ζ : TangentVector X) (s : Γ(L, ⊤))
    (h : linZero L t s ≤ shearZero L t ζ) : shearZero L t ζ ≤ linZero L t s := by
  have : IsAffineHom (pullback.fst X.hom dualStructure) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback X.hom dualStructure).flip inferInstance
  have hcov : ∀ x : X.left, ∃ V : X.left.affineOpens, x ∈ V.1 ∧
      Nonempty (Γ(L, V.1) ≃ₗ[Γ(X.left, V.1)] Γ(X.left, V.1)) := fun x => by
    obtain ⟨V, hx, -, he⟩ := exists_affineOpens_linearEquiv_le X.left L x ⊤ trivial
    exact ⟨V, hx, he⟩
  choose V hxV he using hcov
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun x => ⟨pullback.fst X.hom dualStructure ⁻¹ᵁ (V x).1, (V x).2.preimage _⟩) ?_
    (fun x => shear_le_lin_local L t ζ s h (V x) (he x).some _ rfl)
  refine eq_top_iff.2 fun y _ => ?_
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨(pullback.fst X.hom dualStructure).base y, hxV _⟩

/-! ### `restrSpan` is the image of the restriction -/

omit [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] [GrpObj X]
    [LocallyOfFiniteType X.hom] in
theorem exists_of_mem_restrSpan (t : Γ(L, ⊤)) (w : H0N L t) (hw : w ∈ restrSpan L t) :
    ∃ s : Γ(L, ⊤), normalOfLinear L t s = w := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp only [normalOfLinear, map_zero]; exact LinearMap.map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by simp only [normalOfLinear, map_add]; exact LinearMap.map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨X.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c) • a, ?_⟩
    simp only [normalOfLinear]
    rw [cohIso_inv_smul, SectionsEqualizer.pullbackGlobalSections_smul]
    rfl

/-! ### The theorem -/

/-- **`EmbeddedNormalUnique`, proved** (for invertible `L`). -/
theorem embeddedNormalUnique : EmbeddedNormalUnique L := by
  intro t _ ξ hξ
  have hneg : nTrans L t (-ξ) ∈ restrSpan L t := by
    have h := nTransSMul L t (-1 : ℂ) ξ
    rw [neg_one_smul, neg_one_smul] at h
    rw [h]
    exact Submodule.neg_mem _ hξ
  obtain ⟨s, hs⟩ := exists_of_mem_restrSpan L t _ hneg
  refine ⟨-s, ?_⟩
  have h1 := lin_le_shear L t (-ξ) s hs.symm
  rw [neg_neg] at h1
  exact le_antisymm (shear_le_lin L t ξ (-s) h1) h1

end Main

end ENU
end InfBN
end AbelianPetri

/-! ## Assembly: the concrete translations are independent, given `TwoParamDecomp` and `T₀K(L) = 0`
-/

namespace AbelianPetri
namespace InfBN

variable {X : Over (Spec (.of ℂ))} [GrpObj X]

/-- **`TranslationsIndependentConcrete` from `TwoParamDecomp` and `TangentKernelZeroPic`.**
Linearity: `nTransAdd_of_decomp` and `nTransSMul`; the shear bridge: `embeddedNormalUnique` and
`normalRestrictionShear_of_unique`. -/
theorem translationsIndependentConcrete_of_decomp [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hd : TwoParamDecomp L) (hK : TangentKernelZeroPic L) :
    TranslationsIndependentConcrete X L :=
  translationsIndependentConcrete_of_kernel L hdim hamp
    (nTransLinearModW_of L (nTransAdd_of_decomp L hd) (nTransSMul L))
    (normalRestrictionShear_of_unique L hdim (ENU.embeddedNormalUnique L)) hK

end InfBN

/-- **`OpenPareschi18Split` from the vanishing clauses, `TwoParamDecomp` and `T₀K(L) = 0`.** -/
theorem openPareschi18Split_of_decomp
    (h : OnEverySetting fun X _ _ L _ n =>
      InfBN.Pareschi18Vanishing X L n (InfBN.nTrans L) ∧ InfBN.TwoParamDecomp L ∧
        InfBN.TangentKernelZeroPic L) :
    OpenPareschi18Split := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  obtain ⟨hv, hd, hK⟩ := h X hdim L hamp n hn hh0 hNS
  exact ⟨InfBN.nTrans L, hv, InfBN.translationsIndependentConcrete_of_decomp hdim L hamp hd hK⟩

end AbelianPetri
