/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.NuNat

/-!
# `DualizingNatural`: the Serre-duality chain is natural in the module

`CurveDuality.dualizingModuleHomLinearEquiv` is a chain of nine linear equivalences. Each is
natural in `F`: link 1 by naturality of `singleFunctorCompHomologyFunctorIso`, link 3 because
the duality map is `Rf_*(-) ≫ trace`, link 6 by `homologyTotalRightDerivedSingleShiftIso_eq`
(a component of a natural isomorphism), the last by naturality of
`affineBaseHigherDirectImageIso`; the others are functors applied or identities.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace AbelianPetri
namespace DualNat

open Stacks.Duality AlgebraicGeometry.CurveDuality

theorem mpr_linearEquiv_apply {C : Type*} [Category C] {R : Type*} [Semiring R] [Preadditive C]
    [Linear R C] {M : Type*} [AddCommGroup M] [Module R M] {F A B : C} (h : A = B)
    (hT : ((F ⟶ A) ≃ₗ[R] M) = ((F ⟶ B) ≃ₗ[R] M)) (e : (F ⟶ B) ≃ₗ[R] M) (ψ : F ⟶ A) :
    (hT.mpr e) ψ = e (ψ ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

theorem comp_helper {C : Type*} [Category C] {P Q Q' R S T : C} {a : P ⟶ Q} {b : Q ⟶ R}
    {c : P ⟶ Q'} {d : Q' ⟶ R} {e : R ⟶ S} {x : S ⟶ T} (h : a ≫ b = c ≫ d) :
    a ≫ ((b ≫ e) ≫ x) = c ≫ d ≫ e ≫ x := by
  simp only [Category.assoc, reassoc_of% h]

/-- Link 1: `homologyFromSingle⁻¹` is natural. -/
theorem homologyFromSingle_symm_naturality {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (R : Type*) [Ring R] [Linear R C] {P Q : C} (g : P ⟶ Q)
    (W : DerivedCategory C) (q : ℤ) (hP hQ) (x : Q ⟶ (DerivedCategory.homologyFunctor C q).obj W) :
    (LinearEquiv.ofBijective (DerivedCategory.homologyFromSingleLinearMap P W q R) hP).symm
        (g ≫ x) =
      (DerivedCategory.singleFunctor C q).map g ≫
        (LinearEquiv.ofBijective (DerivedCategory.homologyFromSingleLinearMap Q W q R)
            hQ).symm x := by
  apply (LinearEquiv.ofBijective (DerivedCategory.homologyFromSingleLinearMap P W q R) hP).injective
  rw [LinearEquiv.apply_symm_apply]
  change g ≫ x = DerivedCategory.homologyFromSingle P W q _
  rw [DerivedCategory.homologyFromSingle_apply, Functor.map_comp]
  have hx := congrArg (fun y => g ≫ y)
    ((LinearEquiv.ofBijective (DerivedCategory.homologyFromSingleLinearMap Q W q R)
        hQ).apply_symm_apply x)
  rw [← hx]
  change g ≫ DerivedCategory.homologyFromSingle Q W q _ = _
  rw [DerivedCategory.homologyFromSingle_apply]
  have hn := (DerivedCategory.singleFunctorCompHomologyFunctorIso C q).inv.naturality g
  exact (reassoc_of% hn) _

section Curve

variable (k : Type) [Field k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k))

/-- Link 6: `H⁰(Rf_*(F[1])) ≅ R¹f_*F` is natural. -/
theorem shiftIso_naturality {F G : Y.Modules} (g : F ⟶ G) :
    (DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules 0).map
        ((derivedPushforward f).map ((DerivedCategory.singleFunctor Y.Modules (-1)).map g)) ≫
      (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso (Scheme.Modules.pushforward f)
        (derivedPushforward f) (Stacks.Duality.derivedPushforwardUnit f)
        (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) G (-1) 0 1
        (by omega)).hom =
    (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso (Scheme.Modules.pushforward f)
        (derivedPushforward f) (Stacks.Duality.derivedPushforwardUnit f)
        (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) F (-1) 0 1
        (by omega)).hom ≫ ((Scheme.Modules.pushforward f).rightDerived 1).map g := by
  rw [Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso_eq,
    Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso_eq]
  exact (Stacks.DerivedFunctor.singleShiftCompDerivedCompHomologyIsoRightDerived _ _
    (Stacks.Duality.derivedPushforwardUnit f)
    (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) (-1) 0 1
    (by omega)).hom.naturality g

/-- The last link: `Γ(Spec k, R^n f_* F) ≅ H^n(X, F)` is natural. -/
theorem gammaIso_naturality [QuasiCompact f] [QuasiSeparated f] {F G : Y.Modules}
    [hF : F.IsQuasicoherent] [hG : G.IsQuasicoherent] (g : F ⟶ G) (n : ℕ) :
    moduleSpecΓFunctor.map (((Scheme.Modules.pushforward f).rightDerived n).map g) ≫
        (gammaRightDerivedCohomologyOverFieldIso k f G n).hom =
      (gammaRightDerivedCohomologyOverFieldIso k f F n).hom ≫ cohomologyOverFieldMap k f g n := by
  have hn := (Stacks.Cohomology.AffineBase.affineBaseHigherDirectImageIso f n).inv.naturality
    (ObjectProperty.homMk g : (⟨F, hF⟩ :
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory) ⟶
      ⟨G, hG⟩)
  ext x
  have := congrArg (fun h => h.hom x) hn
  unfold gammaRightDerivedCohomologyOverFieldIso cohomologyOverFieldMap
  exact this

variable [IsProper f] [CompactSpace Y] [QuasiSeparatedSpace Y]
  (hpush : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)

/-- The value of the chain after the duality step, written out. -/
noncomputable def tail (F : Y.Modules) [F.IsQuasicoherent]
    (w : (quasiCoherentDerivedPushforward f hpush).obj (singleQuasiCoherent F inferInstance (-1)) ⟶
      DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))
    (η : cohomologyOverField k f F 1) : k :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
    ((moduleSpecΓFunctor.map
      ((Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso (Scheme.Modules.pushforward f)
        (derivedPushforward f) (Stacks.Duality.derivedPushforwardUnit f)
        (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) F (-1) 0 1
        (by omega)).inv ≫
        (DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules 0).map w.hom ≫
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso
            (Spec (CommRingCat.of k)).Modules 0).app
          (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf)).hom)).hom
      ((gammaRightDerivedCohomologyOverFieldIso k f F 1).inv η))

theorem dualizing_apply (hdim : topologicalKrullDim Y = 1) (F : Y.Modules) [F.IsQuasicoherent]
    (ψ : F ⟶ relativeDualizingModule f hpush
      (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))))
    (hωX : relativeDualizingModule f hpush
        (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) =
      (DerivedCategory.homologyFunctor Y.Modules (-1)).obj
        (relativeDualizingComplex f hpush
          (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).obj)
    (hb) (η : cohomologyOverField k f F 1) :
    letI : Linear k Y.Modules := modulesLinear k (Over.mk f)
    dualizingModuleHomLinearEquiv k f hpush F hdim ψ η =
      tail k f hpush F (dualityLinearEquiv k f hpush
        (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))
        (singleQuasiCoherent F inferInstance (-1))
        (ObjectProperty.homMk ((LinearEquiv.ofBijective
          (DerivedCategory.homologyFromSingleLinearMap F
            (relativeDualizingComplex f hpush
              (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).obj (-1) k)
          hb).symm (ψ ≫ eqToHom hωX)))) η := by
  let : Linear k Y.Modules := modulesLinear k (Over.mk f)
  unfold dualizingModuleHomLinearEquiv
  dsimp only
  rw [mpr_linearEquiv_apply hωX]
  rfl

omit [CompactSpace Y] [QuasiSeparatedSpace Y] in
/-- Link 3: the duality map `u ↦ Rf_*(u) ≫ trace` is natural. -/
theorem duality_comp {K K' : quasiCoherentDerivedCategory Y} (h : K ⟶ K')
    (u : K' ⟶ relativeDualizingComplex f hpush
      (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))) :
    letI : Linear k Y.Modules := modulesLinear k (Over.mk f)
    dualityLinearEquiv k f hpush (DerivedPushforward.derivedStructureSheaf
        (Spec (CommRingCat.of k)))
        K (h ≫ u) =
      (quasiCoherentDerivedPushforward f hpush).map h ≫
        dualityLinearEquiv k f hpush
          (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) K' u := by
  change relativeDualizingComplexHomEquiv f hpush _ K (h ≫ u) =
    _ ≫ relativeDualizingComplexHomEquiv f hpush _ K' u
  rw [relativeDualizingComplexHomEquiv_apply, relativeDualizingComplexHomEquiv_apply,
    Functor.map_comp, Category.assoc]

omit [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y] in
theorem tail_naturality {F G : Y.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent] (g : F ⟶ G)
    (w : (quasiCoherentDerivedPushforward f hpush).obj (singleQuasiCoherent G inferInstance (-1)) ⟶
      DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))
    (η : cohomologyOverField k f F 1) :
    tail k f hpush F ((quasiCoherentDerivedPushforward f hpush).map
        (ObjectProperty.homMk ((DerivedCategory.singleFunctor Y.Modules (-1)).map g) :
          singleQuasiCoherent F inferInstance (-1) ⟶ singleQuasiCoherent G inferInstance (-1)) ≫ w)
        η =
      tail k f hpush G w ((cohomologyOverFieldMap k f g 1).hom η) := by
  have h6 := shiftIso_naturality k f g
  have h6' : (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso
        (Scheme.Modules.pushforward f) (derivedPushforward f)
            (Stacks.Duality.derivedPushforwardUnit f)
        (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) F (-1) 0 1
        (by omega)).inv ≫
      (DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules 0).map
        ((derivedPushforward f).map ((DerivedCategory.singleFunctor Y.Modules (-1)).map g)) =
      ((Scheme.Modules.pushforward f).rightDerived 1).map g ≫
        (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso
        (Scheme.Modules.pushforward f) (derivedPushforward f)
            (Stacks.Duality.derivedPushforwardUnit f)
        (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) G (-1) 0 1
        (by omega)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h6, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h10 := gammaIso_naturality k f g 1
  have h10' : (gammaRightDerivedCohomologyOverFieldIso k f F 1).inv ≫
      moduleSpecΓFunctor.map (((Scheme.Modules.pushforward f).rightDerived 1).map g) =
      cohomologyOverFieldMap k f g 1 ≫ (gammaRightDerivedCohomologyOverFieldIso k f G 1).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h10, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hx := congrArg (fun h => h.hom η) h10'
  have hm : moduleSpecΓFunctor.map
      ((Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso (Scheme.Modules.pushforward f)
        (derivedPushforward f) (Stacks.Duality.derivedPushforwardUnit f)
        (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) F (-1) 0 1
        (by omega)).inv ≫
        (DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules 0).map
          ((quasiCoherentDerivedPushforward f hpush).map
            (ObjectProperty.homMk ((DerivedCategory.singleFunctor Y.Modules (-1)).map g) :
              singleQuasiCoherent F inferInstance (-1) ⟶ singleQuasiCoherent G inferInstance (-1)) ≫
            w).hom ≫
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso
            (Spec (CommRingCat.of k)).Modules 0).app
          (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf)).hom) =
      moduleSpecΓFunctor.map (((Scheme.Modules.pushforward f).rightDerived 1).map g) ≫
        moduleSpecΓFunctor.map
        ((Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso
            (Scheme.Modules.pushforward f)
          (derivedPushforward f) (Stacks.Duality.derivedPushforwardUnit f)
          (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) G (-1) 0 1
          (by omega)).inv ≫
          (DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules 0).map w.hom ≫
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso
              (Spec (CommRingCat.of k)).Modules 0).app
            (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf)).hom) := by
    rw [← Functor.map_comp]
    congr 1
    erw [Functor.map_comp]
    exact comp_helper h6'
  unfold tail
  rw [hm]
  exact congrArg (fun y => (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
    ((moduleSpecΓFunctor.map
        ((Stacks.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso
            (Scheme.Modules.pushforward f)
          (derivedPushforward f) (Stacks.Duality.derivedPushforwardUnit f)
          (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective Y) G (-1) 0 1
          (by omega)).inv ≫
          (DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules 0).map w.hom ≫
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso
              (Spec (CommRingCat.of k)).Modules 0).app
            (SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf)).hom)).hom y)) hx

theorem dualizingNatural (hdim : topologicalKrullDim Y = 1) :
    NuNat.DualizingNatural k f hpush hdim := by
  let : Linear k Y.Modules := modulesLinear k (Over.mk f)
  intro F G _ _ g φ η
  have hdeg : (-(ENat.toNat ((topologicalKrullDim Y).getD 0) : ℤ)) = -1 := by rw [hdim]; rfl
  have hωX : relativeDualizingModule f hpush
        (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k))) =
      (DerivedCategory.homologyFunctor Y.Modules (-1)).obj
        (relativeDualizingComplex f hpush
          (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).obj :=
    congrArg (fun c => (DerivedCategory.homologyFunctor Y.Modules c).obj
      (relativeDualizingComplex f hpush
        (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).obj) hdeg
  have := isGE_neg_one_relativeDualizingComplex_derivedStructureSheaf f hpush (le_of_eq hdim)
  have hbF : Function.Bijective (DerivedCategory.homologyFromSingleLinearMap F
    (relativeDualizingComplex f hpush
      (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).obj (-1) k) :=
          DerivedCategory.bijective_homologyFromSingle_of_isGE _ _ (-1)
  have hbG : Function.Bijective (DerivedCategory.homologyFromSingleLinearMap G
    (relativeDualizingComplex f hpush
      (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))).obj (-1) k) :=
          DerivedCategory.bijective_homologyFromSingle_of_isGE _ _ (-1)
  rw [dualizing_apply k f hpush hdim F _ hωX hbF, dualizing_apply k f hpush hdim G _ hωX hbG,
    Category.assoc]
  erw [homologyFromSingle_symm_naturality k g _ (-1) hbF hbG]
  generalize (LinearEquiv.ofBijective (DerivedCategory.homologyFromSingleLinearMap G _ (-1) k)
    hbG).symm (φ ≫ eqToHom hωX) = z
  have hc := duality_comp k f hpush
    (ObjectProperty.homMk ((DerivedCategory.singleFunctor Y.Modules (-1)).map g) :
      singleQuasiCoherent F inferInstance (-1) ⟶ singleQuasiCoherent G inferInstance (-1))
    (ObjectProperty.homMk z)
  erw [hc]
  exact tail_naturality k f hpush g _ η

end Curve

section Petri

open Stacks.Zeta InfBN

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

omit [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
theorem curveDualizingNatural : NuNat.CurveDualizingNatural L t := by
  let : CompactSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (curveOf X L t)
  let : QuasiSeparatedSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (curveOf X L t)
  exact dualizingNatural ℂ (curveOf X L t) _ _

omit [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- **`NuCup` holds** (`N_C` invertible). -/
theorem nuCup
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (normalBundle L t)] : Linear.NuCup L t :=
  NuNat.nuCup_of_invertible L t (curveDualizingNatural L t)

end Petri

end DualNat
end AbelianPetri
