/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PushedDegree
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.SmoothCharacteristicZero
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothEquidimensionalOverField
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.GroupScheme.Differentials
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFormula
import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.LocallyStrictlyPerfectGradedDual
import StacksFrontier.AlgebraicGeometry.Descent.CounitFlatBaseChange
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
import StacksFrontier.AlgebraicGeometry.StrictTransformFittingRank.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineLocalFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerArbitraryIndex
import StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.Generation

/-!
# An abelian surface as a smooth projective surface

The structure the surface theorems of the libraries ask for (Riemann–Roch, Serre duality,
Kodaira vanishing): an abelian surface over `ℂ` is smooth (Cartier's theorem, Stacks 047N:
`smooth_of_groupScheme_of_charZero`), smooth of relative dimension `2` (it is irreducible of
dimension `2`), and projective once it carries an ample line bundle
(`isProjectiveMorphism_of_isAmple`). Its canonical sheaf `⋀² Ω_X` is trivial
(`canonical_iso_unit`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- An abelian variety over `ℂ` is smooth (Cartier). -/
theorem smooth_hom : Smooth X.hom :=
  @smooth_of_groupScheme_of_charZero ℂ _ _ X.left X.hom ‹GrpObj X› inferInstance

/-- An abelian surface is smooth of relative dimension `2`. -/
theorem smoothOfRelativeDimension_two (hdim : topologicalKrullDim X.left = 2) :
    SmoothOfRelativeDimension 2 X.hom := by
  have := smooth_hom X
  have hequi : TopologicalSpace.Equidimensional X.left := by
    intro Z hZ W hW
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ hW
    rw [hZ, hW]
  exact smoothOfRelativeDimension_of_equidimensional ℂ X.hom hequi 2 (by rw [hdim]; rfl)

/-- An abelian variety with an ample line bundle is a projective variety. -/
theorem isProjectiveVariety (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) : IsProjectiveVariety ℂ X.hom :=
  { toIsVariety := inferInstance
    isProjective :=
      Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.isProjectiveMorphism_of_isAmple X.hom L
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X.left L).1 hamp) }

/-- The free sheaf `Ω_X ≅ 𝒪_X^{(I)}` has `|I| = 2`. -/
theorem card_differentials_index (hdim : topologicalKrullDim X.left = 2) (I : Type)
    (e : X.hom.relativeDifferentials ≅ SheafOfModules.free (R := X.left.ringCatSheaf) I) :
    ∃ _ : Fintype I, Fintype.card I = 2 := by
  have := smoothOfRelativeDimension_two X hdim
  have hΩ := Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials X.hom 2
  have hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      (SheafOfModules.free (R := X.left.ringCatSheaf) I) 2 :=
    Stacks.StrictTransformFittingRank.isFiniteLocallyFreeOfRank_of_iso e 2 hΩ
  have hc := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ
    X.hom (SheafOfModules.free (R := X.left.ringCatSheaf) I) 2
  have hfin : Finite I := AlgebraicGeometry.VectorBundleCodimensionOne.finite_of_isFiniteType_free
    (genericPoint X.left) I hc.isFiniteType
  let _ := Fintype.ofFinite I
  refine ⟨inferInstance, ?_⟩
  have h1 := SheafOfModules.rank_stalk_of_isFiniteLocallyFreeOfRank
    (SheafOfModules.free (R := X.left.ringCatSheaf) I) 2 (genericPoint X.left)
  have h2 := @SheafOfModules.rank_stalk_of_isFiniteLocallyFreeOfRank _
    (SheafOfModules.free (R := X.left.ringCatSheaf) I) (Fintype.card I)
    (SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv I _ (Fintype.equivFin I))
    (genericPoint X.left)
  rw [h1] at h2
  exact_mod_cast h2.symm

instance : Unique (Set.powersetCard (Fin 2) 2) where
  default := ⟨Finset.univ, by simp [Set.powersetCard]⟩
  uniq := fun ⟨t, ht⟩ => by
    apply Subtype.ext
    have : t.card = 2 := by simpa [Set.powersetCard] using ht
    exact Finset.eq_univ_of_card t (by simpa using this)

/-- **The canonical sheaf of an abelian surface is trivial**: `Ω_X` is free (Stacks 047I) of
rank `2`, so `K_X = ⋀² Ω_X ≅ 𝒪_X`. -/
theorem canonical_iso_unit (hdim : topologicalKrullDim X.left = 2) :
    Nonempty (Scheme.Modules.exteriorPower X.hom.relativeDifferentials 2 ≅
      SheafOfModules.unit X.left.ringCatSheaf) := by
  obtain ⟨I, ⟨e⟩⟩ := @GroupSchemeDifferentials.exists_free_iso_relativeDifferentials_of_field ℂ _
    X.left X.hom ‹GrpObj X›
  obtain ⟨_, hc⟩ := card_differentials_index X hdim I e
  let e' := e ≪≫ Stacks.SheafOfModules.freeIsoOfEquiv (Fintype.equivFinOfCardEq hc)
  exact ⟨Stacks.SheafOfModules.exteriorPowerFreeIsoOfIsoAnyIndex _ (Fin 2) 2
    (SheafOfModules.algebras _ X.hom.relativeDifferentials) e' ≪≫
    Stacks.SheafOfModules.freeIsoOfEquiv (Equiv.ofUnique _ PUnit) ≪≫
    Stacks.AmpleEventualGeneration.freePUnitIso X.left⟩

end AbelianPetri
