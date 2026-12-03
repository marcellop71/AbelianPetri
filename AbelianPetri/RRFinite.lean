/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Curves
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-!
# `L(D)` is finite dimensional

`rrSpaceFinite : RRSpaceFinite`, proved. The class of `D` is represented by an invertible `L`
with a regular meromorphic section `s`, so `D = div s + div h`. `L(div s)` is the range of the
injective coordinate map out of `H⁰(C, L)` (`Stacks.Zeta.range_coordLinear`), finite
dimensional by Serre's finiteness theorem; multiplication by `h` embeds `L(D)` into
`L(div s)`.
-/

open AlgebraicGeometry CategoryTheory Stacks.Zeta

namespace AbelianPetri

theorem rrSpaceFinite : RRSpaceFinite := by
  intro C f _ _ _ _ D
  let := ffAlg f
  have : IsIntegral C := inferInstance
  set c := divisorClass f D
  set L := (Stacks.Picard.picardRepresentative C.toRingedSpace c).obj
  have hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L :=
    (Stacks.Picard.picardRepresentative C.toRingedSpace c).property
  have : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L :=
    hL.toAlgebraicGeometry
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral C L
  have hcls : divisorClass f (sectionDivisor f L s hs) = c :=
    (divisorClass_sectionDivisor f L s hs hL).trans
      (Stacks.Picard.classOf_picardRepresentative C.toRingedSpace c)
  obtain ⟨h, hh, hhD⟩ := exists_divOf_eq_of_divisorClass_eq_zero f
    (D := D - sectionDivisor f L s hs) (by rw [map_sub, hcls, sub_self])
  have hD : D = sectionDivisor f L s hs + divOf f hh := by rw [hhD]; abel
  have hcoh := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible C L
  have hH0 : FiniteDimensional ℂ (cohomologyOverField ℂ f L 0) :=
    @finiteDimensional_cohomologyOverField_of_isProper ℂ _ C f _ L hcoh 0
  have hS : FiniteDimensional ℂ (rrSpace f (sectionDivisor f L s hs)) := by
    rw [← range_coordLinear f L s hs]
    have : FiniteDimensional ℂ ((ModuleCat.restrictScalars (globalAlgebraMap f)).obj
        ((_root_.SheafOfModules.evaluation C.ringCatSheaf (Opposite.op (⊤ : C.Opens))).obj L)) :=
      (cohomologyOverFieldZeroIsoSections ℂ f L).toLinearEquiv.finiteDimensional
    exact LinearMap.finiteDimensional_range _
  rw [hD]
  let φ : rrSpace f (sectionDivisor f L s hs + divOf f hh) →ₗ[ℂ]
      rrSpace f (sectionDivisor f L s hs) :=
    (LinearMap.mulLeft ℂ h).restrict fun a ha => (mem_rrSpace_add_divOf_iff f hh a).1 ha
  exact Module.Finite.of_injective φ fun a b hab =>
    Subtype.ext (mul_left_cancel₀ hh (congrArg Subtype.val hab))

end AbelianPetri
