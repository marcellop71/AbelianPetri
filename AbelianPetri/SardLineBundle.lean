/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.BaseLocusCount
import StacksFrontier.AlgebraicGeometry.GradedAlgebraTwist.Basic

/-!
# `H⁰(C, 𝒪_C(D)) ≃ L(D)`, compatibly with products of sections

Standalone (imports only the project).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Zeta
open scoped TensorProduct

universe u

set_option linter.unusedSectionVars false

namespace AbelianPetri
namespace Sard.RR

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (g : C ⟶ Spec (.of Ω))
  [IsProper g] [Smooth g] [IsCurve Ω g] [IsLocallyNoetherian C]

section Section

variable (L : C.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L]
  (s : MeromorphicSection C.sheaf L) (hs : IsRegularMeromorphicSection C.sheaf L s)
  {f : C.functionField} (hf : f ≠ 0)

/-- The coordinate against the frame `f • v` (`v` the generic value of `s`):
`t ↦ f⁻¹ ρ(t)`. -/
noncomputable def shiftedCoord :
    letI := ffAlg g
    (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
        ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj L) →ₗ[Ω]
      C.functionField :=
  letI := ffAlg g
  LinearMap.mulLeft Ω f⁻¹ ∘ₗ coordLinear g L s hs

include hf in
theorem shiftedCoord_injective : Function.Injective (shiftedCoord g L s hs (f := f)) := by
  intro a b h
  apply coordLinear_injective g L s hs
  have h' : f⁻¹ * coordLinear g L s hs a = f⁻¹ * coordLinear g L s hs b := h
  exact mul_left_cancel₀ (inv_ne_zero hf) h'

theorem range_shiftedCoord :
    letI := ffAlg g
    LinearMap.range (shiftedCoord g L s hs (f := f)) =
      rrSpace g (sectionDivisor g L s hs + divOf g hf) := by
  let := ffAlg g
  ext a
  rw [mem_rrSpace_add_divOf_iff g hf, ← range_coordLinear]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change coordLinear g L s hs t = f * (f⁻¹ * coordLinear g L s hs t)
    rw [mul_inv_cancel_left₀ hf]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change f⁻¹ * coordLinear g L s hs t = a
    rw [ht, inv_mul_cancel_left₀ hf]

/-- **`H⁰(C, L) ≃ L(div s + div f)`**, by the coordinate against `f • v`. -/
noncomputable def sectionsEquivRR :
    letI := ffAlg g
    (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
        ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj L) ≃ₗ[Ω]
      rrSpace g (sectionDivisor g L s hs + divOf g hf) :=
  letI := ffAlg g
  (LinearEquiv.ofInjective _ (shiftedCoord_injective g L s hs hf)).trans
    (LinearEquiv.ofEq _ _ (range_shiftedCoord g L s hs hf))

theorem sectionsEquivRR_apply (t) :
    letI := ffAlg g
    (sectionsEquivRR g L s hs hf t : C.functionField) = f⁻¹ * genericCoord C L s hs t := rfl
end Section

section Divisor

/-- `𝒪_C(D)`: the chosen invertible module of class `[D]`. -/
noncomputable abbrev rep (D : ClosedPoint C →₀ ℤ) : C.Modules :=
  (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).obj

instance rep_isInvertible (D : ClosedPoint C →₀ ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (rep g D) :=
  (Stacks.Picard.picardRepresentative C.toRingedSpace
      (divisorClass g D)).property.toAlgebraicGeometry

/-- A frame of `𝒪_C(D)`: a regular meromorphic section `s` and `f ≠ 0` with
`div s + div f = D`. -/
theorem exists_frame (D : ClosedPoint C →₀ ℤ) :
    ∃ (s : MeromorphicSection C.sheaf (rep g D)) (hs : IsRegularMeromorphicSection C.sheaf _ s)
      (f : C.functionField) (hf : f ≠ 0), sectionDivisor g (rep g D) s hs + divOf g hf = D := by
  have hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property (rep g D) :=
    (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).property
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral C (rep g D)
  have hcls : divisorClass g (sectionDivisor g (rep g D) s hs) = divisorClass g D :=
    (divisorClass_sectionDivisor g (rep g D) s hs hL).trans
      (Stacks.Picard.classOf_picardRepresentative C.toRingedSpace _)
  obtain ⟨f, hf, hfD⟩ := exists_divOf_eq_of_divisorClass_eq_zero g
    (D := D - sectionDivisor g (rep g D) s hs) (by rw [map_sub, hcls, sub_self])
  exact ⟨s, hs, f, hf, by rw [hfD]; abel⟩

/-- **`H⁰(C, 𝒪_C(D)) ≃ L(D)`.** -/
theorem nonempty_h0_equiv_rrSpace (D : ClosedPoint C →₀ ℤ) :
    letI := ffAlg g
    Nonempty (cohomologyOverField Ω g (rep g D) 0 ≃ₗ[Ω] rrSpace g D) := by
  let := ffAlg g
  obtain ⟨s, hs, f, hf, hD⟩ := exists_frame g D
  exact ⟨(cohomologyOverFieldZeroIsoSections Ω g (rep g D)).toLinearEquiv.trans
    ((sectionsEquivRR g (rep g D) s hs hf).trans (LinearEquiv.ofEq _ _ (by rw [hD])))⟩

end Divisor
end Sard.RR

namespace Sard

/-- **`LineBundleH0`, proved** (`lineBundle L t D` is `rep (curveOf X L t) D`). -/
theorem lineBundleH0 (X : Over (Spec (.of ℂ))) (L : X.left.Modules) : LineBundleH0 X L := by
  intro t _ _ _ _ D
  obtain ⟨e⟩ := RR.nonempty_h0_equiv_rrSpace (curveOf X L t) D
  exact e.finrank_eq

end Sard
end AbelianPetri
