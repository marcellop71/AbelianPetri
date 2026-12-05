/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyMain
import AbelianPetri.Rigidity.FormsInversion

/-!
# The regular forms are invariant: hypothesis (F)

## What is proved

* `formsInvariant`: hypothesis (F) `FormsInvariant X L` of `AssemblyRigidity.lean` on an abelian
  surface. The basis is the regular frame of `exists_regular_basis`; it is regular at every point
  because the range of `Ω[𝒪_{X,x}⁄ℂ] → Ω[K⁄ℂ]` is an `𝒪_{X,x}`-submodule containing the `d g`;
  translations fix it (`IsRegularFrame.push_transAut`) and the reflections `t_k ι` negate it
  (`IsRegularFrame.push_transAut_mul_invAut`).
* `rigidity_of_spreadingOut`: `AssemblyMain.rigidity` without (F): rigidity (R) on an abelian
  surface with `NS = ℤ[L]` from (F) ⟹ (D), (Z) and (E).

## What is not proved

(F) ⟹ (D) (spreading out), (Z) `CountableZeroCurves`, (E) `DualCurveDetermined`. For the count
without (E) see `AssemblyCount.lean`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace

open scoped KaehlerDifferential

namespace AbelianPetri.Rigidity

open DegreeGMinusOne IncidenceAction CountSplit

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

attribute [local instance] functionFieldAlgebra

variable (X L) in
/-- **(F) holds on an abelian surface**: the regular frame of `exists_regular_basis` is regular
at every point, fixed by the translations and negated by the reflections `t_k ι`. -/
theorem formsInvariant (hdim : topologicalKrullDim X.left = 2) : FormsInvariant X L := by
  obtain ⟨b, hb⟩ := exists_regular_basis X hdim
  have hb' : IsRegularFrame X b := hb
  refine ⟨b, fun i x ↦ ?_, ?_⟩
  · let := stalkAlgebra X x
    have := isScalarTower_stalk X x
    have h1 : b i ∈ Submodule.span (X.left.presheaf.stalk x) (Set.range b) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [hb' x] at h1
    refine (Submodule.span_le (p := LinearMap.range (KaehlerDifferential.map ℂ ℂ
      (X.left.presheaf.stalk x) X.left.functionField))).2 ?_ h1
    rintro _ ⟨g, rfl⟩
    exact ⟨KaehlerDifferential.D ℂ _ g, KaehlerDifferential.map_D _ _ _ _ g⟩
  · rintro σ ⟨f, ⟨k, -, rfl | rfl⟩, hdom, rfl⟩ T hsmul hd
    · exact Or.inl fun i ↦ hb'.push_transAut k ⟨hsmul, hd⟩ i
    · exact Or.inr fun i ↦ hb'.push_transAut_mul_invAut k ⟨hsmul, hd⟩ i

/-- **Rigidity (R) from (F) ⟹ (D), (Z), (E)**, on an abelian surface with `NS = ℤ[L]`: (F) is
`formsInvariant`. -/
theorem rigidity_of_spreadingOut (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hS : FormsInvariant X L → FormsDescend X L)
    (hZ : CountableZeroCurves X) (hE : DualCurveDetermined X L n) : Rigidity X L n :=
  rigidity hdim hamp hn hh0 hNS (formsInvariant X L hdim) hS hZ hE

end AbelianPetri.Rigidity
