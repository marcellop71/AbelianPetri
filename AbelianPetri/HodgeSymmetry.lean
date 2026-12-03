/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.StructureChi
import AbelianPetri.LMGenerationProof
import MMP.AlgebraicGeometry.Analytic.DegreeOneHodgeDecomposition

/-!
# `h¹(𝒪_X) ≥ h⁰(Ω¹_X)` for a smooth projective surface, hence `H1StructureTwo`

The lower half of Hodge symmetry in degree one. MMP proves (privately, in
`MMP.AlgebraicGeometry.Analytic.DegreeOneHodgeDecomposition`) that the de Rham classes of
holomorphic one-forms span a subspace `W ⊆ H¹(X^an; ℂ)` with `h⁰(Ω¹) ≤ dim W` and
`W ∩ \overline{W} = 0`. As conjugation is a real-linear injection, `dim \overline W = dim W`,
so `2 h⁰(Ω¹) ≤ b₁ = h⁰(Ω¹) + h¹(𝒪)` (`finrank_differentials_le_finrank_unit_one_of_surface`).

On the abelian surface `h⁰(Ω¹_X) = 2`, so `h¹(𝒪_X) ≥ 2` (`h1StructureTwo`), `h¹(𝒪_X) = 2` and
`χ(𝒪_X) = 0` (`chiStructureZero`). `SurfaceBackground40` and `mainTheorem_of_40`: the theorem
from the 12 named statements left.

The MMP lemmas used are `private`; they are reached with `open private` and full names, so a
renaming in MMP breaks this file (not its soundness).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open private MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.finrank_cohomologyOverField_zero_le_finrank_span_isDR
  MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.eq_zero_of_isDR_of_eq_conjH
  MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.isDR_zero
  MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.mapCoeff_star_star
  MMP.Fourfold.Polarization.IsDR.sub MMP.Fourfold.Polarization.IsDR.smul
  from MMP.AlgebraicGeometry.Analytic.DegreeOneHodgeDecomposition

namespace AbelianPetri

open MMP.Analytic MMP.Fourfold.Polarization
  MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof

/-- **Hodge symmetry in degree one, lower half**: on a smooth projective surface over `ℂ`,
`h⁰(Ω¹_X) ≤ h¹(𝒪_X)`. -/
theorem finrank_differentials_le_finrank_unit_one_of_surface
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProjectiveVariety ℂ (X ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of ℂ))] :
    Module.finrank ℂ (cohomologyOverField ℂ (X ↘ Spec (.of ℂ))
        (Scheme.Hom.relativeDifferentials (X ↘ Spec (.of ℂ))) 0) ≤
      Module.finrank ℂ (cohomologyOverField ℂ (X ↘ Spec (.of ℂ))
        (SheafOfModules.unit X.ringCatSheaf) 1) := by
  have hn : (2 = 1 ∨ 2 = 2) := Or.inr rfl
  have : Smooth (X ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 2 _
  have := finiteDimensional_analyticSingularCohomology (X := X) ℂ 1
  have hb := SurfaceHodge.finrank_analyticSingularCohomology_one_eq (X ↘ Spec (.of ℂ))
  have e2 := MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.finrank_cohomologyOverField_zero_le_finrank_span_isDR (X := X) hn
  -- the holomorphic classes
  let W : Submodule ℂ (analyticSingularCohomology ℂ (X ↘ Spec (.of ℂ)) 1) :=
    { carrier := {a | ∃ ω, IsDR X ω a}
      add_mem' := by
        rintro a b ⟨ω, hω⟩ ⟨η, hη⟩
        exact ⟨ω - (0 - η), by simpa using hω.sub ((MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.isDR_zero (V := X)).sub hη)⟩
      zero_mem' := ⟨0, MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.isDR_zero⟩
      smul_mem' := by
        rintro c a ⟨ω, hω⟩
        exact ⟨_, hω.smul c⟩ }
  -- the antiholomorphic classes
  let W' : Submodule ℂ (analyticSingularCohomology ℂ (X ↘ Spec (.of ℂ)) 1) :=
    { carrier := {a | ∃ b ∈ W, a = conjH X b}
      add_mem' := by
        rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
        exact ⟨b + b', W.add_mem hb hb', (map_add _ _ _).symm⟩
      zero_mem' := ⟨0, W.zero_mem, (map_zero _).symm⟩
      smul_mem' := by
        rintro c _ ⟨b, hb, rfl⟩
        refine ⟨starRingEnd ℂ c • b, W.smul_mem _ hb, ?_⟩
        rw [map_smulₛₗ, Complex.conj_conj] }
  have hspan : Submodule.span ℂ {α | ∃ ω, IsDR X ω α} = W := Submodule.span_eq W
  rw [hspan] at e2
  have hinf : W ⊓ W' = ⊥ := by
    rw [eq_bot_iff]
    rintro a ⟨⟨ω, hω⟩, ⟨b, ⟨η, hη⟩, hab⟩⟩
    exact MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.eq_zero_of_isDR_of_eq_conjH hn hω hη hab
  have hle : Module.finrank ℂ W ≤ Module.finrank ℂ W' := by
    let c : W →ₗ[ℝ] W' :=
      { toFun := fun b ↦ ⟨conjH X b, b, b.2, rfl⟩
        map_add' := fun b b' ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun r b ↦ Subtype.ext (by
          change conjH X ((r : ℂ) • (b : analyticSingularCohomology ℂ (X ↘ Spec (.of ℂ)) 1)) =
            (r : ℂ) • conjH X b
          rw [map_smulₛₗ, Complex.conj_ofReal]) }
    have hc : Function.Injective c := fun b b' h ↦ by
      have h' := congrArg (fun x : W' ↦ conjH X (x : analyticSingularCohomology ℂ _ 1)) h
      simp only [c, LinearMap.coe_mk, AddHom.coe_mk, MMP.FourfoldProofs.MmpConductorSurfaceH1PolarizationProof.mapCoeff_star_star] at h'
      exact Subtype.ext h'
    have := LinearMap.finrank_le_finrank_of_injective hc
    rw [finrank_real_of_complex, finrank_real_of_complex] at this
    omega
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W W'
  rw [hinf, finrank_bot] at h1
  have h2 := Submodule.finrank_le (W ⊔ W')
  omega

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`h¹(𝒪_X) ≥ 2`** on an abelian surface: `H1StructureTwo`. -/
theorem h1StructureTwo (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) : H1StructureTwo X := by
  let _ : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  have : IsProjectiveVariety ℂ (X.left ↘ Spec (.of ℂ)) := isProjectiveVariety X L hamp
  have : SmoothOfRelativeDimension 2 (X.left ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_two X hdim
  have h := finrank_differentials_le_finrank_unit_one_of_surface (X := X.left)
  have h0 := h0_differentials X hdim
  unfold H1StructureTwo hi
  exact h0 ▸ h

/-- **`χ(𝒪_X) = 0`** on an abelian surface: `ChiStructureZero`. -/
theorem chiStructureZero (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) : ChiStructureZero X :=
  (chiStructureZero_iff X hdim L hamp).2 (h1StructureTwo X hdim L hamp)

/-- **`h¹(𝒪_X) = 2`** on an abelian surface. -/
theorem hi_unit_one_eq_two (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) : hi X (structureModule X.left) 1 = 2 :=
  le_antisymm (hi_unit_one_le_two X hdim L hamp) (h1StructureTwo X hdim L hamp)

/-- The 12 named statements left once `LMGeneration` and `ChiStructureZero` are proved. -/
def SurfaceBackground40 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧ FlatInTrivial X L ∧
    LMStableE X L n ∧ ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧
    Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from 12 named statements**: `mainTheorem_of_39` with
`ChiStructureZero` proved (`chiStructureZero`). -/
theorem mainTheorem_of_40
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground40 X L n) :
    MainTheorem :=
  mainTheorem_of_39 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hF, hE, hImg, hM, hcan, h314, hext, h315, hcount, h1⟩ :=
      hX X hdim L hamp n hn hh0 hNS
    exact ⟨hdiv, hBog, hF, chiStructureZero X hdim L hamp, hE, hImg, hM, hcan, h314, hext,
      h315, hcount, h1⟩

end AbelianPetri
