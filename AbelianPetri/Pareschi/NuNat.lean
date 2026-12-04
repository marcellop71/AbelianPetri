/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Linear

/-!
# `NuCup` from the naturality of Serre duality

`CurveDuality.dualizingModuleHomLinearEquiv` (Stacks, `Curves/SerreDuality/Duality.lean`) is a
chain of nine isomorphisms; Stacks proves no naturality for it. `DualizingNatural` names the one
needed: `D_F(g ≫ φ) = D_G(φ) ∘ H¹(g)` (Stacks 0BS2 (5) is natural in `ℱ`). From it, `NuCup`:
`ν(u)(η) = D_𝒪(ũ ≫ α)(η) = D_N(α)(H¹(ũ) η)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace AbelianPetri
namespace NuNat

open Stacks.Zeta Stacks.Duality InfBN Linear AlgebraicGeometry.CurveDuality

/-- **Named (Stacks level): duality on a proper curve is natural in the module**,
`D_F(g ≫ φ) = D_G(φ) ∘ H¹(g)` for `g : F ⟶ G` between quasi-coherent modules. -/
def DualizingNatural (k : Type) [Field k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) [IsProper f]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (hpush : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
      ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (hdim : topologicalKrullDim Y = 1) : Prop :=
  letI : Linear k Y.Modules := modulesLinear k (Over.mk f)
  ∀ (F G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] (g : F ⟶ G)
    (φ : G ⟶ relativeDualizingModule f hpush
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k))))
    (η : cohomologyOverField k f F 1),
    dualizingModuleHomLinearEquiv k f hpush F hdim (g ≫ φ) η =
      dualizingModuleHomLinearEquiv k f hpush G hdim φ ((cohomologyOverFieldMap k f g 1).hom η)

/-- `H⁰(M) ≃ Hom(𝒪, M)` is natural. -/
theorem unitHom_symm_naturality {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) {M N : Y.Modules}
    (α : M ⟶ N) (u : cohomologyOverField ℂ f M 0) :
    letI : Linear ℂ Y.Modules := modulesLinear ℂ (Over.mk f)
    (unitHomCohomologyZeroLinearEquiv ℂ f N).symm ((cohomologyOverFieldMap ℂ f α 0).hom u) =
      (unitHomCohomologyZeroLinearEquiv ℂ f M).symm u ≫ α := by
  let : Linear ℂ Y.Modules := modulesLinear ℂ (Over.mk f)
  obtain ⟨φ, rfl⟩ := (unitHomCohomologyZeroLinearEquiv ℂ f M).surjective u
  rw [LinearEquiv.symm_apply_apply]
  apply (unitHomCohomologyZeroLinearEquiv ℂ f N).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (R2.h0Equiv f N).injective
  rw [R2.h0Equiv_naturality]
  have key : ∀ {P : Y.Modules} (ψ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ P),
      R2.h0Equiv f P (unitHomCohomologyZeroLinearEquiv ℂ f P ψ) =
        unitHomLinearEquiv ℂ f P ψ := by
    intro P ψ
    unfold R2.h0Equiv unitHomCohomologyZeroLinearEquiv
    exact LinearEquiv.apply_symm_apply _ _
  rw [key, key]
  rfl

section Curve

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- `DualizingNatural` on `C = C_t`, with the instances `serreC` uses. -/
def CurveDualizingNatural : Prop :=
  letI : CompactSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (curveOf X L t)
  letI : QuasiSeparatedSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (curveOf X L t)
  DualizingNatural ℂ (curveOf X L t)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (curveOf X L t))
    (IsCurve.topologicalKrullDim_eq_one (f := curveOf X L t))

omit [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- **`NuCup` from the naturality of duality.** -/
theorem nuCup_of (hN : (normalBundle L t).IsQuasicoherent) (h : CurveDualizingNatural L t) :
    NuCup L t := by
  let : CompactSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (curveOf X L t)
  let : QuasiSeparatedSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (curveOf X L t)
  let : Linear ℂ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
    modulesLinear ℂ (Over.mk (curveOf X L t))
  intro α u η hη
  have hpush := isQuasicoherent_homology_derivedPushforward_of_qcqs (curveOf X L t)
  have hdim := IsCurve.topologicalKrullDim_eq_one (f := curveOf X L t)
  have e1 : nu L t α u η = dualizingModuleHomLinearEquiv ℂ (curveOf X L t) hpush
      (_root_.SheafOfModules.unit _) hdim
      ((unitHomCohomologyZeroLinearEquiv ℂ (curveOf X L t) _).symm
        ((cohomologyOverFieldIso ℂ (curveOf X L t) α 0).hom u))
      ((structureSheafCohomologyIsoCohomologyOverField ℂ (curveOf X L t) 1).toLinearEquiv
        ((structureSheafCohomologyIsoCohomologyOverField ℂ (curveOf X L t) 1).toLinearEquiv.symm
          η)) := rfl
  rw [e1, LinearEquiv.apply_symm_apply, cohomologyOverFieldIso_hom]
  have hn := unitHom_symm_naturality (curveOf X L t) α.hom u
  erw [hn]
  have hq : (normalBundle L t).IsQuasicoherent := hN
  have h' := h (_root_.SheafOfModules.unit _) (normalBundle L t) (uMap L t u) α.hom η
  refine h'.trans ?_
  rw [hη, map_zero]

omit [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- The same, with `N` invertible (the setting of `linearVanishing_of`). -/
theorem nuCup_of_invertible
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (normalBundle L t)]
    (h : CurveDualizingNatural L t) : NuCup L t :=
  nuCup_of L t (Stacks.Picard.isQuasicoherent_of_isInvertible _
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ ‹_›)) h

end Curve

end NuNat
end AbelianPetri
