/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.EpsRel

/-!
# `SplitBuild.PullbackTwist`, proved

`GenTwist.pullback_tw` with the multiplier `ν⁻¹ ≫ i^*(s'·)` identified with
`uMap (normalOfLinear s')` (`EpsRel.bridge` on global sections).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance ptModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace PullTw

open Stacks.Zeta InfBN Linear SplitBuild TorPart GenTwist EpsRel

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

section Bridge

theorem h0Equiv_zeroLinearIso_inv {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) (F : C.Modules)
    (x : Γ(F, ⊤)) :
    R2.h0Equiv g F ((cohomologyOverFieldZeroLinearIso ℂ g F).inv.hom x) = x := by
  rw [R2.h0Equiv_apply]
  exact (cohomologyOverFieldZeroLinearIso ℂ g F).inv_hom_id_apply x

omit [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
theorem uMap_normalOfLinear (s' : Γ(L, ⊤)) (σ' : L.sections) (hσ' : σ'.eval (op ⊤) = s') :
    inv (nu (curveι L t)) ≫ (Scheme.Modules.pullback (curveι L t)).map (L.unitHomEquiv.symm σ') =
      uMap L t (normalOfLinear L t s') := by
  let : Linear ℂ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
    modulesLinear ℂ (Over.mk (curveOf X L t))
  apply (CurveDuality.unitHomCohomologyZeroLinearEquiv ℂ (curveOf X L t)
    (normalBundle L t)).injective
  rw [uMap, LinearEquiv.apply_symm_apply, normalOfLinear]
  apply (R2.h0Equiv (curveOf X L t) (normalBundle L t)).injective
  rw [h0Equiv_zeroLinearIso_inv]
  have key : ∀ ψ, R2.h0Equiv (curveOf X L t) (normalBundle L t)
      (CurveDuality.unitHomCohomologyZeroLinearEquiv ℂ (curveOf X L t) (normalBundle L t) ψ) =
      CurveDuality.unitHomLinearEquiv ℂ (curveOf X L t) (normalBundle L t) ψ := fun ψ => by
    unfold R2.h0Equiv CurveDuality.unitHomCohomologyZeroLinearEquiv
    exact LinearEquiv.apply_symm_apply _ _
  refine (key _).trans ?_
  refine (bridge (curveι L t) L _).trans ?_
  rw [← hσ']
  exact congrArg _ (congrArg (fun x => x.eval (op ⊤)) (L.unitHomEquiv.apply_symm_apply σ'))

end Bridge

variable [GrpObj X] [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
  [hN : AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

omit [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  [GrpObj X] [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] hN in
/-- **`PullbackTwist`, proved.** -/
theorem pullbackTwist (s' : Γ(L, ⊤)) : PullbackTwist L t s' := by
  intro σ' hσ' M
  rw [← uMap_normalOfLinear t s' σ' hσ']
  exact GenTwist.pullback_tw (curveι L t) M L _

end PullTw
end AbelianPetri
