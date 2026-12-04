/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.EpsLinear
import AbelianPetri.Pareschi.PullTw
import AbelianPetri.Pareschi.ProjFormula

/-!
# `LinearEpsSplit`, with no named hypothesis left

`ProjMapMono` from the projection formula (`ProjFormula.isIso_projMap`), then
`LinearEpsModule` (`EpsLinear.linearEpsModule`) and `PullbackTwist` (`PullTw.pullbackTwist`)
give `LinearEpsSplit` through `SplitBuild.linearEpsSplit_of`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
namespace LinearSplit

open Stacks.Zeta Costr InfBN Linear SplitBuild

/-- **`ProjMapMono`, proved** (the projection map is an isomorphism for an invertible `L`). -/
theorem projMapMono : EpsLinear.ProjMapMono := fun h L _ B =>
  @IsIso.mono_of_iso _ _ _ _ _ (ProjFormula.isIso_projMap h L B)

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
variable (L) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [hN : AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

omit [GrpObj X] hN in
/-- **`LinearEpsModule`, proved.** -/
theorem linearEpsModule : LinearEpsModule L t D s :=
  EpsLinear.linearEpsModule D projMapMono s

omit [GrpObj X] hN in
/-- **`LinearEpsSplit`, proved.** -/
theorem linearEpsSplit : LinearEpsSplit L t D s :=
  linearEpsSplit_of L t D s (fun s' => PullTw.pullbackTwist t s') (linearEpsModule L t D s)

end LinearSplit
end AbelianPetri
