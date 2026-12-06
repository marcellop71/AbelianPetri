/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NormaliseG1B1
import AbelianPetri.Spectral.NormaliseG1Closed

/-!
# G1 at a point, assembled

The types at a point `x` (`NormalisationTypes X L n x (refZ X L n x)`), with no hypothesis beyond
the standing ones: input (1) of `G1Remaining` is `isPlaneClosed_coincidence`
(`NormaliseG1Closed.lean`), input (2) is `infinite_dualCurve_inter` (`NormaliseG1B1.lean`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Normalise

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ}
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- **G1 at every point, unconditionally**: every pencil over `x` has a normalised `φ′` of one
of finitely many types fixed from `x` alone, with normal forms of that order. -/
theorem normalisationTypes_refZ (x : X.left) : NormalisationTypes X L n x (refZ X L n x) :=
  normalisationTypes_of_isPlaneClosed hdim hamp hn hh0 hNS fun P P' =>
    isPlaneClosed_coincidence hdim hamp hn hh0 hNS P P'

end AbelianPetri.Spectral.Normalise
