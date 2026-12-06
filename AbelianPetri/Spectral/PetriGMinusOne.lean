/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5ZeroPencil
import AbelianPetri.Spectral.ReconstructM5ZeroPt
import AbelianPetri.Spectral.ReconstructM5ZeroTwist
import AbelianPetri.Spectral.ReconstructM5ZeroPull
import AbelianPetri.Spectral.ReconstructM5ZeroBeta

/-!
# Petri for pencils in degree `g - 1`

The six inputs of `m5ZeroAt_of_inputs` are proved: `ptPull`, `pullTwist`, `pullFold`,
`pullComp`, `pencilConst`, `matTwist`. Hence, for the generic curve of `|L|`, the Petri
condition for pencils holds in every degree, `g - 1` included.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Reconstruct

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open SpectralTypesAssembly FibreMatrix FibreLine

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- **Petri for pencils, every degree, `g - 1` included**: for the generic `t` in `|L|`, the
curve is smooth of genus `n + 1` and satisfies the Petri condition for pencils in every
degree. -/
theorem petri_pencils_degree_gMinusOne :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_pencils_degree_gMinusOne_of_m5ZeroInputs hdim hamp hn hh0 hNS ptPull
    (pullTwist X) pullFold pullComp (pencilConst X) (matTwist X)

end AbelianPetri.Spectral.Reconstruct
