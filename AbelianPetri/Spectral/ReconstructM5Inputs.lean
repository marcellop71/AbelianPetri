/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Translate
import AbelianPetri.Spectral.ReconstructM5TwistFibre
import AbelianPetri.Spectral.ReconstructM5LineMatrix

/-!
# M5: what is left

`ReconstructM5Plan.m5At_of_inputs` with the inputs proved in `ReconstructM5Translate` ((2a),
(3a), (3b)), `ReconstructM5TwistFibre` ((3c)) and `ReconstructM5LineMatrix` ((3d)) discharged.

## Proved here

* `m5At_of_twistInvertible`: `SpectralTypesAssembly.M5At X L n x` from (2b)
  `TwistInvertible X` and (4) + (5) `M5NormalisationAt X L n x`.
* `splitThinPoint_of_twistInvertible`: `SplitThinPoint X L n` from the same at every
  non-rational point.

## Not proved here

`TwistInvertible X` and `M5NormalisationAt X L n x`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open SpectralTypesAssembly DegreeGMinusOne IncidenceRational Rigidity

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- **M5 at `x`, up to (2b) and (4) + (5).** -/
theorem m5At_of_twistInvertible (hTwI : TwistInvertible X) (x : X.left)
    (hNorm : M5NormalisationAt X L n x) : M5At X L n x :=
  m5At_of_inputs hdim hamp hn hh0 hNS (translateInvertible X) hTwI (translateFibre X)
    (picZeroTranslate X) (twistFibre X) lineMatrixRankOne x hNorm

/-- **`SplitThinPoint`, up to (2b) and (4) + (5)** at every non-rational point. -/
theorem splitThinPoint_of_twistInvertible (hTwI : TwistInvertible X)
    (hNorm : ∀ x : X.left, IsNonRationalPoint X x → M5NormalisationAt X L n x) :
    SplitThinPoint X L n :=
  splitThinPoint_of_m5At hdim hamp hn hh0 hNS fun x hx =>
    m5At_of_twistInvertible hdim hamp hn hh0 hNS hTwI x (hNorm x hx)

end AbelianPetri.Spectral.Reconstruct
