/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyCount
import AbelianPetri.Rigidity.SpreadCharts
import AbelianPetri.Rigidity.ZeroCurves

/-!
# Pencils of degree `g - 1` from the count over a fixed curve

The rigidity half of the argument is proved: the two regular 1-forms of the abelian surface are
invariant up to sign (`formsInvariant`), they descend to a countable field
(`formsDescend_of_formsInvariant`), and a rational function vanishes at finitely many
non-closed points (`countableZeroCurves`). So the generic points of the curves that carry a
rational quotient datum are countably many, and one hypothesis is left.

## Proved here

* `petri_pencils_degree_gMinusOne_of_fixedCurveCount`: on an abelian surface with
  `NS = ℤ[L]`, the generic curve of `|L|` satisfies the Petri condition for pencils in every
  degree, provided `SplitThinPoint` holds.

## Not proved

`SplitThinPoint X L n`: for every non-closed point `x` of `X`, outside countably many
hypersurfaces of `|L|` every base-point-free pencil of degree `n` on a smooth `C_t` that has a
rational quotient datum over `x` has `hom(E, Q) = 1`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open Stacks.Zeta

namespace AbelianPetri.Rigidity

open PencilFamily DegreeGMinusOne IncidenceRational IncidenceScheme IncidenceAction
open PencilChiZero CountSplit InfBN
open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}

/-- **Pencils in degree `g - 1` from the count over a fixed curve.** On an abelian surface with
`NS = ℤ[L]`, the generic curve of `|L|` satisfies the Petri condition for pencils in every
degree, provided that for every non-closed point `x` of the surface, outside countably many
hypersurfaces of `|L|`, every pencil with a rational quotient datum over `x` has
`hom(E, Q) = 1`. -/
theorem petri_pencils_degree_gMinusOne_of_fixedCurveCount
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hJ : SplitThinPoint X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_pencils_degree_gMinusOne_of_splitThinPoint hdim hamp hn hh0 hNS
    (formsDescend_of_formsInvariant hdim hamp hn hh0 hNS (formsInvariant X L hdim))
    (countableZeroCurves X hdim) hJ

end AbelianPetri.Rigidity
