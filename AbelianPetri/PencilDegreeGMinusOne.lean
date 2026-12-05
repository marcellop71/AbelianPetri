/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.HomLocus
import AbelianPetri.DualCurveInfinite

/-!
# Pencils in degree `g - 1`: one hypothesis left

`petri_pencils_degree_gMinusOne_of_count`: on an abelian surface with `NS = ℤ[L]`, the generic
curve of `|L|` satisfies the Petri condition for pencils in every degree, provided

* (G′) `IncidenceRational.GlobalNoRationalQuotient`: outside countably many hypersurfaces of
  the linear system, no closed curve of `X × 𝔸¹` is a `RationalQuotientDatum` for a
  base-point-free pencil of degree `g - 1`.

Everything else is proved in the repository: a second homomorphism `E → Q` produces such a
datum (`IncidenceRational`), the dual curve is infinite (`DualCurveInfinite`, formerly
hypothesis (G0)), and the passage from "outside countably many hypersurfaces" to "generic"
needs no constructibility (`HomLocus`, formerly hypothesis (C)).

## Not proved

(G′) itself. It is the count of the note `paper/degree-g-1.pdf` (Theorem `thm:T2`): a datum
forces the dual curve to be symmetric with rational quotient; such curves are countable because
a Kummer surface is not uniruled; and for each of them the pairs (curve, pencil) with that dual
curve have dimension less than that of the linear system (Fourier–Mukai transform, compactified
Jacobians). None of these three inputs is in the libraries this project depends on.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri.PencilDegreeGMinusOne

open InfBN DegreeGMinusOne PencilChiZero

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Pencils in degree `g - 1` from the count alone.** -/
theorem petri_pencils_degree_gMinusOne_of_count
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hG' : IncidenceRational.GlobalNoRationalQuotient X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  HomLocus.petri_pencils_degree_gMinusOne_of_noRationalQuotient hdim hamp n hn hh0 hNS
    (DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS) hG'

end AbelianPetri.PencilDegreeGMinusOne
