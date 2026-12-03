/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.TwistTrans
import AbelianPetri.Pareschi.DualNat
import AbelianPetri.MainReduction

/-!
# The vanishing clauses of Prop 1.8 (`OpenPareschi18Vanishing`), proved

`Linear.pareschi18Vanishing_of` from:

* `KerTor.kerRestrictClass` (Lemma 1.6);
* `InfBN.normalIsCanonical`;
* `Linear.LiftsAll`, per curve, with `DualNat.nuCup`:
  - the linear clause: `LinearSplit.linearEpsSplit`, then `SplitBuild.linearCover_of_epsSplit`,
    then `LinLift.linearLift_of_cover`;
  - the translation clause: `TwistProof.translationTwist` (`TransEps.TranslationTwist`), then
    `TransEps.translationEpsSplit_of`, `SplitBuild.translationCover_of_epsSplit` and
    `LinLift.translationLift_of_cover`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri

open Stacks.Zeta InfBN

/-- **The vanishing clauses of Prop 1.8**, for the translation map `nTrans`. -/
theorem openPareschi18Vanishing : OpenPareschi18Vanishing := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  have hl : Linear.LiftsAll X L (nTrans L) := by
    intro t _ _ _ _ _ D K s _ hs
    have ht : t ≠ 0 := ne_zero_of_isCurve X L hdim t
    refine ⟨DualNat.nuCup L t, ?_, ?_⟩
    · exact LinLift.linearLift_of_cover L t D K s
        (SplitBuild.linearCover_of_epsSplit L t D K s hs (LinearSplit.linearEpsSplit L t D s))
    · exact LinLift.translationLift_of_cover L t D K s _
        (SplitBuild.translationCover_of_epsSplit L t D K s hs ht _
          (TransEps.translationEpsSplit_of L t D s
            (fun ξ => TwistProof.translationTwist L t D ξ)))
  exact Linear.pareschi18Vanishing_of hdim hamp n hh0 (KerTor.kerRestrictClass hdim L)
    (normalIsCanonical X L hdim) (nTrans L) hl n

/-- **The thesis's theorem, conditional on the 2 open points left.** -/
theorem mainTheorem_of_openPoints (h1 : OpenDualPointOfNonReduced)
    (hP : OpenPetriClosedOnStratum) : MainTheorem :=
  mainTheorem_of_openPoints_dualPetriVan h1 hP openPareschi18Vanishing

/-- **The full statement** (both clauses of part 2), on the same 2 open points. -/
theorem mainTheoremFull_of_openPoints (h1 : OpenDualPointOfNonReduced)
    (hP : OpenPetriClosedOnStratum) : MainTheoremFull :=
  mainTheoremFull_of_mainTheorem (mainTheorem_of_openPoints h1 hP)

/-- **Pareschi's Prop 1.8**, both halves, on every setting. -/
theorem openPareschi18Split : OpenPareschi18Split :=
  openPareschi18Split_of_vanishing openPareschi18Vanishing

end AbelianPetri
