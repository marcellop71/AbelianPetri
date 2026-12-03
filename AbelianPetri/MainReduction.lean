/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.BPFOpen

/-!
# The theorem from the open points left

Prop 1.8 (`OpenPareschi18Split`) reduces to its vanishing clauses for the normal sections of
translations: their independence modulo `H⁰(L)|_C` is proved from `T₀K(L) = 0`
(`openTangentKernelZeroPic`) and the two-parameter decomposition (`TPD.twoParamDecomp`). The
Brill–Noether strata (`OpenBNStratumPoincare`) reduce to Petri failure being a minor condition on
them: the Picard atlas, `h⁰` on fibres and base-point freeness being open are proved.
-/

open AlgebraicGeometry CategoryTheory

namespace AbelianPetri

/-- **Prop 1.8, vanishing clauses** (named, true): for the normal sections of translations
`nTrans`, the vanishing of Pareschi's Prop 1.8 on every setting. -/
def OpenPareschi18Vanishing : Prop :=
  OnEverySetting fun X _ _ L _ n => InfBN.Pareschi18Vanishing X L n (InfBN.nTrans L)

/-- **`OpenPareschi18Split` from its vanishing clauses alone.** -/
theorem openPareschi18Split_of_vanishing (hV : OpenPareschi18Vanishing) : OpenPareschi18Split :=
  openPareschi18Split_of_decomp fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hV X hdim L hamp n hn hh0 hNS, InfBN.TPD.twoParamDecomp L,
      openTangentKernelZeroPic X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenBNStratumPoincare` from Petri failure being a minor condition alone.** -/
theorem openBNStratumPoincare_of_petri (hP : OpenPetriClosedOnStratum) : OpenBNStratumPoincare :=
  openBNStratumPoincare_of_split openBPFOpenOnStratum hP

/-- The theorem conditional on 3 open points, `BNStratumPoincare` among them. -/
theorem mainTheorem_of_openPoints_strata (hred : OpenKLStalkReduced) (hS : OpenBNStratumPoincare)
    (hV : OpenPareschi18Vanishing) : MainTheorem :=
  mainTheorem_of_openPoints_split hred hS (openPareschi18Split_of_vanishing hV)

/-- **The thesis's theorem, conditional on the 3 open points left.** -/
theorem mainTheorem_of_openPoints (hred : OpenKLStalkReduced) (hP : OpenPetriClosedOnStratum)
    (hV : OpenPareschi18Vanishing) : MainTheorem :=
  mainTheorem_of_openPoints_strata hred (openBNStratumPoincare_of_petri hP) hV

/-- **The full statement** (both clauses of part 2), on the same 3 open points. -/
theorem mainTheoremFull_of_openPoints (hred : OpenKLStalkReduced) (hP : OpenPetriClosedOnStratum)
    (hV : OpenPareschi18Vanishing) : MainTheoremFull :=
  mainTheoremFull_of_mainTheorem (mainTheorem_of_openPoints hred hP hV)

end AbelianPetri
