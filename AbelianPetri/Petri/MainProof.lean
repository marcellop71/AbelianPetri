/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import AbelianPetri.Petri.KernelMul
import AbelianPetri.Petri.Complement
import AbelianPetri.Petri.ComplementWire

/-!
# The theorem

The failure of the Petri map is cut out by minors on each Brill–Noether stratum
(`openPetriClosedOnStratum`): multiplication of sections is a matrix in kernel coordinates,
compatible with base change (`Sard.KernelMul`), and the complementary family carries the class of
`K_C - A` on every curve. With it every hypothesis of `mainTheorem_of_petriClosed` is proved.
-/

namespace AbelianPetri

/-- **Petri failure is a minor condition on each Brill–Noether stratum**, on every setting. -/
theorem openPetriClosedOnStratum : OpenPetriClosedOnStratum :=
  openPetriClosedOnStratum_of_kernelMul Sard.KernelMul.kernelMulModelHolds'

/-- **The Brill–Noether strata over `|L|`** in the relative Picard atlas, with a Poincaré family,
base-point freeness open and Petri failure closed on them, on every setting. -/
theorem openBNStratumPoincare : OpenBNStratumPoincare :=
  openBNStratumPoincare_of_petri openPetriClosedOnStratum

/-- **The theorem of the thesis** (Paris 2000), as stated in `MainTheorem`: on a complex abelian
surface with `NS(X) = ℤ c₁(L)`, `L` ample with `h⁰(L) = n ≥ 2`, no smooth curve of `|L|` carries a
`g^r_d` with `ρ < -r(r + 2)`, and on the generic curve of `|L|`, which is smooth, the Petri map is
injective for every line bundle of degree `d ≠ g - 1`. No hypothesis is left. -/
theorem mainTheorem : MainTheorem :=
  mainTheorem_of_petriClosed openPetriClosedOnStratum

/-- **The theorem of the thesis, full statement** (both clauses of part 2). -/
theorem mainTheoremFull : MainTheoremFull :=
  mainTheoremFull_of_mainTheorem mainTheorem

end AbelianPetri
