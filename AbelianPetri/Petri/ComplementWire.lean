/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import AbelianPetri.Petri.PetriGeneral
import AbelianPetri.Petri.Complement

/-! Wiring of `Complement.lean` into `PetriGeneral.lean`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

/-- `Sard.ComplementFamily`, for invertible `L` (proved). -/
theorem Sard.complementFamily {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}
    [Stacks.Ample.IsInvertibleModule X.left L] : Sard.ComplementFamily X L n :=
  Sard.complementFamily_holds

/-- **`OpenComplementFamily`** (proved). -/
theorem openComplementFamily : OpenComplementFamily :=
  fun X _ _ _ L _ _ n _ _ _ => Sard.complementFamily

/-- **`PetriClosedOnStratum` on every setting from the general kernel model of multiplication alone** (proved). -/
theorem openPetriClosedOnStratum_of_kernelMul (hK : Sard.KernelMulModelHolds) :
    OpenPetriClosedOnStratum :=
  openPetriClosedOnStratum_of_general hK openComplementFamily


end AbelianPetri
