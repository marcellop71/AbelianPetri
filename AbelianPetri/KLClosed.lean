/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardH0Proof

/-!
# `K(L)` is closed

`K(L)` is cut out by the support of `R² pr₁_* M`: `⊇` is `mumfordRTwoSuppSuper`, `⊆` is
`mem_kernelSet_of_mem_supp` with `mumfordBaseChange`. The support of a coherent module is closed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.KLBaseChange

open KLVanish
open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2)
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- **`K(L)` is closed** (`KL.KLClosed`, body unfolded): `Z = supp R² pr₁_* M`. -/
theorem klClosed :
    ∃ Z : Set X.left, IsClosed Z ∧ ∀ a, a ∈ KL.kernelSet X L ↔ KLVanish.pointOf X a ∈ Z := by
  set F := KL.RPush (fst X X).left 2 (KL.mumfordBundle X L)
  have : F.IsCoherent := KL.isCoherent_RPush_mumford X L 2
  have : F.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := by rw [hdim]; rfl
  refine ⟨_root_.SheafOfModules.supp F, SheafOfModules.isClosed_supp F, fun a => ⟨fun ha => ?_,
    fun h => mem_kernelSet_of_mem_supp L hdim' hamp hNS (mumfordBaseChange L) a 2 h⟩⟩
  exact mumfordRTwoSuppSuper L hdim hamp a ha _

end AbelianPetri.KLBaseChange
