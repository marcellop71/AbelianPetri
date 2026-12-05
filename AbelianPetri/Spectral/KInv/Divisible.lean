/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.KInv.Assembly
import AbelianPetri.Spectral.KInv.Integral
import AbelianPetri.KLFirstOrder

/-!
# A divisor invariant under `K(L)` has class divisible by `n`

`klInvariantDivisible'` is `KInv.klInvariantDivisible` with its three hypotheses discharged:

* every member of `|L|` is integral (`isIntegral_zeroScheme`, `Integral.lean`);
* a divisor invariant under the points of order `p` has class divisible by `p²`
  (`sq_dvd_of_invariant`, `Multiplication.lean`);
* `|K(L)| ≥ χ(L)²` (`openKLStalkReduced`, `KLFirstOrder.lean`).

So, for an abelian surface `X` over `ℂ` and `L` ample with `h⁰(L) = n ≥ 2` and
`Pic X = ℤ [L] + Pic⁰ X`: if a nonzero section of an invertible sheaf `N` with `[N] ≡ k' [L]`
modulo `Pic⁰` has a zero scheme invariant under translation by every point of `K(L)`, then
`n ∣ k'`.  Consequences proved on the way and restated here without hypotheses: `|K(L)| = n²`
and the commutator pairing of `L` is non-degenerate.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.KInv

open IncidenceAction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- Every member of `|L|` is integral. -/
theorem membersIntegral : MembersIntegral X L :=
  fun s hs => isIntegral_zeroScheme L hamp hNS hdim s hs

include hdim hamp hNS in
/-- A divisor invariant under the points of order `p` has class divisible by `p²`. -/
theorem pTorsionInvariantDivisible : PTorsionInvariantDivisible X L :=
  fun _ hp N _ j h s hs hinv => sq_dvd_of_invariant L hamp hNS hdim hp.ne_zero N j h s hs hinv

include hdim hamp hn hh0 hNS in
/-- `|K(L)| ≥ χ(L)²`. -/
theorem orderChiLower : KL.OrderChiLower X L :=
  openKLOrderChiLower_of_chiKernelLe (openKLChiKernelLe_of_stalkReduced openKLStalkReduced)
    X hdim L hamp n hn hh0 hNS

include hdim hamp hn hh0 hNS in
/-- **A divisor invariant under `K(L)` has class divisible by `n`.** -/
theorem klInvariantDivisible' : KLInvariantDivisible X L n :=
  klInvariantDivisible L hdim hamp n hn hh0 hNS (membersIntegral L hdim hamp hNS)
    (pTorsionInvariantDivisible L hdim hamp hNS) (orderChiLower L hdim hamp n hn hh0 hNS)

end AbelianPetri.Spectral.KInv
