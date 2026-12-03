/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import AbelianPetri.Petri.PetriModel

/-!
# `h⁰(K - D)` is constant on the `h⁰ = r + 1`, `deg = d` stratum

For any numerically canonical `K`: `h⁰(K - D) = h⁰(D) - deg D - 1 + g`. So on the stratum the
second factor of the Petri map has constant dimension `r + 1 - d + n` (genus `n + 1`), which is
what makes `π_*(𝒜^∨ ⊗ pr_X^*L)` locally free there.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- **Riemann–Roch for the residual**, with any numerically canonical divisor. -/
theorem h0_canonical_sub {D K : ClosedPoint C →₀ ℤ} (hK : IsCanonicalDivisor g K) :
    (h0 g (K - D) : ℤ) = (h0 g D : ℤ) - divDeg D - 1 + (genus g : ℤ) := by
  obtain ⟨Kω, hω⟩ := exists_isDualizingDivisor g
  obtain ⟨f, hf, e⟩ := exists_eq_add_divOf_of_isCanonicalDivisor g hK hω
  have hrr := h0_sub_h0_canonical g hω D
  have he : Kω - D = K - D + divOf g hf := by rw [e]; abel
  have h1 : h0 g (Kω - D) = h0 g (K - D) := by
    rw [he]
    exact finrank_rrSpace_add_divOf g (K - D) hf
  rw [h1] at hrr
  omega


end Sard
end AbelianPetri
