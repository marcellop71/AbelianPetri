/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.IncidenceRank
import AbelianPetri.Rank.DualCurveInfiniteRank

/-!
# Petri in every rank from "no eigenvalue correspondence", very generically, in each rank

The three files of wave 1 of the higher-rank programme chain together:

* `Rank.DualCurveInfiniteRank.globalDualCurveInfiniteR`: (G0) in rank `r`, proved, on every
  smooth curve of `|L|` of genus `n + 1`;
* `Rank.IncidenceRank.homIsOneAtR_of`: (G0) in rank `r` and `NoEigenCorrespondenceAtR` at `t`
  give `HomIsOneAtR` at `t`;
* `Rank.PetriFromHom.petri_allRanks_of_homIsOne`: `HomIsOneAtR` very generically in every rank
  `1 ≤ r ≤ n` gives Petri in every rank and every degree on the generic curve.

So the only remaining hypothesis of the full statement is `NoEigenCorrespondenceAtR`, very
generically, in each rank `1 ≤ r ≤ n`.

## Proved here

* `homIsOneAtR_of_noEigenCorrespondence`: on a smooth curve `C_t` of genus `n + 1`,
  `NoEigenCorrespondenceAtR` gives `HomIsOneAtR` (G0 discharged by `globalDualCurveInfiniteR`).
* `petri_allRanks_of_noEigenCorrespondence`: from `NoEigenCorrespondenceAtR` very generically in
  every rank `1 ≤ r ≤ n`, Petri in every rank and every degree on the generic curve of `|L|`.
* `noEigenCorrespondenceAt_of_rankOne` (consistency for `r = 1`): `NoEigenCorrespondenceAtR`
  with `r = 1` implies `DegreeGMinusOne.NoEigenCorrespondenceAt` (an `EigenCorrespondence` is an
  `EigenCorrespondenceR` of rank `1`, `EigenCorrespondence.toR`); so the rank-`1` hypothesis
  here is at least as strong as the hypothesis (G) of the pencil chain.
* `petri_pencils_of_noEigenCorrespondence_rankOne`: the rank-`1` hypothesis alone gives Petri
  for pencils in every degree on the generic curve (no constructibility hypothesis (C), unlike
  `DegreeGMinusOne.petri_pencils_degree_gMinusOne_of`).

## Not proved here

* `NoEigenCorrespondenceAtR` itself, in any rank (for `r = 1` the pencil chain proves its
  own (G), which is weaker: the converse of `noEigenCorrespondenceAt_of_rankOne` would need the
  `±` clause of `EigenCorrespondence`, absent from `EigenCorrespondenceR`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri.Rank

open DegreeGMinusOne PencilChiZero

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`HomIsOneAtR` from `NoEigenCorrespondenceAtR` on a smooth curve of genus `n + 1`**:
`homIsOneAtR_of`, with (G0) in rank `r` given by `globalDualCurveInfiniteR`. -/
theorem homIsOneAtR_of_noEigenCorrespondence (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (r : ℕ) (t : Γ(L, ⊤)) (ht : IsSmoothCurveOfGenus X L t (n + 1))
    (hG : NoEigenCorrespondenceAtR X L n r t) :
    HomIsOneAtR X L n r t :=
  homIsOneAtR_of hdim hamp n hn hh0 hNS r t
    (globalDualCurveInfiniteR L hdim hamp n hn hh0 hNS r t ht) hG

/-- **Petri in every rank and every degree on the generic curve of `|L|`, from "no eigenvalue
correspondence" very generically in every rank `1 ≤ r ≤ n`.** Pointwise,
`homIsOneAtR_of_noEigenCorrespondence` turns the hypothesis into `HomIsOneAtR` on the same
complement of countably many hypersurfaces; `petri_allRanks_of_homIsOne` concludes. -/
theorem petri_allRanks_of_noEigenCorrespondence {n : ℕ} (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (H : ∀ r, 1 ≤ r → r ≤ n → VeryGenerically X L n (fun t =>
        IsSmoothCurveOfGenus X L t (n + 1) → NoEigenCorrespondenceAtR X L n r t)) :
    Generically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) ∧
        ∀ r d : ℕ, 1 ≤ r → PetriCondition' (curveOf X L t) r d) := by
  refine petri_allRanks_of_homIsOne hdim hamp hn hh0 hNS fun r hr hrn => ?_
  obtain ⟨b, Q, hb, hQ, hH⟩ := H r hr hrn
  exact ⟨b, Q, hb, hQ, fun c hc ht =>
    homIsOneAtR_of_noEigenCorrespondence hdim hamp n hn hh0 hNS r _ ht (hH c hc ht)⟩

/-- **Consistency at `r = 1`**: no eigenvalue correspondence of rank `1` implies no eigenvalue
correspondence for pencils (`EigenCorrespondence.toR`). -/
theorem noEigenCorrespondenceAt_of_rankOne {n : ℕ} (t : Γ(L, ⊤))
    (h : NoEigenCorrespondenceAtR X L n 1 t) : NoEigenCorrespondenceAt X L n t :=
  fun D K hKc hD h2 hdeg Z hZ => h D K hKc hD h2 hdeg Z (hZ.toR t)

/-- **The rank-`1` hypothesis alone gives Petri for pencils in every degree** on the generic
curve: `homIsOneAtR_of_noEigenCorrespondence` at `r = 1` (`HomIsOneAtR _ _ _ 1` is
`HomIsOneAt`), then `HomLocus.petri_of_homIsOne_veryGeneric` through
`petri_of_homIsOne_veryGeneric_rankOne`. -/
theorem petri_pencils_of_noEigenCorrespondence_rankOne {n : ℕ}
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (H : VeryGenerically X L n (fun t =>
        IsSmoothCurveOfGenus X L t (n + 1) → NoEigenCorrespondenceAtR X L n 1 t)) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) := by
  obtain ⟨b, Q, hb, hQ, hH⟩ := H
  exact petri_of_homIsOne_veryGeneric_rankOne hdim hamp hn hh0 hNS ⟨b, Q, hb, hQ,
    fun c hc ht => homIsOneAtR_of_noEigenCorrespondence hdim hamp n hn hh0 hNS 1 _ ht
      (hH c hc ht)⟩

end AbelianPetri.Rank
