/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.DegreeGMinusOne

/-!
# The eigenvalue incidence in every rank, at degree `g - 1`

Higher-rank version of the first half of `DegreeGMinusOne.lean` (`EigenCorrespondence`,
`eigenCorrespondence_of_not_mem_span`, `homIsOneAt_of`), for a base-point-free `g^r_n` on
`C_t` (`h⁰(A) = r + 1`, `deg A = n = g - 1`) instead of a pencil. This is item W3 of the plan
for Petri at `d = g - 1` in every rank (statement S1). Paper: `paper/degree-g-1.pdf`,
Prop. `prop:hrk` (2) and (4).

Notation as in `PencilIncidenceFibres`: `E = E_{C,A}`, `Q = i_*(A^∨ ⊗ K_C)`, `q : E → Q` the
canonical map, `φ : E → Q` with `φ ∉ ℂ q`, and the incidence
`Z = {(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0} ⊂ X × 𝔸¹`.

## Proved here

* `EigenCorrespondenceR`: the shape of `Z` in rank `r`: closed, finite fibres `Z_l`, each fibre
  carried by at most `r + 1` classes `φ_L(y)` (Prop. `prop:hrk` (2)), invariant under `K(L)`,
  projection to `X` (off `φ_L = 0`) equal to `dualCurve`, infinite projection to `𝔸¹`. Unlike
  `EigenCorrespondence` there is no `±` clause: the `±1` symmetry of the kernels is a rank-`2`
  phenomenon (`KernelsSymmetry`). No zero-sum clause yet.
* `EigenCorrespondence.toR`: an `EigenCorrespondence` (pencils) is an `EigenCorrespondenceR`
  with `r = 1`.
* `eigenCorrespondenceR_of_not_mem_span`: for `h⁰(A) = r + 1`, a second homomorphism
  `φ ∉ ℂ q` and an infinite dual curve (hypothesis `hinf`, (G0) in rank `r`), the incidence is
  an `EigenCorrespondenceR`. From the rank-independent lemmas of `PencilIncidenceFibres`
  (`isClosed_inZ`, `classes_inZ_fibre`, `finite_inZ_fibre_higherRank`,
  `inZ_mul_of_mem_kernelSet`, `fst_image_inZ_eq_curve`, `infinite_snd_image_inZ`), which rest
  on `KernelsHigherRank.mono_dsumDesc_kernel`.
* `HomIsOneAtRank`: `homTwist = 1` for every base-point-free `g^r_n` on `C_t` (the body of
  `PencilChiZero.HomIsOneAt` with `h⁰(D) = r + 1`); `homIsOneAtRank_one_iff`: for `r = 1` it is
  `HomIsOneAt`.
* `NoEigenCorrespondenceAtR`: no base-point-free `g^r_n` on `C_t` has an
  `EigenCorrespondenceR`.
* `homIsOneAtR_of`: (G0) in rank `r` at `t` (as a hypothesis) and `NoEigenCorrespondenceAtR`
  give `HomIsOneAtRank`.

## Not proved here

* (G0) in rank `r` (the dual curve is infinite): taken as a hypothesis (`hinf`, `hG0`).
* `NoEigenCorrespondenceAtR`: it is the content of the rest of the higher-rank programme
  (gonal datum with zero-sum fibres, the KLM bound, the spectral count); not attempted.
* Any zero-sum property of the fibres, anything over `l = ∞`, and the dimension of `Z`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish PencilIncidenceFibres PencilChiZero
  DegreeGMinusOne

attribute [local instance] AlgebraicGeometry.modulesLinear

section Defs

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n r : ℕ)

/-- **An eigenvalue correspondence of rank `r` for `(C_t, D)`**: a closed set `Z ⊂ X × 𝔸¹` with
the shape of the incidence `{(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}` of a second homomorphism
`φ ∉ ℂ q` when `h⁰(A) = r + 1` (paper, Prop. `prop:hrk` (2), (4)): every fibre `Z_l` is finite
and carried by at most `r + 1` classes of `Pic⁰`, `Z` is invariant under `K(L)`, its projection
to `X` (off `φ_L = 0`) is the dual curve and its projection to `𝔸¹` is infinite. -/
structure EigenCorrespondenceR (t : Γ(L, ⊤)) [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Z : Set (PencilFamily.fam X)) : Prop where
  isClosed : IsClosed Z
  fibre_finite : ∀ l : ℂ, {y | PtIn X Z y l}.Finite
  fibre_classes : ∀ l : ℂ, ∃ S : Finset (Stacks.Picard.ofScheme X.left), S.card ≤ r + 1 ∧
    ∀ y, PtIn X Z y l → KL.phi X L y ∈ S
  mul_kernel : ∀ (y k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), k ∈ KL.kernelSet X L →
    PtIn X Z y l → PtIn X Z (y * k) l
  fst_image : Prod.fst '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
    KL.phi X L p.1 ≠ 0 ∧ PtIn X Z p.1 p.2} = dualCurve X L t D K
  snd_image_infinite : (Prod.snd '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
    KL.phi X L p.1 ≠ 0 ∧ PtIn X Z p.1 p.2}).Infinite

/-- **`hom(E_{C,A}, Q) = 1` for the base-point-free `g^r_n` on `C_t`**: the body of
`PencilChiZero.HomIsOneAt` with `h⁰(D) = r + 1` (the plan's `HomIsOneAtR`, statement S0). -/
def HomIsOneAtRank (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = r + 1 → divDeg D = n →
    ∀ s, IsLMData L t D s → homTwist L t D K s = 1

/-- **No eigenvalue correspondence of rank `r` at `t`**: no base-point-free `g^r_n` on `C_t` has
an `EigenCorrespondenceR`. -/
def NoEigenCorrespondenceAtR (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = r + 1 → divDeg D = n →
    ∀ Z : Set (PencilFamily.fam X), ¬ EigenCorrespondenceR X L r t D K Z

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- For `r = 1`, `HomIsOneAtRank` is `PencilChiZero.HomIsOneAt`. -/
theorem homIsOneAtRank_one_iff (t : Γ(L, ⊤)) :
    HomIsOneAtRank X L n 1 t ↔ HomIsOneAt X L n t :=
  Iff.rfl

end Defs

section Proofs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **An eigenvalue correspondence for a pencil is one of rank `1`**: the classes over `l` lie
in `{c, -c}`. -/
theorem _root_.AbelianPetri.DegreeGMinusOne.EigenCorrespondence.toR (t : Γ(L, ⊤))
    [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {Z : Set (PencilFamily.fam X)} (h : EigenCorrespondence X L t D K Z) :
    EigenCorrespondenceR X L 1 t D K Z := by
  classical
  refine ⟨h.isClosed, h.fibre_finite, fun l => ?_, h.mul_kernel, h.fst_image,
    h.snd_image_infinite⟩
  obtain ⟨c, hc⟩ := h.fibre_pm l
  refine ⟨{c, -c}, (Finset.card_insert_le _ _).trans (by simp), fun y hy => ?_⟩
  rcases hc y hy with h' | h' <;> simp [h']

/-- **A second homomorphism gives an eigenvalue correspondence of rank `r`.** For a
base-point-free `g^r_n` (`h⁰(D) = r + 1`) on `C_t` with infinite dual curve (`hinf`, (G0) in
rank `r`), the canonical sequence `0 → 𝒪_X^m → E → Q → 0` and `φ : E → Q` not a multiple of
`q`, the incidence `Z` of `PencilIncidence.isClosed_incidence_lmE` is an
`EigenCorrespondenceR` (`PencilIncidenceFibres`, higher-rank lemmas). -/
theorem eigenCorrespondenceR_of_not_mem_span (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (r : ℕ) (hr : h0 (curveOf X L t) D = r + 1)
    (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ Z, EigenCorrespondenceR X L r t D K Z := by
  classical
  obtain ⟨Z, hZ, hmem⟩ :=
    isClosed_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have key : ∀ a l, PtIn X Z a l ↔ InZ L φ q a l := hmem
  have hset : {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ | KL.phi X L p.1 ≠ 0 ∧ PtIn X Z p.1 p.2} =
      {p | KL.phi X L p.1 ≠ 0 ∧ InZ L φ q p.1 p.2} := by
    ext p
    exact and_congr_right fun _ => key p.1 p.2
  have hcurve : {x | KL.phi X L x ≠ 0 ∧ ∃ u : fibreBundle L x ⟶ lmE _ s, u ≠ 0} =
      dualCurve X L t D K :=
    (fst_image_inZ_eq hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ).symm.trans
      (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ)
  refine ⟨Z, ⟨hZ, fun l => ?_, fun l => ?_, fun y k l hk hy => ?_, ?_, ?_⟩⟩
  · refine (finite_inZ_fibre_higherRank hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hφ
      l).subset ?_
    exact fun y hy => (key y l).1 hy
  · obtain ⟨hfin, hcard⟩ := classes_inZ_fibre hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hφ l
    refine ⟨hfin.toFinset, ?_, fun y hy => ?_⟩
    · rw [← Set.ncard_eq_toFinset_card _ hfin, ← hr]
      exact hcard
    · exact hfin.mem_toFinset.2 ⟨y, (key y l).1 hy, rfl⟩
  · exact (key _ l).2 (inZ_mul_of_mem_kernelSet L φ q hk ((key y l).1 hy))
  · rw [hset]
    exact fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ
  · rw [hset]
    exact infinite_snd_image_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ hφ
      (by rwa [hcurve])

/-- **`HomIsOneAtRank` from (G0) in rank `r` and `NoEigenCorrespondenceAtR` at `t`.** If some
`φ : E → Q` were not a multiple of the canonical `q`, `eigenCorrespondenceR_of_not_mem_span`
would produce an eigenvalue correspondence of rank `r`; so `Hom(E, Q) = ℂ q`, and
`homTwist = dim Hom(E, Q) = 1` (`homTwist_eq_finrank_hom`). (G0) is the hypothesis `hG0`, in
the form W2's `globalDualCurveInfinite_rank` gives at `h⁰(D) = r + 1`. -/
theorem homIsOneAtR_of (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (r : ℕ) (t : Γ(L, ⊤))
    (hG0 : ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
      [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
      h0 (curveOf X L t) D = r + 1 → divDeg D = n →
      (KL.phi X L '' dualCurve X L t D K).Infinite)
    (hG : NoEigenCorrespondenceAtR X L n r t) :
    HomIsOneAtRank X L n r t := by
  intro _ _ _ _ D K hKc hD hr hdeg s hs
  obtain ⟨m, j, q, w, hS, hq, -⟩ :=
    KernelsChiZero.exists_canonical_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs
  have hall : ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), ∃ c : ℂ, c • q = φ := by
    intro φ
    by_contra hc
    obtain ⟨Z, hZ⟩ := eigenCorrespondenceR_of_not_mem_span hdim hamp n hn hh0 hNS t D K hKc s
      hD hs r hr (hG0 D K hKc hD hr hdeg) j q w hS hq φ fun c h => hc ⟨c, h.symm⟩
    exact hG D K hKc hD hr hdeg Z hZ
  rw [homTwist_eq_finrank_hom hdim t D K s hs, KernelsPicZero.finrank_hom_linearOverBase]
  exact (finrank_eq_one_iff_of_nonzero' q hq).2 hall

end Proofs

end AbelianPetri.Rank
