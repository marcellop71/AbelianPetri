/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.DualCurveInfinite

/-!
# (G0) in every rank: the dual curve of a `g^r_{g-1}` is infinite

`DualCurveInfinite` proves (G0) for a pencil `D` of degree `n = g - 1` on a smooth `C ∈ |L|`:
the dual locus `S = {x ∈ X(ℂ) | h⁰(C, 𝒪_C(K - D) ⊗ (P_x|_C)^∨) ≠ 0}` is infinite, hence so is
`φ_L(dualCurve)`. The hypothesis `h⁰(D) = 2` enters that proof only through
`h⁰(K - D) = h¹(K - D) = 2`, used twice: `χ(𝒪_C(K - D)) = 0` (so a twist with `h⁰ = 0` has no
cohomology) and `h⁰(K - D) ≠ 0` (so the origin lies in `S`). At degree `g - 1` Riemann–Roch
gives `h⁰(K - D) = h¹(K - D) = h⁰(D)` for **every** `D`, so the first needs nothing and the
second needs only `h⁰(D) ≥ 1`.

## Proved

* `finrank_lineBundle_residual_rank`: `h⁰(K - D) = h¹(K - D) = h⁰(D)` for `deg D = g - 1`
  (no hypothesis on `h⁰(D)`).
* `isZero_cohomology_dualTwist_rank`: for `P ∈ Pic⁰(X)`, `h⁰(𝒪_C(K - D) ⊗ (P|_C)^∨) = 0` gives
  no cohomology (no hypothesis on `h⁰(D)`).
* `one_mem_dualLocus_rank` (`1 ≤ h⁰(D)`), `dualLocus_infinite_rank`.
* `globalDualCurveInfinite_rank`: (G0) for every `D` of degree `n` with `1 ≤ h⁰(D)`, on the
  generic-setting surface, **without** base-point-freeness.
* `DualCurveInfiniteAtR`, `GlobalDualCurveInfiniteR`: (G0) for `g^r_{g-1}` (`h⁰(D) = r + 1`,
  base-point-free), stated as `DegreeGMinusOne.DualCurveInfiniteAt` with `2` replaced by
  `r + 1`; `globalDualCurveInfiniteR` proves it for every `r`;
  `globalDualCurveInfiniteR_one_iff` checks that `r = 1` is `GlobalDualCurveInfinite`.

## Not proved

* Nothing about `h⁰(D) = 0`. Then the dual locus is still infinite on paper (it is the
  pull-back to `X` of the theta divisor of `Pic^{g-1}(C)`, an ample divisor on a surface), but
  this argument gives no point of `S` and proves nothing; the bound `1 ≤ h⁰(D)` is what the
  proof needs, not what the statement needs.
* As in `DualCurveInfinite`: neither closedness of `S` nor that it is a curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof KLVanish
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta DegreeGMinusOne DualCurveInfinite

section Residual

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (n : ℕ) (hg : genus (curveOf X L t) = n + 1)
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (hKc : IsCanonicalDivisor (curveOf X L t) K) (hdeg : divDeg D = n)

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
include hg hKc hdeg in
/-- **`h⁰(K - D) = h¹(K - D) = h⁰(D)`** for every `D` of degree `g - 1` (Riemann–Roch twice). -/
theorem finrank_lineBundle_residual_rank :
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t (K - D)) 0) =
        h0 (curveOf X L t) D ∧
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t (K - D)) 1) =
        h0 (curveOf X L t) D := by
  have hrep := h0_eq_finrank_rep (curveOf X L t) (K - D)
  have hres := Sanity.h0_residual (curveOf X L t) hKc D
  have hrr := Sanity.riemann_roch_sheaf (curveOf X L t) (K - D)
  have hK := hKc.1
  rw [divDeg_sub, hK, hdeg, hg] at hrr
  rw [hdeg, hg] at hres
  push_cast at hres hrr
  have h0' : h0 (curveOf X L t) (K - D) = h0 (curveOf X L t) D := by omega
  rw [h0'] at hrep hrr
  refine ⟨hrep.symm, ?_⟩
  change (h0 (curveOf X L t) D : ℤ) - (Module.finrank ℂ
    (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t (K - D)) 1) : ℤ) = _ at hrr
  omega

include hdim hamp hNS hg hKc hdeg in
/-- **On the curve, `h⁰ = 0` gives no cohomology** for `𝒪_C(K - D) ⊗ (P|_C)^∨`, `P ∈ Pic⁰(X)`,
`deg D = g - 1`, whatever `h⁰(D)`: `χ = 0`. -/
theorem isZero_cohomology_dualTwist_rank (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] (hp : cls P ∈ Faltings.picZero ℂ X)
    (hz : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))).obj
          (lineBundle L t (K - D))) 0) = 0) (i : ℕ) :
    IsZero (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))).obj
          (lineBundle L t (K - D))) i) := by
  have hB := isInvertibleModule_lineBundle L t (K - D)
  have hξ := isInvertibleModule_dual_pullback (curveι L t) P
  have hd := h0_sub_h1_dualTwist hdim L hamp hNS t P hp (lineBundle L t (K - D))
  obtain ⟨hb0, hb1⟩ := finrank_lineBundle_residual_rank L t n hg D K hKc hdeg
  rw [hz, hb0, hb1, sub_self] at hd
  change IsZero (cohomologyOverField ℂ (curveOf X L t) (tens _ (lineBundle L t (K - D))
    (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))) i)
  change Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (tens _ (lineBundle L t (K - D))
    (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))) 0) = 0 at hz
  change ((0 : ℕ) : ℤ) - (Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
    (tens _ (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))) 1) : ℤ) = 0 at hd
  set F := tens _ (lineBundle L t (K - D))
    (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P)) with hF
  have hFinv : Stacks.Ample.IsInvertibleModule _ F :=
    KernelsDet.isInvertibleModule_tens (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj P))
  have hFc : F.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ F
  have hfd := fun m => finiteDimensional_cohomologyOverField_of_isProper ℂ (curveOf X L t) F m
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ ((1 : ℕ) : WithBot ℕ∞) := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  rcases i with _ | _ | i
  · exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 hz)
  · have h1 : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) F 1) = 0 := by
      push_cast at hd
      omega
    exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 h1)
  · exact isZero_cohomologyOverField_of_topologicalKrullDim_le ℂ (curveOf X L t) F hdimC
      (by omega)

end Residual

section Main

attribute [local instance] isInvertible_pullbackObj isInvertibleModule_invL
  isInvertibleModule_lineBundle isInvertibleModule_dual_pullback isInvertibleModule_fibreBundle
  isInvertibleModule_dualFamily

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (hfin : (KL.kernelSet X L).Finite)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (n : ℕ) (hg : genus (curveOf X L t) = n + 1)
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (hKc : IsCanonicalDivisor (curveOf X L t) K) (h1 : 1 ≤ h0 (curveOf X L t) D)
  (hdeg : divDeg D = n)

include hg hKc h1 hdeg in
/-- **The origin lies in the dual locus** when `h⁰(D) ≥ 1`: `P_1` is trivial and
`h⁰(K - D) = h⁰(D)`. -/
theorem one_mem_dualLocus_rank : (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) ∈ dualLocus L t D K := by
  change Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
    (tens _ (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L 1)))) 0) ≠ 0
  have hc : cls (tens _ (lineBundle L t (K - D))
      (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L 1)))) =
      cls (lineBundle L t (K - D)) := by
    rw [KernelsDet.cls_tens, cls_dual_pullback, cls_fibreBundle, PencilIncidenceFibres.phi_one,
      map_zero, neg_zero, add_zero]
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq hc
  rw [finrank_cohomologyOverField_eq_of_iso ℂ _ e 0,
    (finrank_lineBundle_residual_rank L t n hg D K hKc hdeg).1]
  omega

include hdim hamp hNS hfin hg hKc h1 hdeg in
/-- **The dual locus is infinite** for every `D` of degree `g - 1` with `h⁰(D) ≥ 1`: the proof
of `DualCurveInfinite.dualLocus_infinite`, with `isZero_cohomology_dualTwist_rank` and
`one_mem_dualLocus_rank`. -/
theorem dualLocus_infinite_rank : (dualLocus L t D K).Infinite := by
  intro hS
  obtain ⟨a₀, ha₀⟩ := exists_phi_ne hdim L t hfin
  have hGr := KernelsDet.ofRank_one (dualFamily L t (lineBundle L t (K - D))
    ((Scheme.Modules.pullback (translate X a₀).left).obj L))
  have key := isZero_cohomology_fibre_of_finite X.hom (curveOf X L t)
    ⟨inferInstance, inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance, inferInstance⟩
    (dualFamily L t (lineBundle L t (K - D))
      ((Scheme.Modules.pullback (translate X a₀).left).obj L)) ?_
    ((fun a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X => a.left) '' dualLocus L t D K) (hS.image _) ?_
    (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X).left (Over.w _) 0
  · obtain ⟨e⟩ := nonempty_fibre₁_iso L t (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
      (lineBundle L t (K - D)) ((Scheme.Modules.pullback (translate X a₀).left).obj L)
    have := ModuleCat.isZero_iff_subsingleton.1 key
    refine one_mem_dualLocus_rank L t n hg D K hKc h1 hdeg ?_
    rw [← finrank_cohomologyOverField_eq_of_iso ℂ _ e 0]
    exact Module.finrank_zero_of_subsingleton
  · intro y hy i
    have hc := cls_fibre₂ L t y hy (lineBundle L t (K - D)) a₀
    have hz := hi_eq_zero hdim L hamp hNS _
      (hc ▸ sub_mem (phi_mem_picZero L a₀) (phi_mem_picZero L _))
      (hc ▸ sub_ne_zero.2 (ha₀ y hy)) i
    have hcoh := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _
      ((Scheme.Modules.pullback (sec₂ X.hom (curveOf X L t) y hy)).obj
        (dualFamily L t (lineBundle L t (K - D))
          ((Scheme.Modules.pullback (translate X a₀).left).obj L)))
    have := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom
      ((Scheme.Modules.pullback (sec₂ X.hom (curveOf X L t) y hy)).obj
        (dualFamily L t (lineBundle L t (K - D))
          ((Scheme.Modules.pullback (translate X a₀).left).obj L))) i
    exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 hz)
  · intro a ha haT i
    have hz : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Stacks.Duality.LocallyFreeTwist.twist _
          (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj
            (fibreBundle L (Over.homMk a ha : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X))))).obj
              (lineBundle L t (K - D))) 0) = 0 := by
      by_contra h
      exact haT ⟨Over.homMk a ha, h, rfl⟩
    have h0 := isZero_cohomology_dualTwist_rank hdim L hamp hNS t n hg D K hKc hdeg
      (fibreBundle L (Over.homMk a ha : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
      (by rw [cls_fibreBundle]; exact phi_mem_picZero L _) hz i
    obtain ⟨e⟩ := nonempty_fibre₁_iso L t (Over.homMk a ha : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
      (lineBundle L t (K - D)) ((Scheme.Modules.pullback (translate X a₀).left).obj L)
    have hcoh := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _
      ((Scheme.Modules.pullback (sec₁ X.hom (curveOf X L t) a ha)).obj
        (dualFamily L t (lineBundle L t (K - D))
          ((Scheme.Modules.pullback (translate X a₀).left).obj L)))
    exact isZero_cohomologyOverField_of_iso (curveOf X L t) e.symm i h0

end Main

section Defs

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n r : ℕ)

/-- **(G0) at `t`, rank `r`**: for every base-point-free `g^r_n` (`h⁰(D) = r + 1`, degree `n`)
on `C_t`, the dual curve is infinite. `DegreeGMinusOne.DualCurveInfiniteAt` with `2` replaced
by `r + 1`. -/
def DualCurveInfiniteAtR (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = r + 1 → divDeg D = n →
    (KL.phi X L '' dualCurve X L t D K).Infinite

/-- **(G0), rank `r`**, on every smooth curve of `|L|` of genus `n + 1`. -/
def GlobalDualCurveInfiniteR : Prop :=
  ∀ t : Γ(L, ⊤), IsSmoothCurveOfGenus X L t (n + 1) → DualCurveInfiniteAtR X L n r t

omit [IsAbelianVariety ℂ X] in
/-- For `r = 1` the rank-`r` statement is `DegreeGMinusOne.GlobalDualCurveInfinite`. -/
theorem globalDualCurveInfiniteR_one_iff :
    GlobalDualCurveInfiniteR X L n 1 ↔ GlobalDualCurveInfinite X L n :=
  Iff.rfl

end Defs

section Global

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(G0) in every rank, without base-point-freeness**: on the generic-setting surface
(`dim X = 2`, `L` ample with `h⁰(L) = n ≥ 2`, `NS(X) = ℤ[L]`), for every smooth `C ∈ |L|` of
genus `n + 1` and every divisor `D` of degree `n` on `C` with `h⁰(D) ≥ 1`, the dual curve has
infinitely many classes. -/
theorem globalDualCurveInfinite_rank (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X) :
    ∀ t : Γ(L, ⊤), IsSmoothCurveOfGenus X L t (n + 1) →
      ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
        [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
        (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
        IsCanonicalDivisor (curveOf X L t) K → 1 ≤ h0 (curveOf X L t) D → divDeg D = n →
        (KL.phi X L '' dualCurve X L t D K).Infinite := by
  intro t ht _ _ _ _ D K hKc h1 hdeg
  have hfin := openKLFinite X hdim L hamp n hn hh0 hNS
  exact infinite_image_dualCurve_of_infinite L hfin t D K
    (dualLocus_infinite_rank hdim L hamp hNS hfin t n ht.2 D K hKc h1 hdeg)

/-- **(G0) for `g^r_{g-1}`, every `r`**: `GlobalDualCurveInfiniteR` from
`globalDualCurveInfinite_rank` (`h⁰(D) = r + 1 ≥ 1`; base-point-freeness unused). -/
theorem globalDualCurveInfiniteR (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (r : ℕ) : GlobalDualCurveInfiniteR X L n r := by
  intro t ht _ _ _ _ D K hKc _ hr hdeg
  exact globalDualCurveInfinite_rank L hdim hamp n hn hh0 hNS t ht D K hKc (by omega) hdeg

end Global

end AbelianPetri.Rank
