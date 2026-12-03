/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.HomCountProof

/-!
# `LMStability` from `DegreeDivisible` and `FlatInTrivial`

The dual of a μ_H-stable vector bundle on the abelian surface is μ_H-stable
(`isMuStable_dualSheaf`): for `G ⊆ F^∨` of rank `0 < r < rk F`, the map `F → G^∨` has a coimage
`Q` of rank `r` (`G → Q^∨` is injective by the triangle identity of the double dual) and kernel
`K` of rank `rk F - r`, and `c₁(G)·H ≤ c₁(G^∨∨)·H = -c₁(G^∨)·H ≤ -c₁(Q)·H = c₁(K)·H - c₁(F)·H`
with `μ(K) < μ(F)`. Also `rk F^∨ = rk F` for every coherent `F` (`rk_dualSheaf_of_isCoherent`).

`E^∨_{C,A}` is μ_H-stable for every LM data (`isMuStable_lmDual`: the argument of
`lazarsfeldMukaiStable_of`, from `DegreeDivisible` and `FlatInTrivial`, every other input being
proved), so `E_{C,A}` is (`lmStability_of`). `SurfaceBackground43`, `mainTheorem_of_43`: the
theorem from 9 named statements.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
open Stacks.AlgebraicGeometry.ReflexiveModules

/-- **`rk F^∨ = rk F` for every coherent `F`** on an integral scheme: at the generic point the
stalk of `F^∨` is the dual of the (finite-dimensional) stalk of `F` (Tag 01CP). -/
theorem rk_dualSheaf_of_isCoherent {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    (F : X.left.Modules) (hF : F.IsCoherent) :
    rk X (dualSheaf F) = rk X F := by
  have : F.IsFinitePresentation :=
    @Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' _ F hF
  have hlt := rank_lt_aleph0_of_isCoherent F hF
  unfold rk Scheme.Modules.rank
  have e := dualStalkEquiv F (genericPoint X.left)
  have : FiniteDimensional X.left.functionField (F.presheaf.stalk (genericPoint X.left)) :=
    Module.rank_lt_aleph0_iff.mp hlt
  rw [e.rank_eq]
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Subspace.dual_finrank_eq]

/-- The slope arithmetic of the dual: from `c₁(G) ≤ c₁(G^∨∨) = -c₁(G^∨) ≤ -c₁(Q)`,
`c₁(F) = c₁(K) + c₁(Q)` and `μ(K) < μ(F)`, `μ(G) < -μ(F)`. -/
theorem slope_dual_arith {dG dGv dGvv dQ dK dF : ℤ} {r h : ℕ} (hr : 0 < r) (hrh : r < h)
    (h1 : dG ≤ dGvv) (h2 : dGvv = -dGv) (h3 : dQ ≤ dGv) (h4 : dF = dK + dQ)
    (h5 : (dK : ℚ) / ((h - r : ℕ) : ℚ) < (dF : ℚ) / (h : ℚ)) :
    (dG : ℚ) / (r : ℚ) < ((-dF : ℤ) : ℚ) / (h : ℚ) := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hh' : (0 : ℚ) < h := by exact_mod_cast hr.trans hrh
  have hhr : (0 : ℚ) < ((h - r : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hrh
  rw [div_lt_div_iff₀ hhr hh'] at h5
  rw [div_lt_div_iff₀ hr' hh']
  have hcast : ((h - r : ℕ) : ℚ) = (h : ℚ) - r := by push_cast [Nat.cast_sub hrh.le]; ring
  rw [hcast] at h5
  have h6 : (dG : ℚ) ≤ dK - dF := by
    have : dG ≤ dK - dF := by omega
    exact_mod_cast this
  have h7 := mul_le_mul_of_nonneg_right h6 hh'.le
  push_cast
  nlinarith

/-- **The dual of a μ_H-stable vector bundle on the abelian surface is μ_H-stable.**
For `G ⊆ F^∨` of rank `0 < r < h`, let `ψ : F ≅ F^∨∨ → G^∨` (dual of the inclusion), `K` its
kernel and `Q` its coimage. `G ↪ Q^∨` (triangle identity), so `rk Q = r` and `rk K = h - r`;
`μ(K) < μ(F)` by stability, and `c₁(G) ≤ c₁(G^∨∨) = -c₁(G^∨) ≤ -c₁(Q) = c₁(K) - c₁(F)`. -/
theorem isMuStable_dualSheaf (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (t : Γ(L, ⊤)) (ht : t ≠ 0) (F : X.left.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F)
    (hS : IsMuStable X L F) : IsMuStable X L (dualSheaf F) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have hχ := chiStructureZero X hdim L hamp
  have hR := rankAdditive X
  have hSR := sameRankSubsheaf_of L hR (torsionDegreeNonneg L hdim hamp)
  obtain ⟨hFcoh, -, hFpos, hFst⟩ := hS
  have hEfree := isFiniteLocallyFree_dualSheaf X hdim F hFcoh
  have hEcoh : (dualSheaf F).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hEfree
  have hEtf : IsTorsionFree (dualSheaf F) :=
    isTorsionFree_of_isReflexive _ (@isReflexive_of_isFiniteLocallyFree _ _ hEfree)
  have hErk : rk X (dualSheaf F) = rk X F := rk_dual X F hF
  have hEdeg : degH X L (dualSheaf F) = - degH X L F := degH_dual X hdim L hamp hχ t ht F hF
  refine ⟨hEcoh, hEtf, hErk ▸ hFpos, fun G ι hG => ?_⟩
  obtain ⟨hι, hGcoh, hr0, hrh⟩ := hG
  rw [hErk] at hrh
  -- `G^∨` and `G^∨∨`
  have hGvfree := isFiniteLocallyFree_dualSheaf X hdim G hGcoh
  have hGvcoh : (dualSheaf G).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hGvfree
  have hGvrk : rk X (dualSheaf G) = rk X G := rk_dualSheaf_of_isCoherent G hGcoh
  have hGvvfree := isFiniteLocallyFree_dualSheaf X hdim (dualSheaf G) hGvcoh
  have hGvvcoh : (dualSheaf (dualSheaf G)).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _
      hGvvfree
  have hGvvrk : rk X (dualSheaf (dualSheaf G)) = rk X G := (rk_dual X _ hGvfree).trans hGvrk
  have hGvvdeg : degH X L (dualSheaf (dualSheaf G)) = - degH X L (dualSheaf G) :=
    degH_dual X hdim L hamp hχ t ht _ hGvfree
  -- the triangle identity: `ι = toDoubleDual G ≫ ι^∨∨ ≫ (toDoubleDual F)^∨`
  have hkey : toDoubleDual G ≫ (doubleDualMap ι ≫ dualMap (toDoubleDual F)) = ι := by
    rw [← Category.assoc, ← toDoubleDual_naturality, Category.assoc,
      toDoubleDual_dualMap_comp, Category.comp_id]
  have hGmono : Mono (toDoubleDual G) := by
    have : Mono (toDoubleDual G ≫ (doubleDualMap ι ≫ dualMap (toDoubleDual F))) := by
      rw [hkey]; exact hι
    exact mono_of_mono _ (doubleDualMap ι ≫ dualMap (toDoubleDual F))
  have hdG : degH X L G ≤ degH X L (dualSheaf (dualSheaf G)) :=
    hSR G _ (toDoubleDual G) hGmono hGcoh hGvvcoh hGvvrk.symm
  -- `ψ : F → G^∨`, its kernel `K` and coimage `Q`
  let ψ : F ⟶ dualSheaf G := toDoubleDual F ≫ dualMap ι
  have hKcoh : (kernel ψ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hFcoh hGvcoh ψ
  have hQcoh : (Abelian.coimage ψ).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hKcoh hFcoh (kernel.ι ψ)
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι ψ) (Abelian.coimage.π ψ) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι ψ) }
  have hrkS := hR S hS hKcoh hFcoh hQcoh
  have hdegS := degH_add_of_shortExact L hS hKcoh hFcoh hQcoh hrkS
  change rk X F = rk X (kernel ψ) + rk X (Abelian.coimage ψ) at hrkS
  change degH X L F = degH X L (kernel ψ) + degH X L (Abelian.coimage ψ) at hdegS
  -- `Q ↪ G^∨`
  let m : Abelian.coimage ψ ⟶ dualSheaf G := Abelian.factorThruCoimage ψ
  have hm : Mono m := inferInstance
  have hem : Abelian.coimage.π ψ ≫ m = ψ := Abelian.coimage.fac ψ
  have hC1coh : (cokernel m).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hQcoh hGvcoh m
  let S1 : ShortComplex X.left.Modules := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
  have hS1 : S1.ShortExact := { exact := ShortComplex.exact_cokernel m }
  have hrk1 := hR S1 hS1 hQcoh hGvcoh hC1coh
  change rk X (dualSheaf G) = rk X (Abelian.coimage ψ) + rk X (cokernel m) at hrk1
  -- `G ↪ Q^∨`
  have hQvfree := isFiniteLocallyFree_dualSheaf X hdim _ hQcoh
  have hQvcoh : (dualSheaf (Abelian.coimage ψ)).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _
      hQvfree
  have hQvrk : rk X (dualSheaf (Abelian.coimage ψ)) = rk X (Abelian.coimage ψ) :=
    rk_dualSheaf_of_isCoherent _ hQcoh
  let j : G ⟶ dualSheaf (Abelian.coimage ψ) := toDoubleDual G ≫ dualMap m
  have hj : j ≫ dualMap (Abelian.coimage.π ψ) = ι := by
    have : j ≫ dualMap (Abelian.coimage.π ψ) =
        toDoubleDual G ≫ (doubleDualMap ι ≫ dualMap (toDoubleDual F)) := by
      change (toDoubleDual G ≫ dualMap m) ≫ dualMap (Abelian.coimage.π ψ) = _
      rw [Category.assoc, ← dualMap_comp, hem]
      change toDoubleDual G ≫ dualMap (toDoubleDual F ≫ dualMap ι) = _
      rw [dualMap_comp]
      rfl
    rw [this, hkey]
  have hjm : Mono j := by
    have : Mono (j ≫ dualMap (Abelian.coimage.π ψ)) := by rw [hj]; exact hι
    exact mono_of_mono _ (dualMap (Abelian.coimage.π ψ))
  have hC2coh : (cokernel j).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hGcoh hQvcoh j
  let S2 : ShortComplex X.left.Modules := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hS2 : S2.ShortExact := { exact := ShortComplex.exact_cokernel j }
  have hrk2 := hR S2 hS2 hGcoh hQvcoh hC2coh
  change rk X (dualSheaf (Abelian.coimage ψ)) = rk X G + rk X (cokernel j) at hrk2
  have hQrk : rk X (Abelian.coimage ψ) = rk X G := by omega
  have hKrk : rk X (kernel ψ) = rk X F - rk X G := by omega
  have hdQ : degH X L (Abelian.coimage ψ) ≤ degH X L (dualSheaf G) :=
    hSR _ _ m hm hQcoh hGvcoh (by omega)
  have hK := hFst (kernel ψ) (kernel.ι ψ)
    ⟨inferInstance, hKcoh, by omega, by omega⟩
  unfold slope at hK ⊢
  rw [hKrk] at hK
  rw [hErk, hEdeg]
  exact slope_dual_arith hr0 hrh hdG hGvvdeg hdQ hdegS hK


/-- **`E^∨_{C,A}` is μ_H-stable for every LM data `s`** (not only for one, as in
`LazarsfeldMukaiStable`), from `DegreeDivisible` and `FlatInTrivial`: every other ingredient of
`lmNoFlatSubsheaf_of` is proved. -/
theorem isMuStable_lmDual (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L) (hflat : FlatInTrivial X L)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) :
    IsMuStable X L (lmDual _ s) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hχ0 := chiStructureZero X hdim L hamp
  have hT : TorsionDegreeNonneg X L := torsionDegreeNonneg L hdim hamp
  have hTS : TrivialSemistable X L := trivialSemistable_of L hT hχ0 (unitTorsionFree X)
  have hPR := pushedRankZero_of L hdim
  have hKC : KernelToCurve X L :=
    kernelToCurve_of (trivialDegreeZero_of L hχ0)
      (curveSubsheaf_of hPR (pushedDegree_of L hPR (curveDegree_of X hdim L hamp hχ0))
        (curveQuotientDegree_of L hPR (curveQuotientZeroDim X L)))
  have hNF : LMNoFlatSubsheaf X L :=
    lmNoFlatSubsheaf_of hpos hTS hflat h0Detects hKC (sameRankSubsheaf_of L (rankAdditive X) hT)
  have hfree := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hcoh : (lmDual _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hfree
  have htf : IsTorsionFree (lmDual _ s) :=
    isTorsionFree_of_isReflexive _ (@isReflexive_of_isFiniteLocallyFree _ _ hfree)
  have hn : chi X L = ((chi X L).toNat : ℕ) := (Int.toNat_of_nonneg hpos.le).symm
  obtain ⟨hrk, hdeg, -⟩ := lmDual_invariants X hdim L hamp _ hn t D s hs.1
  have h0pos := (lmGeneration X L t D hD).1
  refine ⟨hcoh, htf, by rw [hrk]; exact h0pos, fun G ι hG => ?_⟩
  obtain ⟨hmono, hGcoh, hGpos, hGlt⟩ := hG
  obtain ⟨m, hm⟩ := hdiv G hGcoh
  rw [hn] at hm
  have hneg := hNF t D s hs hcoh G ι hmono hGcoh hGpos
  unfold slope
  rw [hdeg]
  exact slope_lt_of_neg_multiple hm hneg hGpos hGlt

/-- **`LMStability` (Prop 2.1, stability of `E_{C,A}`) from `DegreeDivisible` and
`FlatInTrivial`**: `E^∨_{C,A}` is a μ_H-stable vector bundle (`isMuStable_lmDual`), and the dual
of one is μ_H-stable (`isMuStable_dualSheaf`). -/
theorem lmStability_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hpos : 0 < chi X L) (hdiv : DegreeDivisible X L) (hflat : FlatInTrivial X L) :
    LMStability X L := by
  intro t _ _ _ _ D s hD hs
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hfree := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  exact isMuStable_dualSheaf X hdim L hamp t (ne_zero_of_curve X hdim L t) _ hfree
    (isMuStable_lmDual X hdim L hamp hpos hdiv hflat t D s hD hs)


/-- The 9 named statements left: `SurfaceBackground42` without `LMStability`. -/
def SurfaceBackground43 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧ FlatInTrivial X L ∧
    MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧
    Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from 9 named statements.** -/
theorem mainTheorem_of_43
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground43 X L n) :
    MainTheorem :=
  mainTheorem_of_42 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hF, hM, hcan, h314, hext, h315, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have hpos : 0 < chi X L := by
      rw [chi_eq_h0 X hdim L hamp, hh0]
      exact_mod_cast (by omega : 0 < n)
    exact ⟨hdiv, hBog, hF, lmStability_of X hdim L hamp hpos hdiv hF, hM, hcan, h314, hext,
      h315, h1⟩

end AbelianPetri
