/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.A2Rank
import AbelianPetri.Rank.DualCurveInfiniteRank
import AbelianPetri.CurveQuotientZero
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.PullbackSkyscraper
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.PerfectFibreBands
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.PushforwardTwist
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.StalkOrder
import StacksFrontier.AlgebraicGeometry.Modules.FiniteTypePullbackScheme
import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness
import StacksFrontier.AlgebraicGeometry.HigherDirectImageCoherent.Basic

/-!
# A good evaluation point exists

`Rank/A2Rank.lean` proves the finiteness of `A₂` from one hypothesis, `GoodEvalPoint t s`. This
file proves that hypothesis, with `t' = t`, under the hypotheses of
`exists_A2_finite_lmE_rank_of_goodEvalPoint` (`goodEvalPoint_of_lmData`).

The argument. The dual curve gives infinitely many classes `a` with `P_a ∈ Pic⁰`, `P_a ≠ 0` and a
nonzero `ψ_a : P_a ⟶ E` (`globalDualCurveInfinite_rank`, `exists_hom_ne_zero_iff`); enumerate
countably many of them. Since `q_*` is injective on `Hom(P_a, E)`, `ψ_a ≫ q ≠ 0`, so its image in
`i_* 𝒪_C(K - D)` is a nonzero subsheaf and its cokernel is supported on a finite set of closed
points (`CurveQuotientZero`). The closed points of `C` are uncountable (genus `≥ 2` gives a
nonconstant rational function `f`, and `c ↦` a zero of `f - c` is injective), so some closed point
`p` lies off all these countably many finite sets. At `x = p`, `ψ_a ≫ q` is onto on the fibre,
whose target is not zero, so the fibre of `ψ_a` and hence of its transpose
`W ⟶ W^∨∨ ⟶ P_a^∨` is not zero (`W = lmDual`, `E = W^∨`). The fibre of `W` is finite
dimensional, so each transpose is nonzero on a basis vector; one basis vector `t₀` serves
infinitely many `a` (pigeonhole), and the classes `φ(a)` are distinct.

## Main results

* `goodEvalPoint_of_lmData`: `GoodEvalPoint t s`.
* `exists_injective_closedPoint`: a curve of genus `≥ 2` over `ℂ` has an injection `ℂ → C`
  into its closed points.
* `finite_setOf_mem_supp_cokernel`: a nonzero `f : P ⟶ i_* 𝒪_C(B)` fails to be onto at finitely
  many closed points of `C`.
* `pullback_transpose_ne_zero`: a nonzero fibre of `ψ : P ⟶ W^∨` gives a nonzero fibre of its
  transpose.

## Not proved here

Nothing beyond the statement: the hypothesis `GoodEvalPoint` of `A2Rank` is discharged, with
`t' = t`; no extra hypothesis is added. The genus bound is taken from `hg` and `hn`
(`genus = n + 1 ≥ 3`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace AbelianPetri.Rank

section Points

open Stacks.Zeta

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- A rational function without poles on the curve is constant. -/
theorem exists_const_of_mem_rrSpace_zero {f : C.functionField}
    (hf : letI := ffAlg g; f ∈ rrSpace g 0) :
    letI := ffAlg g; ∃ c : ℂ, f = algebraMap ℂ C.functionField c := by
  let := ffAlg g
  have : IsIntegral C := inferInstance
  have h1 : (1 : C.functionField) ∈ rrSpace g 0 := by
    refine Or.inr fun x => ?_
    have := ord_algebraMap_const g (one_ne_zero : (1 : ℂ) ≠ 0) x
    rw [map_one] at this
    simp [this]
  have hfr : Module.finrank ℂ (rrSpace g 0) = 1 := Sanity.h0_zero g
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : rrSpace g 0)
    (fun h => one_ne_zero (congrArg Subtype.val h))).mp hfr ⟨f, hf⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

/-- In genus `≥ 2` the function field has a nonconstant element. -/
theorem exists_nonconst (h2 : 2 ≤ genus g) :
    letI := ffAlg g; ∃ f : C.functionField, ∀ c : ℂ, f ≠ algebraMap ℂ C.functionField c := by
  let := ffAlg g
  have : IsIntegral C := inferInstance
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor g
  by_contra h
  push Not at h
  have hle : rrSpace g K ≤ Submodule.span ℂ {(1 : C.functionField)} := fun f _ => by
    obtain ⟨c, rfl⟩ := h f
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
  have h1 := finrank_span_le_card (R := ℂ) ({(1 : C.functionField)} : Set C.functionField)
  have : FiniteDimensional ℂ (Submodule.span ℂ {(1 : C.functionField)}) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have h3 := Submodule.finrank_mono hle
  have h4 : h0 g K = genus g := hK.2
  change Module.finrank ℂ (rrSpace g K) = genus g at h4
  simp at h1
  omega

/-- In genus `≥ 2` the closed points of the curve are at least as many as the complex numbers:
`c ↦` a zero of `f - c`, `f` nonconstant. -/
theorem exists_injective_closedPoint (h2 : 2 ≤ genus g) :
    ∃ e : ℂ → ClosedPoint C, Function.Injective e := by
  let := ffAlg g
  have : IsIntegral C := inferInstance
  obtain ⟨f, hf⟩ := exists_nonconst g h2
  have hzero : ∀ c : ℂ, ∃ x : ClosedPoint C,
      VanishesAt x (f - algebraMap ℂ C.functionField c) := by
    intro c
    have hh : f - algebraMap ℂ C.functionField c ≠ 0 := fun h => hf c (sub_eq_zero.1 h)
    by_contra hx
    push Not at hx
    have hlt : ∀ x : ClosedPoint C, C.ord (f - algebraMap ℂ C.functionField c) x.1 ≤ 0 := by
      intro x
      by_contra h
      exact hx x (Or.inr (by omega))
    set h := f - algebraMap ℂ C.functionField c with hdef
    have hinv : h⁻¹ ∈ rrSpace g 0 := by
      refine Or.inr fun x => ?_
      have := dvr_closedPoint g x
      have hm := Scheme.ord_mul (x := x.1) hh (inv_ne_zero hh)
      rw [mul_inv_cancel₀ hh] at hm
      have h1 := ord_algebraMap_const g (one_ne_zero : (1 : ℂ) ≠ 0) x
      rw [map_one] at h1
      have := hlt x
      simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero]
      omega
    obtain ⟨c', hc'⟩ := exists_const_of_mem_rrSpace_zero g hinv
    have hc0 : c' ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc'
      exact inv_ne_zero hh hc'
    have : h = algebraMap ℂ C.functionField c'⁻¹ := by
      rw [map_inv₀, ← hc', inv_inv]
    exact hf (c + c'⁻¹) (by rw [map_add, ← this, hdef]; ring)
  choose e he using hzero
  refine ⟨e, fun c c' hcc => ?_⟩
  by_contra hne
  have h1 := he c
  have h2 := he c'
  rw [hcc] at h1
  have h3 := vanishesAt_add g h1 (vanishesAt_neg g h2)
  have h4 : f - algebraMap ℂ C.functionField c + -(f - algebraMap ℂ C.functionField c') =
      algebraMap ℂ C.functionField (c' - c) := by
    rw [map_sub]; ring
  rw [h4] at h3
  have hne' : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  rcases h3 with h3 | h3
  · exact hne' ((map_eq_zero_iff _ (algebraMap ℂ C.functionField).injective).1 h3)
  · rw [ord_algebraMap_const g hne'] at h3
    omega

end Points

section Support

/-- Off the support of the cokernel of `p`, the pullback of `p` is an epimorphism. -/
theorem epi_pullback_map_of_notMem {Y T : Scheme.{0}} {N P : Y.Modules} (hP : P.IsFiniteType)
    (p : N ⟶ P) (h : T ⟶ Y) (hr : ∀ z : T, h z ∉ SheafOfModules.supp (cokernel p)) :
    Epi ((Scheme.Modules.pullback h).map p) := by
  have : (cokernel p).IsFiniteType := Scheme.Modules.isFiniteType_cokernel p hP
  let F := Scheme.Modules.pullback h
  let : PreservesColimitsOfSize.{0, 0} F :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).leftAdjoint_preservesColimits
  rw [Preadditive.epi_iff_isZero_cokernel, ← (PreservesCokernel.iso F p).isZero_iff]
  refine SheafOfModules.isZero_of_supp_eq_empty _ ?_
  rw [Stacks.Modules.supp_pullback]
  exact Set.eq_empty_iff_forall_notMem.2 fun z hz => hr z hz

/-- A pullback through a point of the support of a finite type module is not zero. -/
theorem not_isZero_pullback_of_mem {Y T : Scheme.{0}} (P : Y.Modules) [P.IsFiniteType]
    (h : T ⟶ Y) (z : T) (hz : h z ∈ SheafOfModules.supp P) :
    ¬ IsZero ((Scheme.Modules.pullback h).obj P) := by
  intro h0
  have := SheafOfModules.supp_eq_empty_of_isZero h0
  rw [Stacks.Modules.supp_pullback] at this
  exact (Set.eq_empty_iff_forall_notMem.1 this) z hz

/-- Off the support of the cokernel, at a point of the support of the target, the pullback of a
map along a morphism with one-point image is not zero. -/
theorem pullback_map_ne_zero {Y T : Scheme.{0}} {N P : Y.Modules} [hP : P.IsFiniteType]
    (p : N ⟶ P) (h : T ⟶ Y) (y : Y) (hy : ∀ z : T, h z = y)
    (hr : y ∉ SheafOfModules.supp (cokernel p)) (z : T) (hz : y ∈ SheafOfModules.supp P) :
    (Scheme.Modules.pullback h).map p ≠ 0 := by
  intro h0
  have he := epi_pullback_map_of_notMem hP p h fun z' => by rw [hy z']; exact hr
  rw [h0] at he
  exact not_isZero_pullback_of_mem P h z (by rw [hy z]; exact hz)
    (IsZero.of_epi_zero ((Scheme.Modules.pullback h).obj N) _)

/-- Every point of a scheme is in the support of an invertible module. -/
theorem mem_supp_of_invertible {Y : Scheme.{0}} (M : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y M] (y : Y) : y ∈ SheafOfModules.supp M := by
  refine (SheafOfModules.mem_supp_iff_nontrivial_stalk M y).2 ?_
  obtain ⟨g, -, hg⟩ := Stacks.StalkOrder.exists_generator M y
  exact ⟨⟨g, 0, fun h0 => one_ne_zero (hg 1 (by rwa [one_smul]))⟩⟩

/-- The transpose of a map into a dual determines it, on any scheme. -/
theorem eq_zero_of_transpose_eq_zero {Y : Scheme.{0}} {W P : Y.Modules} (ψ : P ⟶ dualSheaf W)
    (h : toDoubleDual W ≫ dualMap ψ = 0) : ψ = 0 := by
  calc ψ = ψ ≫ toDoubleDual (dualSheaf W) ≫ dualMap (toDoubleDual W) := by
        rw [toDoubleDual_dualMap_comp, Category.comp_id]
    _ = toDoubleDual P ≫ dualMap (dualMap ψ) ≫ dualMap (toDoubleDual W) := by
        rw [← Category.assoc, toDoubleDual_naturality, Category.assoc]
        rfl
    _ = toDoubleDual P ≫ dualMap (toDoubleDual W ≫ dualMap ψ) := by rw [dualMap_comp]
    _ = 0 := by rw [h, dualMap_zero, comp_zero]

/-- **Fibres of a transpose.** If the fibre of `ψ : P ⟶ W^∨` at `x` is not zero, neither is the
fibre of its transpose `W ⟶ W^∨∨ ⟶ P^∨`. -/
theorem pullback_transpose_ne_zero {Y : Scheme.{0}} (x : Spec (.of ℂ) ⟶ Y) (W : Y.Modules)
    [hW : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} W]
    (P : Y.Modules) [Stacks.Ample.IsInvertibleModule Y P] (ψ : P ⟶ dualSheaf W)
    (hψ : (Scheme.Modules.pullback x).map ψ ≠ 0) :
    (Scheme.Modules.pullback x).map (toDoubleDual W ≫ dualMap ψ) ≠ 0 := by
  intro h0
  apply hψ
  have hWd := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf W hW
  have hP := DualCurveInfinite.isFiniteLocallyFree_of_invertible P
  have : IsIso (toDoubleDual W) := isIso_toDoubleDual_of_isFiniteLocallyFree W
  have h1 : (Scheme.Modules.pullback x).map (dualMap ψ) = 0 := by
    have := congrArg ((Scheme.Modules.pullback x).map (inv (toDoubleDual W)) ≫ ·) h0
    simp only [← Functor.map_comp, IsIso.inv_hom_id_assoc, comp_zero] at this
    exact this
  let e₁ := Stacks.FundamentalGroup.pullbackDualSheafIso x (dualSheaf W) hWd
  let eP := Stacks.FundamentalGroup.pullbackDualSheafIso x P hP
  let e := Stacks.FundamentalGroup.pullbackDualSheafIso x W hW
  have hnat : (Scheme.Modules.pullback x).map (dualMap ψ) ≫ eP.hom =
      e₁.hom ≫ dualMap ((Scheme.Modules.pullback x).map ψ) :=
    Stacks.Chow.pullbackDualMap_naturality x ψ
  rw [h1, zero_comp] at hnat
  have h2 : dualMap ((Scheme.Modules.pullback x).map ψ) = 0 :=
    (cancel_epi e₁.hom).1 (hnat.symm.trans comp_zero.symm)
  have h3 : (Scheme.Modules.pullback x).map ψ ≫ e.hom = 0 := by
    refine eq_zero_of_transpose_eq_zero _ ?_
    rw [dualMap_comp, h2, comp_zero, comp_zero]
  exact (cancel_mono e.hom).1 (h3.trans zero_comp.symm)

end Support

section Finite

open Stacks.Zeta

attribute [local instance] DualCurveInfinite.isInvertibleModule_lineBundle

variable {X : Over (Spec (.of ℂ))} [IsLocallyNoetherian X.left]
  [TopologicalSpace.NoetherianSpace X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- **A nonzero map into `i_* B` fails to be onto at finitely many closed points of the curve.**
For `f : P ⟶ i_* 𝒪_C(B)` nonzero, the closed points `p` of `C` whose image in `X` lies in the
support of the cokernel of `f` form a finite set (`CurveQuotientZero`: that support is closed of
dimension `≤ 0`). -/
theorem finite_setOf_mem_supp_cokernel
    (B : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    {P : X.left.Modules} (f : P ⟶ pushedLineBundle L t B) (hf : f ≠ 0) :
    {p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme |
      curveι L t p.1 ∈ SheafOfModules.supp (cokernel f)}.Finite := by
  have : IsNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    isNoetherian_of_locallyOfFiniteType (curveOf X L t)
  have hdimC : topologicalKrullDim
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme ≤ 1 :=
    (IsCurve.topologicalKrullDim_eq_one (f := curveOf X L t)).le
  have hM := pushedCoherent X L t B
  have hfin : (pushedLineBundle L t B).IsFiniteType :=
    @SheafOfModules.IsCoherent.isFiniteType _ _ _ _ hM
  have hQ : ¬ IsZero (image f) := fun hz => hf (by
    rw [← image.fac f, hz.eq_of_src (image.ι f) 0, comp_zero])
  have hcl := Scheme.Modules.isClosed_supp_cokernel (image.ι f) hfin
  have hdim := @topologicalKrullDim_supp_cokernel_le_zero _ _ (curveι L t) _ _ _ _ hdimC
    (lineBundle L t B) _ _ (image.ι f) (Limits.instMonoι f) hQ hcl
  obtain ⟨hS, -⟩ := finite_and_subset_closedPoints_of_topologicalKrullDim_le_zero hcl hdim
  have e : cokernel f ≅ cokernel (image.ι f) :=
    cokernelIsoOfEq (image.fac f).symm ≪≫ cokernelEpiComp _ _
  have hsub : SheafOfModules.supp (cokernel f) ⊆ SheafOfModules.supp (cokernel (image.ι f)) := by
    intro y hy
    by_contra hy'
    have hz := (Scheme.Modules.notMem_supp_iff_isZero_stalk (cokernel (image.ι f)) y).1 hy'
    exact (Scheme.Modules.notMem_supp_iff_isZero_stalk (cokernel f) y).2
      (hz.of_iso ((Scheme.Modules.stalkFunctor X.left y).mapIso e)) hy
  refine (hS.subset hsub).preimage ?_
  intro p _ p' _ h
  exact Subtype.ext ((curveι L t).isClosedEmbedding.injective h)

end Finite

section Main

open Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction DualCurveInfinite Spectral.Theta
open DegreeGMinusOne

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- The fibre of a quasi-coherent module of finite type over `Spec ℂ` is finite dimensional. -/
theorem finite_fibreModule (N : (Spec (.of ℂ)).Modules) [N.IsQuasicoherent] [N.IsFiniteType] :
    Module.Finite ℂ (Spectral.FibreLine.fibreModule N) := by
  have := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have e : _ ≅ N := asIso N.fromTildeΓ
  have h2 := Stacks.AlgebraicGeometry.HigherDirectImageCoherent.isFiniteType_of_iso e
  exact (tilde_isFiniteType_iff _).1 h2

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A good evaluation point exists**, on `C` itself (`t' = t`). -/
theorem goodEvalPoint_of_lmData (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (hpos : 0 < h0 (curveOf X L t) D)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    GoodEvalPoint t s := by
  classical
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := isNoetherian_of_locallyOfFiniteType X.hom
  have hWf := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hWc : (lmDual _ s).IsCoherent := isCoherent_lmDual (pushedCoherent X L t D) s
  -- infinitely many classes on the dual curve, enumerated
  have hinf := globalDualCurveInfinite_rank L hdim hamp n hn hh0 hNS t hg D K hKc (by omega) hdeg
  let e := hinf.natEmbedding
  have hex : ∀ i, ∃ a, a ∈ dualCurve X L t D K ∧ KL.phi X L a = (e i : _) := fun i => (e i).2
  choose a ha using hex
  have hcls : ∀ i, cls (fibreBundle L (a i)) ∈ Faltings.picZero ℂ X ∧
      cls (fibreBundle L (a i)) ≠ 0 := fun i => by
    have := isInvertibleModule_fibreBundle L (a i)
    rw [cls_fibreBundle]
    exact ⟨phi_mem_picZero L (a i), (ha i).1.1⟩
  -- a nonzero homomorphism `P_a ⟶ E` for each, and `q ∘ ψ ≠ 0`
  have hψ : ∀ i, ∃ ψ : fibreBundle L (a i) ⟶ lmE _ s, ψ ≠ 0 := fun i => by
    have := isInvertibleModule_fibreBundle L (a i)
    exact (KernelsPicZero.exists_hom_ne_zero_iff hdim hamp n hn hh0 hNS t D K hKc s hD hs _
      (hcls i).1 (hcls i).2).2 (ha i).1.2
  choose ψ hψ0 using hψ
  have hψq : ∀ i, ψ i ≫ q ≠ 0 := fun i h => by
    have := isInvertibleModule_fibreBundle L (a i)
    have hinj := (KernelsEigen.bijective_rightComp_of_picZero hdim hamp hNS _ (hcls i).1
      (hcls i).2 j q w hS).1
    exact hψ0 i (hinj (h.trans (Linear.rightComp ℂ _ q).map_zero.symm))
  -- a closed point of `C` off all the bad sets
  obtain ⟨ec, hec⟩ := exists_injective_closedPoint (curveOf X L t) (by rw [hg.2]; omega)
  obtain ⟨p, hp⟩ :
      ∃ p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme,
      ∀ i, curveι L t p.1 ∉ SheafOfModules.supp (cokernel (ψ i ≫ q)) := by
    by_contra hcon
    push Not at hcon
    have hc : (⋃ i,
        {p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme |
        curveι L t p.1 ∈ SheafOfModules.supp (cokernel (ψ i ≫ q))}).Countable :=
      Set.countable_iUnion fun i =>
        (finite_setOf_mem_supp_cokernel L t (K - D) (ψ i ≫ q) (hψq i)).countable
    refine not_countable_complex ((hc.preimage hec).mono fun z _ => ?_)
    exact Set.mem_iUnion.2 (hcon (ec z))
  -- at `p` every transpose has a nonzero fibre
  have hfin : (pushedLineBundle L t (K - D)).IsFiniteType :=
    @SheafOfModules.IsCoherent.isFiniteType _ _ _ _ (pushedCoherent X L t (K - D))
  have hθ : ∀ i, (Scheme.Modules.pullback (pointX L t p).left).map
      (toDoubleDual (lmDual _ s) ≫ dualMap (ψ i)) ≠ 0 := fun i => by
    have := isInvertibleModule_fibreBundle L (a i)
    refine pullback_transpose_ne_zero (pointX L t p).left (lmDual _ s) _ (ψ i) ?_
    have h1 := pullback_map_ne_zero (ψ i ≫ q) (pointX L t p).left (curveι L t p.1)
      (pointX_apply L t p) (hp i) (IsLocalRing.closedPoint ℂ)
      ((Scheme.Modules.mem_supp_pushforward_iff (curveι L t) _ p.1
          (curveι L t).isClosedEmbedding.isInducing).2 (mem_supp_of_invertible _ p.1))
    intro h0
    apply h1
    rw [Functor.map_comp]
    erw [h0]
    exact zero_comp
  -- pigeonhole over a basis of the fibre
  have : (lmDual _ s).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have : (lmDual _ s).IsFiniteType := @SheafOfModules.IsCoherent.isFiniteType _ _ _ _ hWc
  have : ((Scheme.Modules.pullback (pointX L t p).left).obj (lmDual _ s)).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
  have := finite_fibreModule ((Scheme.Modules.pullback (pointX L t p).left).obj (lmDual _ s))
  let b := Module.finBasis ℂ
    (Spectral.FibreLine.fibreModule ((Scheme.Modules.pullback (pointX L t p).left).obj
      (lmDual _ s)))
  have hk : ∀ i, ∃ k, ((Scheme.Modules.pullback (pointX L t p).left).map
      (toDoubleDual (lmDual _ s) ≫ dualMap (ψ i))).app ⊤ (b k) ≠ 0 := fun i => by
    by_contra hcon
    push Not at hcon
    apply hθ i
    refine Spectral.FibreMatrix.eq_zero_of_app_top _ _ fun v => ?_
    have hl : (moduleSpecΓFunctor.map ((Scheme.Modules.pullback (pointX L t p).left).map
        (toDoubleDual (lmDual _ s) ≫ dualMap (ψ i)))).hom = 0 := b.ext fun k => hcon k
    exact congrArg (fun l => l v) hl
  choose k hk using hk
  obtain ⟨k₀, hk₀⟩ := Finite.exists_infinite_fiber k
  refine ⟨t, inferInstance, inferInstance, inferInstance, inferInstance, p, b k₀, ?_⟩
  have hsub : (fun i => (e i).1) '' (k ⁻¹' {k₀}) ⊆ KL.phi X L '' {a' |
      ∃ ψ' : fibreBundle L a' ⟶ lmE _ s,
        ((Scheme.Modules.pullback (pointX L t p).left).map
          (toDoubleDual _ ≫ dualMap ψ')).app ⊤ (b k₀) ≠ 0} := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨a i, ⟨ψ i, ?_⟩, (ha i).2⟩
    have := hk i
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hi
    rw [hi] at this
    exact this
  refine Set.Infinite.mono hsub ((Set.infinite_coe_iff.1 hk₀).image ?_)
  intro i _ i' _ hii
  exact e.injective (Subtype.ext hii)

end Main

end AbelianPetri.Rank
