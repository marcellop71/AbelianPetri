/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Numerics
import AbelianPetri.DualCurveInfinite
import AbelianPetri.ElementaryModification
import AbelianPetri.Spectral.ChiPowers

/-!
# Numerical invariants of the theta transform, second part

Continues `Theta/Numerics.lean` (same notation). Removes what can be removed cheaply from the
hypotheses of `theta_numerics_pencil`.

## What is proved

* `chi_R2'`, `chi_thetaFunctor_two_unit'`: `χ(KL.R2 X L) = χ(L)²` and `χ(R²Φ(𝒪)) = χ(L)²`
  without `KL.LerayOneRow`, by the project's edge isomorphism `KL.lerayEdgeLinear`.
* `chi_thetaSheaf_eq'`, `degH_thetaSheaf_eq'`: `χ(𝒯) = χ(R¹Φ_N(M)) + h χ(L)²` and
  `deg_H 𝒯 = χ(R¹Φ_{N ⊗ L}(M)) - χ(R¹Φ_N(M))`, with no Leray statement and no hypothesis on
  `R⁰Φ(M)`.
* `pushedSuppDim`: the named statement (S) of `Numerics.lean`.
* `chiOn_pullback_of_cls`, `chi_pushedLineBundle_tens`, `chiPushedTwist`: the named statement (C),
  for a curve of genus `χ(L) + 1`.
* `theta_numerics_of_chi_one`: T2 with no named statement, in terms of the two numbers
  `χ(R¹Φ_N(i_*A))` and `χ(R¹Φ_{N ⊗ L}(i_*A))`.
* `theta_numerics_pencil'`: `theta_numerics_pencil` without (S) and (C).

## What is not proved

* The two numbers `χ(R¹Φ_N(i_*A)) = 0` and `χ(R¹Φ_{N ⊗ L}(i_*A)) = 2n²`. Through
  `theta_numerics_pencil'` they still come from `KL.LerayOneRow`, (A), (B) and the vanishing of
  `R⁰Φ₀(i_*A)`.
* That `χ(𝒯) = χ(X × X, family)` follows from the edge isomorphism: it does not, since `𝒯` is
  supported on a curve and `H¹(X, 𝒯)` need not vanish.
* The genus `g(C) = χ(L) + 1`: a hypothesis of `chiPushedTwist`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

open Stacks.ProjectionFormula (tensorRightInvertible)
open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

attribute [local instance] KernelsDet.ofRank_one

section Edge

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

include hdim in
/-- **`χ(R² pr₁_* Λ) = χ(L)²`, without `KL.LerayOneRow`**: every row of `Λ` along `pr₁` is
acyclic on the base (`R²` has zero-dimensional support, the others vanish), so the project's
proved edge isomorphism `KL.lerayEdgeLinear` applies. -/
theorem chi_R2' (hamp : Scheme.Modules.IsAmple X.left L)
    (hv : KL.MumfordVanish X L) (hs : KL.MumfordRTwoSuppDim X L) :
    chi X (KL.R2 X L) = chi X L ^ 2 := by
  have hc : (KL.RPush (fst X X).left 2 (KL.mumfordBundle X L)).IsCoherent :=
    KL.mumfordRTwoCoherent X L
  have hvan : ∀ p q : ℕ, 0 < p → IsZero (cohomologyOverField ℂ X.hom
      (KL.RPush (fst X X).left q (KL.mumfordBundle X L)) p) := by
    intro p q hp
    by_cases hq : q = 2
    · subst hq
      exact isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ X.hom _ hs p hp
    · exact KL.isZero_cohomologyOverField_of_isZero X.hom (hv q hq) p
  have hedge : ∀ n, hi (X ⊗ X) (KL.mumfordBundle X L) n =
      hi X (KL.RPush (fst X X).left n (KL.mumfordBundle X L)) 0 := by
    intro n
    unfold hi
    have h := KL.lerayEdgeLinear _ _ (fst X X).left X.hom (KL.mumfordBundle X L) hvan n
    rw [KL.fst_left_comp] at h
    exact h
  rw [← KL.chi_mumfordBundle X L hdim hamp (KL.shearChi X L) (KL.chiProduct_holds X L hdim hamp)]
  have h2 : chi X (KL.R2 X L) = hi X (KL.R2 X L) 0 := by
    unfold chi
    rw [finsum_eq_single _ 0 (fun n hn => by
      rw [show hi X (KL.R2 X L) n = 0 from KL.mumfordRTwo_acyclic X L hc hs n (by omega)]; simp)]
    simp
  rw [h2]
  refine (KL.chi_eq_of_concentrated _ _ _ fun n => ?_).symm
  rw [hedge n]
  by_cases h2 : n = 2
  · subst h2; simp; rfl
  · rw [ite_eq_right h2]
    have : Subsingleton (cohomologyOverField ℂ X.hom
        (KL.RPush (fst X X).left n (KL.mumfordBundle X L)) 0) :=
      ModuleCat.isZero_iff_subsingleton.1
        (KL.isZero_cohomologyOverField_of_isZero X.hom (hv n h2) 0)
    exact Module.finrank_zero_of_subsingleton

include hdim in
/-- `χ(R²Φ(𝒪)) = χ(L)²`, without `KL.LerayOneRow`. -/
theorem chi_thetaFunctor_two_unit' (hamp : Scheme.Modules.IsAmple X.left L)
    (hv : KL.MumfordVanish X L) (hs : KL.MumfordRTwoSuppDim X L) :
    chi X ((thetaFunctor L N 2).obj (SheafOfModules.unit X.left.ringCatSheaf)) = chi X L ^ 2 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hc : (KL.R2 X L).IsCoherent := KL.mumfordRTwoCoherent X L
  obtain ⟨e⟩ := AlgebraicGeometry.nonempty_tensorModulesIso_of_topologicalKrullDim_supp_le_zero
    (KL.R2 X L) hs N
  rw [chi_congr X (phiUnitIso (KL.mumfordBundle X L) N 2), ← chi_R2' hdim L hamp hv hs]
  exact chi_congr X e

include hdim in
/-- **`χ(𝒯) = χ(R¹Φ(M)) + h χ(L)²`**, with no Leray statement and no vanishing of `R⁰Φ(M)`: the
exact sequence `0 ⟶ R¹Φ(M) ⟶ 𝒯 ⟶ R²Φ(𝒪^h) ⟶ 0`. -/
theorem chi_thetaSheaf_eq' (hamp : Scheme.Modules.IsAmple X.left L)
    (hv : KL.MumfordVanish X L) (hsR : KL.MumfordRTwoSuppDim X L)
    {M : X.left.Modules} (hM : M.IsCoherent) {h : ℕ} (s : Fin h → M.sections)
    (hepi : Epi (evalMap M s))
    (hs : topologicalKrullDim (_root_.SheafOfModules.supp M) ≤ ((1 : ℕ) : WithBot ℕ∞)) :
    chi X (thetaSheaf L N M s) = chi X ((thetaFunctor L N 1).obj M) + h * chi X L ^ 2 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hS := thetaSheaf_shortExact hdim L N hv hM s hepi hs
  have hχ := chi_add_of_shortExact hS (isCoherent_Phi _ N hM 1) (isCoherent_thetaSheaf L N hM s)
    (isCoherent_Phi _ N (trivialSheaf_isCoherent X.left h) 2)
  have h2 := chi_obj_trivialSheaf (thetaFunctor L N 2) (fun G hG => isCoherent_Phi _ N hG 2) h
  have h3 := chi_thetaFunctor_two_unit' hdim L N hamp hv hsR
  change chi X (thetaSheaf L N M s) = chi X ((thetaFunctor L N 1).obj M) +
    chi X ((thetaFunctor L N 2).obj (trivialSheaf X.left h)) at hχ
  rw [hχ, h2, h3]

include hdim in
/-- **`deg_H 𝒯 = χ(R¹Φ_{N ⊗ L}(M)) - χ(R¹Φ_N(M))`** when `rk 𝒯 = 0`, with no Leray statement. -/
theorem degH_thetaSheaf_eq' (hamp : Scheme.Modules.IsAmple X.left L)
    (hv : KL.MumfordVanish X L) (hsR : KL.MumfordRTwoSuppDim X L)
    {M : X.left.Modules} (hM : M.IsCoherent) {h : ℕ} (s : Fin h → M.sections)
    (hepi : Epi (evalMap M s))
    (hs : topologicalKrullDim (_root_.SheafOfModules.supp M) ≤ ((1 : ℕ) : WithBot ℕ∞))
    (hrk : rk X (thetaSheaf L N M s) = 0) :
    degH X L (thetaSheaf L N M s) =
      chi X ((thetaFunctor L (tens X.left N L) 1).obj M) -
        chi X ((thetaFunctor L N 1).obj M) := by
  unfold degH
  rw [chi_congr X (thetaTwistIso L N 2 (lmDual M s)),
    chi_thetaSheaf_eq' hdim L (tens X.left N L) hamp hv hsR hM s hepi hs,
    chi_thetaSheaf_eq' hdim L N hamp hv hsR hM s hepi hs, hrk]
  push_cast
  ring

end Edge

section Curve

open Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- `i_* 𝒪_C(D)` is supported in `C`. -/
theorem supp_pushedLineBundle_subset :
    _root_.SheafOfModules.supp (pushedLineBundle L t D) ⊆ Set.range (curveι L t).base := by
  intro y hy
  by_contra hyr
  have hcl : IsClosed (Set.range (curveι L t).base) :=
    (curveι L t).isClosedEmbedding.isClosed_range
  let U : X.left.Opens := ⟨_, hcl.isOpen_compl⟩
  obtain ⟨u, hu⟩ := hy
  obtain ⟨V, hV, x, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushedLineBundle L t D).presheaf u
  apply hu
  have hpre : (curveι L t) ⁻¹ᵁ (V ⊓ U) = ⊥ := by
    ext z
    simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hz
    exact hz.2 ⟨z, rfl⟩
  rw [← TopCat.Presheaf.germ_res_apply (pushedLineBundle L t D).presheaf
      (homOfLE (inf_le_left : V ⊓ U ≤ V)) _ (show y ∈ V ⊓ U from ⟨hV, hyr⟩) x,
    eq_zero_of_eq_bot _ hpre
      ((pushedLineBundle L t D).presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op x)]
  exact map_zero _

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **(S) holds**: `dim Supp i_* 𝒪_C(D) ≤ 1`. -/
theorem pushedSuppDim : PushedSuppDim t D := by
  unfold PushedSuppDim
  have hemb := (curveι L t).isClosedEmbedding.isEmbedding
  have h1 : topologicalKrullDim (Set.range (curveι L t).base) =
      topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    (IsHomeomorph.topologicalKrullDim_eq _ hemb.toHomeomorph.isHomeomorph).symm
  have h2 : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      = 1 := IsCurve.topologicalKrullDim_eq_one (k := ℂ) (f := curveOf X L t)
  refine ((Topology.IsEmbedding.inclusion
    (supp_pushedLineBundle_subset L t D)).isInducing.topologicalKrullDim_le).trans ?_
  rw [h1, h2]
  rfl

omit [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
include hdim hamp hNS in
/-- **`deg(Q|_C) = 2 χ(L) k`** for `Q ≡ k L` modulo `Pic⁰` and `C ∈ |L|`, as
`χ(C, Q|_C) - χ(C, 𝒪_C)`: the degree is the intersection number `(Q · L)`. (The case `k = 0`
is `DualCurveInfinite.chiOn_pullback_picZero`, whose proof this follows.) -/
theorem chiOn_pullback_of_cls (Q : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left Q]
    (k : ℤ) (hQ : cls Q - k • cls L ∈ Faltings.picZero ℂ X) :
    chiOn (curveOf X L t) ((Scheme.Modules.pullback (curveι L t)).obj Q) -
      chiOn (curveOf X L t) (SheafOfModules.unit
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf) =
      2 * chi X L * k := by
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := by rw [hdim]; rfl
  have ht := ne_zero_of_isCurve X L hdim t
  have hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme X.left L t) :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero L t ht
  let σ := Stacks.SheafOfModules.sectionsOfTop L t
  have hev : σ.eval (op ⊤) = t := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme X.left L σ
    (isRegularSection_of_eval_top_ne_zero L σ (by rw [hev]; exact ht))).exists
  rw [hev] at e
  have h2 := Faltings.intersectionNumber_eq_invertibleCurveDegree_of_isEffectiveCartierDivisor
    ℂ X.hom hdim Q L (Stacks.RegularSectionSequence.zeroScheme X.left L t) e.symm
  have h3 := β_cls hdim'.le Q L
  have hL : cls L - (1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [one_zsmul, sub_self]; exact zero_mem _
  have h5 := AbelianPetri.Spectral.β_cls_of_cls hdim' L hamp hNS L Q 1 k hL hQ
  rw [β_comm, h3, h2] at h5
  change chiOn (curveOf X L t) ((Scheme.Modules.pullback (curveι L t)).obj Q) -
    chiOn (curveOf X L t) (SheafOfModules.unit _) = _ at h5
  rw [h5]
  ring

include hdim hamp hNS in
/-- **`χ(i_* 𝒪_C(D) ⊗ Q) = χ(i_* 𝒪_C(D)) + 2 χ(L) k`** for `Q ≡ k L` modulo `Pic⁰`. -/
theorem chi_pushedLineBundle_tens (Q : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left Q]
    (k : ℤ) (hQ : cls Q - k • cls L ∈ Faltings.picZero ℂ X) :
    chi X (tens X.left (pushedLineBundle L t D) Q) =
      chi X (pushedLineBundle L t D) + 2 * chi X L * k := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let A : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
    (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)).obj
  have hAinv : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property A :=
    (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)).property
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ A).1 hAinv
  have : IsProper (curveι L t ≫ X.hom) := ‹IsProper (curveOf X L t)›
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (curveOf X L t)).le
  have hr : rk X (pushedLineBundle L t D) = 0 := pushedRankZero_of L hdim t D
  have h := degH_pushforward_rankOne Q (curveι L t) hdimC A (pushedCoherent X L t D) hr
  have hd := chiOn_pullback_of_cls hdim L hamp hNS t Q k hQ
  have hsw : chi X (Scheme.Modules.tensorProductModule X.left Q (pushedLineBundle L t D)) =
      chi X (tens X.left (pushedLineBundle L t D) Q) :=
    chi_congr X (Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace
      Q _)
  have h' : degH X Q (pushedLineBundle L t D) = 2 * chi X L * k := h.trans hd
  unfold degH at h'
  rw [hr, hsw] at h'
  push_cast at h'
  linarith

include hdim hamp hNS in
/-- **(C) holds** when `g(C) = χ(L) + 1`: `χ(i_* 𝒪_C(D) ⊗ Q) = deg D - 3 χ(L)` for `Q ≡ L^∨`. -/
theorem chiPushedTwist (hg : (genus (curveOf X L t) : ℤ) = chi X L + 1) :
    ChiPushedTwist t D := by
  intro _ Q _ hQ
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hQ' : cls Q - (-1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [neg_one_zsmul, sub_neg_eq_add]; exact hQ
  rw [chi_pushedLineBundle_tens hdim L hamp hNS t D Q (-1) hQ', chi_pushedLineBundle L t D, hg]
  ring

end Curve

section Main

open Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

include hdim in
/-- **T2 reduced to two numbers.** With `c₀ = χ(R¹Φ_N(i_*A))` and `c₁ = χ(R¹Φ_{N ⊗ L}(i_*A))`:
`χ(𝒯) = c₀ + 2n²`, `deg_H 𝒯 = c₁ - c₀`, `rk 𝒯 = 0`. No named statement is used; `N` is any
invertible module. The plan's values are `c₀ = 0`, `c₁ = 2n²` (for `N ≡ L^∨`, `deg D = n`). -/
theorem theta_numerics_of_chi_one (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    (s : Fin 2 → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0)
    (c₀ c₁ : ℤ)
    (h₀ : chi X ((thetaFunctor L N 1).obj (pushedLineBundle L t D)) = c₀)
    (h₁ : chi X ((thetaFunctor L (tens X.left N L) 1).obj (pushedLineBundle L t D)) = c₁) :
    chi X (thetaSheaf L N _ s) = c₀ + 2 * (n : ℤ) ^ 2 ∧
      degH X L (thetaSheaf L N _ s) = c₁ - c₀ ∧
      rk X (thetaSheaf L N _ s) = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hv := mumfordVanish hdim L hamp n hn hh0 hNS
  have hsR : KL.MumfordRTwoSuppDim X L :=
    openKLRqSuppFinite_of openKLMumfordBaseChange openKLFinite X hdim L hamp n hn hh0 hNS 2
  have hM : (pushedLineBundle L t D).IsCoherent := pushedCoherent X L t D
  have hS := pushedSuppDim L t D
  have hrk := rk_thetaSheaf_eq_zero hdim L N hM s a₀ ha
  refine ⟨?_, ?_, hrk⟩
  · rw [chi_thetaSheaf_eq' hdim L N hamp hv hsR hM s hepi hS, h₀, hχ]
    push_cast
    ring
  · rw [degH_thetaSheaf_eq' hdim L N hamp hv hsR hM s hepi hS hrk, h₀, h₁]

include hdim in
/-- `Numerics.theta_numerics_pencil` with (S) and (C) discharged; the genus is a hypothesis. -/
theorem theta_numerics_pencil' (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (hL : KL.LerayOneRow) (hA : ChiFamilyDual X L) (hB : ChiFamilyPicZero X L)
    (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (hg : genus (curveOf X L t) = n + 1)
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) (hd : divDeg D = n)
    (s : Fin 2 → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D)))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0) :
    chi X (thetaSheaf L N _ s) = 2 * (n : ℤ) ^ 2 ∧
      degH X L (thetaSheaf L N _ s) = 2 * (n : ℤ) ^ 2 ∧
      rk X (thetaSheaf L N _ s) = 0 := by
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  exact theta_numerics_pencil hdim L N hamp n hn hh0 hNS hL hA hB hN t D hd
    (chiPushedTwist hdim L hamp hNS t D (by rw [hg, hχ]; push_cast; ring))
    (pushedSuppDim L t D) s hepi h0 a₀ ha

end Main

end AbelianPetri.Spectral.Theta
