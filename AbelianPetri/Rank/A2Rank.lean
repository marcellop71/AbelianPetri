/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Genus
import AbelianPetri.Rank.ThetaRank

/-!
# `A₂` finite in every rank, from one good evaluation point

Higher rank, plan k = 2, §1.3 (the `birational` clause of `IsGonal`). Setting of
`Rank/ThetaRank.lean`: `X` an abelian surface over `ℂ`, `NS(X) = ℤ[L]`, `h⁰(L) = n ≥ 2`,
`C = Z(t) ∈ |L|` smooth of genus `n + 1`, `A = 𝒪_C(D)` base-point-free of degree `n` with
`h⁰(A) = r + 1` arbitrary, `𝒲 = lmDual`, `E = 𝒲^∨ = lmE`, a second homomorphism `φ ∉ ℂ q`,
`A₂ = {a | φ_L(a) ≠ 0, dim Hom(P_a, E) ≥ 2}`.

`Theta.exists_A2_finite_lmE` proves `A₂` finite from a section `u : P → 𝒯` (`P ∈ Pic⁰`
invertible) with `rk 𝒯 = 0`, `deg_H 𝒯 ≤ 2n²` and `supp (im u)` infinite and `K(L)`-stable. In
rank `r` the numbers are `Rank.exists_theta_numerics_degH_lmE_rank`, and `K(L)`-stability holds
for every section of the form `u_𝒲(w)` (`Theta.translate_mem_supp_image_sectionU`). For pencils
the infinite support came from the normal forms of `End(ker)`, which need `h⁰(A) = 2`. Here it
comes from a rank-free mechanism, the second half of `Theta.exists_point_supp_image_of_not_eigen`:

* `exists_mem_supp_image_sectionU_of_eval`: let `x` be a `ℂ`-point with a two-step extension
  (`Theta.exists_twoStep_point`), `t₀ ∈ 𝒲(x)` and `u = u_𝒲(w(t₀))`. If `θ : 𝒲 → P_a^∨` has
  `θ(x)(t₀) ≠ 0`, then `supp (im u)` contains a point `b` with `φ_L(b) = φ_L(a)`. (Naturality
  (N1) turns `u ≫ Φ²(θ)` into `u_{P_a^∨}(θ(x) t₀)`, nonzero by (N2); a nonzero map from
  `im u` into `Φ²(P_a^∨)`, which is supported over `-[P_a^∨] = φ_L(a)`, meets that support.)

So `supp (im u)` is infinite as soon as infinitely many classes `φ_L(a)` carry a
`ψ : P_a → E` with `ψ^∨(x)(t₀) ≠ 0`. That is the hypothesis `GoodEvalPoint` below.

## Proved here

* `exists_mem_supp_image_sectionU_of_eval` (any finite locally free `𝒲`, any twist `N`).
* `supp_image_sectionU_infinite_of_eval`: the support of the image is infinite under that
  condition on infinitely many classes.
* **`exists_A2_finite_lmE_rank_of_goodEvalPoint`**: in rank `r`, `GoodEvalPoint` gives the
  hypothesis `hA2` of `Rank.finite_twoEigen_classes_of_A2`, in exactly that shape.

## NOT proved here

* `GoodEvalPoint` itself. On paper it holds (for every `A`, with `t' = t`): `ψ ↦ q ∘ ψ`
  identifies `Hom(P_a, E)` with `H⁰(C, B ⊗ P_a⁻¹)`, `B = K_C - A` (`KernelsPicZero`); a point
  `p ∈ C` is bad only if it is a zero of the section `σ_a` for all but finitely many classes `a`
  of the dual curve, and the incidence `{(p, a) : σ_a(p) = 0}` is a curve with finite fibres
  over the dual curve, so only finitely many `p` are bad; at a good `p` a basis vector `t₀` of
  `𝒲(p)` works for infinitely many classes (pigeonhole). The Lean proof would need the
  dimension of that incidence and the infinitude of the closed points of `C`.
* Unconditional finiteness of `A₂` in rank `r` (true on paper: `A₂` is the singular locus of the
  integral curve `D_B` off `0`, paper `prop:fm` (1); or: if `D_B` were singular along a curve
  `Γ`, `D_B ≥ 2Γ` would contradict that its class `Ĥ` is primitive in `NS(X̂) = ℤ Ĥ`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open Stacks.ProjectionFormula (tensorRightInvertible)
open KLVanish ExceptionalCurveContraction DegDiv DualCurveInfinite Spectral.Theta
open Stacks.Zeta

attribute [local instance] tpModulesMonoidal
attribute [local instance] AlgebraicGeometry.modulesLinear
attribute [local instance] KL.Reduced.isInvertibleModule_mumfordBundle KernelsDet.ofRank_one

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

section Eval

/-- **One class in the support of `im u_𝒲(w(t₀))`.** `x₀` a `ℂ`-point with a two-step extension
`E` (`E.S₂.X₃ ≅ k(x₀)`) satisfying the nonvanishing `hE` of `Theta.exists_twoStep_point`,
`t₀ ∈ 𝒲(x₀)`. If `θ : 𝒲 ⟶ P_a^∨` has `θ(x₀)(t₀) ≠ 0`, some `ℂ`-point `b` with
`φ_L(b) = φ_L(a)` lies in the support of the image of `u_𝒲(w(t₀))`. -/
theorem exists_mem_supp_image_sectionU_of_eval (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (N : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (W : X.left.Modules) [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} W] (hW : W.IsCoherent)
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (eκ : E.S₂.X₃ ≅ pointSheaf X x₀)
    (hE : ∀ (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M],
      cls M ∈ Faltings.picZero ℂ X →
      ∀ w' : pointSheaf X x₀ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃,
        Epi ((Phi X (KL.mumfordBundle X L) N 0).map w') →
        ¬ IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj M) →
        sectionU X (KL.mumfordBundle X L) N E e₁ M w' ≠ 0)
    (t₀ : Γ((Scheme.Modules.pullback x₀.left).obj W, ⊤))
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (θ : W ⟶ dualSheaf (fibreBundle L a))
    (hθt : ((Scheme.Modules.pullback x₀.left).map θ).app ⊤ t₀ ≠ 0) :
    ∃ b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L b = KL.phi X L a ∧
      pointOf X b ∈ _root_.SheafOfModules.supp (Limits.image (sectionU X (KL.mumfordBundle X L)
        N E e₁ W (pointW x₀ W t₀ ≫ (tensorRightInvertible X.left W).map eκ.inv)) :
          X.left.Modules) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let M := dualSheaf (fibreBundle L a)
  have := isInvertibleModule_dualSheaf_fibreBundle L a
  obtain ⟨hM0, hMa⟩ := dualSheaf_fibreBundle_matching L a
  have hMc : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left M
  let F := tensorRightInvertible X.left W
  let F' := tensorRightInvertible X.left M
  let w₀ := pointW x₀ W t₀ ≫ F.map eκ.inv
  have hw' : w₀ ≫ (tensorRightMap θ).app E.S₂.X₃ =
      pointW x₀ M (((Scheme.Modules.pullback x₀.left).map θ).app ⊤ t₀) ≫ F'.map eκ.inv := by
    have hc := pointW_comp x₀ θ t₀
    rw [Category.assoc, (tensorRightMap θ).naturality eκ.inv, ← Category.assoc, hc]
    rfl
  have hiso : IsIso (w₀ ≫ (tensorRightMap θ).app E.S₂.X₃) := by
    rw [hw']
    have := isIso_pointW x₀ M _ hθt
    exact IsIso.comp_isIso
  have hepi : Epi ((Phi X (KL.mumfordBundle X L) N 0).map
      (w₀ ≫ (tensorRightMap θ).app E.S₂.X₃)) := by
    have : IsIso ((Phi X (KL.mumfordBundle X L) N 0).map
        (w₀ ≫ (tensorRightMap θ).app E.S₂.X₃)) := Functor.map_isIso _ _
    infer_instance
  have hmem := (mem_supp_thetaFunctor_iff_of_picZero hdim L N hamp hNS M hM0 a
    (IsLocalRing.closedPoint ℂ)).2 hMa
  have hnz : ¬ IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj M) := by
    intro hz
    obtain ⟨g, hg⟩ := hmem
    refine hg ?_
    have h1 : stalkHom (𝟙 ((Phi X (KL.mumfordBundle X L) N 2).obj M)) _ g =
        stalkHom (0 : (Phi X (KL.mumfordBundle X L) N 2).obj M ⟶ _) _ g := by
      rw [hz.eq_of_src (𝟙 _) 0]
    rw [stalkHom_id, stalkHom_zero] at h1
    exact h1
  have hsec := hE M hM0 _ hepi hnz
  rw [← sectionU_naturality] at hsec
  let uu := sectionU X (KL.mumfordBundle X L) N E e₁ W w₀
  have hκ : ((Phi X (KL.mumfordBundle X L) N 0).obj (pointSheaf X x₀)).IsCoherent :=
    isCoherent_Phi _ N (isCoherent_pointSheaf X x₀) 0
  have hT : ((Phi X (KL.mumfordBundle X L) N 2).obj W).IsCoherent :=
    isCoherent_Phi _ N hW 2
  have hcok : (cokernel uu).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hκ hT uu
  have hIm : (Limits.image uu : X.left.Modules).IsCoherent :=
    AlgebraicGeometry.GroupoidScheme.isCoherent_of_iso (Abelian.imageIsoImage uu)
      (@SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hcok (cokernel.π uu))
  have hg0 : Limits.image.ι uu ≫ (Phi X (KL.mumfordBundle X L) N 2).map θ ≠ 0 := fun h0 =>
    hsec (by
      change uu ≫ (Phi X (KL.mumfordBundle X L) N 2).map θ = 0
      rw [← Limits.image.fac uu, Category.assoc, h0, comp_zero])
  obtain ⟨b', hb1, hb2⟩ := exists_pointOf_supp_of_ne_zero hIm (isCoherent_Phi _ N hMc 2) _ hg0
  have hb' := (mem_supp_thetaFunctor_iff_of_picZero hdim L N hamp hNS M hM0 b'
    (IsLocalRing.closedPoint ℂ)).1 hb2
  refine ⟨b', ?_, hb1⟩
  rw [← hMa] at hb'
  exact add_left_cancel hb'

/-- **The image of `u_𝒲(w(t₀))` has infinite support** as soon as infinitely many classes
`φ_L(a)` carry some `θ : 𝒲 ⟶ P_a^∨` with `θ(x₀)(t₀) ≠ 0`. -/
theorem supp_image_sectionU_infinite_of_eval (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (N : X.left.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (W : X.left.Modules) [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} W] (hW : W.IsCoherent)
    (x₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (eκ : E.S₂.X₃ ≅ pointSheaf X x₀)
    (hE : ∀ (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M],
      cls M ∈ Faltings.picZero ℂ X →
      ∀ w' : pointSheaf X x₀ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃,
        Epi ((Phi X (KL.mumfordBundle X L) N 0).map w') →
        ¬ IsZero ((Phi X (KL.mumfordBundle X L) N 2).obj M) →
        sectionU X (KL.mumfordBundle X L) N E e₁ M w' ≠ 0)
    (t₀ : Γ((Scheme.Modules.pullback x₀.left).obj W, ⊤))
    (hinf : (KL.phi X L '' {a | ∃ θ : W ⟶ dualSheaf (fibreBundle L a),
      ((Scheme.Modules.pullback x₀.left).map θ).app ⊤ t₀ ≠ 0}).Infinite) :
    (_root_.SheafOfModules.supp (Limits.image (sectionU X (KL.mumfordBundle X L)
        N E e₁ W (pointW x₀ W t₀ ≫ (tensorRightInvertible X.left W).map eκ.inv)) :
          X.left.Modules)).Infinite := by
  intro hfin
  refine hinf (((hfin.preimage (KL.pointOf_injective X).injOn).image (KL.phi X L)).subset ?_)
  rintro c ⟨a, ⟨θ, hθ⟩, rfl⟩
  obtain ⟨b, hb, hmem⟩ := exists_mem_supp_image_sectionU_of_eval hdim hamp hNS N W hW x₀ E e₁ eκ
    hE t₀ a θ hθ
  exact ⟨b, hmem, hb⟩

end Eval

section LM

/-- **A good evaluation point** for the Lazarsfeld–Mukai data: a closed point `p` of a smooth
curve `Z(t') ∈ |L|` (possibly `C` itself) and a vector `t₀ ∈ 𝒲(p)` such that infinitely many
classes `φ_L(a)` carry a `ψ : P_a ⟶ E` with `ψ^∨(p)(t₀) ≠ 0`. -/
def GoodEvalPoint (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    {D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) : Prop :=
  ∃ (t' : Γ(L, ⊤)) (_ : IsProper (curveOf X L t')) (_ : Smooth (curveOf X L t'))
    (_ : IsCurve ℂ (curveOf X L t'))
    (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme)
    (p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t').subscheme)
    (t₀ : Γ((Scheme.Modules.pullback (pointX L t' p).left).obj (lmDual _ s), ⊤)),
    (KL.phi X L '' {a | ∃ ψ : fibreBundle L a ⟶ lmE _ s,
      ((Scheme.Modules.pullback (pointX L t' p).left).map
        (toDoubleDual _ ≫ dualMap ψ)).app ⊤ t₀ ≠ 0}).Infinite

/-- **`A₂` is finite in rank `r`, given a good evaluation point.** The conclusion is the
hypothesis `hA2` of `Rank.finite_twoEigen_classes_of_A2`, verbatim. -/
theorem exists_A2_finite_lmE_rank_of_goodEvalPoint (hdim : topologicalKrullDim X.left = 2)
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
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (hgood : GoodEvalPoint t s) :
    ∃ A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X), A₂.Finite ∧
      ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
        2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ s) → a ∈ A₂ := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hW : (lmDual _ s).IsCoherent := isCoherent_lmDual (pushedCoherent X L t D) s
  -- the twist and the numerics of `𝒯` in rank `r`
  obtain ⟨x₀, -, -, hrk, hdegH⟩ := exists_theta_numerics_degH_lmE_rank hdim hamp n hn hh0 hNS t D
    K hKc s hD hs hpos j q w hS φ hq hφ hdeg hg
  have := isInvertibleModule_twistN L x₀
  -- the good point, its two-step extension
  obtain ⟨t', _, _, _, _, p, t₀, hinf⟩ := hgood
  obtain ⟨K', hK'⟩ := exists_isCanonicalDivisor (curveOf X L t')
  obtain ⟨E, e₁, eκ, hE⟩ := exists_twoStep_point hdim L hamp hNS t' n hh0 K' hK' p
  let x' := pointX L t' p
  have hE' : ∀ (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M],
      cls M ∈ Faltings.picZero ℂ X →
      ∀ w' : pointSheaf X x' ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃,
        Epi ((Phi X (KL.mumfordBundle X L) (twistN L x₀) 0).map w') →
        ¬ IsZero ((Phi X (KL.mumfordBundle X L) (twistN L x₀) 2).obj M) →
        sectionU X (KL.mumfordBundle X L) (twistN L x₀) E e₁ M w' ≠ 0 :=
    fun M _ hM w' hw' => ((hE (twistN L x₀) M hM).2.2.2 w' hw').2
  let u := sectionU X (KL.mumfordBundle X L) (twistN L x₀) E e₁ (lmDual _ s)
    (pointW x' (lmDual _ s) t₀ ≫ (tensorRightInvertible X.left (lmDual _ s)).map eκ.inv)
  -- infinite support
  have hinf' : (_root_.SheafOfModules.supp (Limits.image u : X.left.Modules)).Infinite := by
    refine supp_image_sectionU_infinite_of_eval hdim hamp hNS (twistN L x₀) (lmDual _ s) hW x'
      E e₁ eκ hE' t₀ (hinf.mono ?_)
    rintro c ⟨a, ⟨ψ, hψ⟩, rfl⟩
    exact ⟨a, ⟨_, hψ⟩, rfl⟩
  -- `K(L)`-stable support
  have hcls : cls (twistN L x₀) - (-1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [cls_twistN, neg_one_smul, sub_neg_eq_add, show -cls L - KL.phi X L x₀ + cls L =
      -KL.phi X L x₀ by abel]
    exact (Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L x₀)
  have hκ : (pointSheaf X x').IsCoherent := isCoherent_pointSheaf X x'
  have hinv : ∀ b ∈ KL.kernelSet X L, ∀ y : X.left,
      (translate X b).left y ∈ _root_.SheafOfModules.supp (Limits.image u : X.left.Modules) ↔
        y ∈ _root_.SheafOfModules.supp (Limits.image u : X.left.Modules) := fun b hb y =>
    translate_mem_supp_image_sectionU L (twistN L x₀) b hb
      (nonempty_pullback_translate_iso_of_mem L (twistN L x₀) b hb (-1) hcls) E e₁ hκ _ y
  -- the source `𝒫′ = Φ⁰(k(x'))` has class in `Pic⁰`
  have := isInvertibleModule_phi_zero_pointSheaf x' L (twistN L x₀)
  have hP : cls ((thetaFunctor L (twistN L x₀) 0).obj (pointSheaf X x')) ∈
      Faltings.picZero ℂ X := by
    rw [cls_phi_zero_pointSheaf x' L (twistN L x₀), cls_twistN,
      show cls L + KL.phi X L x' + (-cls L - KL.phi X L x₀) =
        KL.phi X L x' - KL.phi X L x₀ by abel]
    exact sub_mem (phi_mem_picZero L x') (phi_mem_picZero L x₀)
  exact exists_A2_finite_lmE (twistN L x₀) hdim hamp n hn hh0 hNS t D s hs hP u hrk hdegH hinf'
    hinv

end LM

end AbelianPetri.Rank
