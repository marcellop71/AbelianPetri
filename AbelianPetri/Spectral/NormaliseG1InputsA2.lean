/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Genus
import AbelianPetri.Spectral.PencilEnd

/-!
# `A₂` is finite for a pencil in general position

`exists_A2_finite_pencil`: for Lazarsfeld–Mukai data with `h⁰(D) = 2`, a pencil `(φ, q)` with
`q ≠ 0`, `φ ∉ ℂ q`, `φ - l q` and `q - l φ` epi for every `l`, there is a finite set `A₂` of
`ℂ`-points containing every `a` with `φ_L(a) ≠ 0` and `dim Hom(P_a, E) ≥ 2`.

The proof is the construction of `A₂` inside `Theta.le_succ_of_normalForms_lmE`, copied (that
file is not changed), with the normal forms supplied by `PencilEnd.exists_normalForms_lmE`.
Nothing is assumed beyond the hypotheses of the statement.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Theta

open FibreLine

attribute [local instance] tpModulesMonoidal

open LaurentPolynomial PencilEndAlgebra PencilFamily PencilChart PencilEndFibre
open PencilEnd PencilEndRestrict SpectralLine NotSquare FibreMatrix
open Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction EigenQuotient
open PencilIncidenceFibres
open Stacks.ProjectionFormula (tensorRightInvertible)

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] KL.Reduced.isInvertibleModule_mumfordBundle KernelsDet.ofRank_one

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`A₂` is finite for a pencil in general position.** -/
theorem exists_A2_finite_pencil (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    ∃ A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X), A₂.Finite ∧
      ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
        2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ s) → a ∈ A₂ := by
  obtain ⟨b₀, f, b₁, f₁, d, h₀, hf, h₁, hf₁, -, -, -, hrel⟩ :=
    exists_normalForms_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg
      hQ h h'
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  -- the twist and the numerics of `𝒯`
  obtain ⟨x₀, -, hχ, hrk, hdegH⟩ := exists_theta_numerics_degH_lmE hdim hamp n hn hh0 hNS t D K
    hKc s hD hs h2 j q w hS φ hq hφ hdeg hg
  have := isInvertibleModule_twistN L x₀
  -- the point off the curve, its two-step extension and the line matrix there
  obtain ⟨x, hx, U, hxU, hU, E, e₁, eκ, hE⟩ :=
    exists_point_off_curve_twoStep hdim L hamp n hn hh0 hNS t
  let x' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X := Over.homMk x hx
  obtain ⟨b, hN⟩ := exists_basis_lineMatrix_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w
    hS φ hq hφ hdeg hg hQ h h' b₀ f b₁ f₁ d h₀ hf h₁ hf₁ hrel x hx U hxU (hU (K - D))
  have hE' : ∀ (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M],
      cls M ∈ Faltings.picZero ℂ X →
      ∀ w' : pointSheaf X x' ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃,
        Epi ((Phi X (KL.mumfordBundle X L) (twistN L x₀) 0).map w') →
        ¬ IsZero ((Phi X (KL.mumfordBundle X L) (twistN L x₀) 2).obj M) →
        sectionU X (KL.mumfordBundle X L) (twistN L x₀) E e₁ M w' ≠ 0 :=
    fun M _ hM w' hw' => ((hE (twistN L x₀) M hM).2.2.2 w' hw').2
  -- directions with `p_v ≠ 0`
  obtain ⟨B₂, hB₂⟩ := exists_vector_roots _ f d hN.2.1 hN.1 hN.2.2.1 hN.2.2.2.2.2.2
    hN.2.2.2.2.2.1 ∅
  have hpv : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 / v 0 ∉ B₂ →
      pv (lineMatrix φ q x hx U hxU (hU (K - D)) hQ h h' b
        (endLin (R := Polynomial ℂ) _ (b₀ 1))) v ≠ 0 := by
    intro v hv0 hvB h0
    have := (hB₂ v hv0 hvB).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact absurd hN.2.2.2.2.1 (by omega)
  -- the section attached to a direction
  have hcls : cls (twistN L x₀) - (-1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [cls_twistN, neg_one_smul, sub_neg_eq_add, show -cls L - KL.phi X L x₀ + cls L =
      -KL.phi X L x₀ by abel]
    exact (Faltings.picZero ℂ X).neg_mem (phi_mem_picZero L x₀)
  have hκ : (pointSheaf X x').IsCoherent := isCoherent_pointSheaf X x'
  have key : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 / v 0 ∉ B₂ →
      ∃ w' : pointSheaf X x' ⟶ (tensorRightInvertible X.left (lmDual _ s)).obj E.S₂.X₃,
        KillsLine x (lmDual _ s) (b.equivFun.symm v) w' ∧
        (_root_.SheafOfModules.supp (Limits.image (sectionU X (KL.mumfordBundle X L)
          (twistN L x₀) E e₁ (lmDual _ s) w') : X.left.Modules)).Infinite ∧
        ∀ a ∈ KL.kernelSet X L, ∀ y : X.left,
          (translate X a).left y ∈ _root_.SheafOfModules.supp (Limits.image (sectionU X
            (KL.mumfordBundle X L) (twistN L x₀) E e₁ (lmDual _ s) w') : X.left.Modules) ↔
          y ∈ _root_.SheafOfModules.supp (Limits.image (sectionU X
            (KL.mumfordBundle X L) (twistN L x₀) E e₁ (lmDual _ s) w') : X.left.Modules) := by
    intro v hv0 hvB
    have hvv : b.equivFun.symm v ≠ 0 := by
      intro h0
      apply hv0
      have := congrArg b.equivFun h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at this
      rw [this, Pi.zero_apply]
    obtain ⟨t₀, -, htiff⟩ := exists_fibre_kill_iff x (lmDual _ s) b (b.equivFun.symm v) hvv
    refine ⟨pointW x' (lmDual _ s) t₀ ≫ (tensorRightInvertible X.left (lmDual _ s)).map eκ.inv,
      ?_, ?_, fun a ha y => ?_⟩
    · refine killsLine_comp_iso eκ.symm fun P _ ψ hfib => ?_
      exact (pointW_comp x' (toDoubleDual _ ≫ dualMap ψ) t₀).trans
        ((congrArg (pointW x' _) ((htiff P ψ).1 hfib)).trans (pointW_zero x' _))
    · exact supp_image_sectionU_infinite hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ
        hq hφ hdeg hg hQ h h' x' U hxU (hU (K - D)) b₀ f h₀ hf b d hN (twistN L x₀) E e₁ eκ hE'
        v t₀ htiff (hpv v hv0 hvB)
    · exact translate_mem_supp_image_sectionU L (twistN L x₀) a ha
        (nonempty_pullback_translate_iso_of_mem L (twistN L x₀) a ha (-1) hcls) E e₁ hκ _ y
  -- the section `u₀` of an auxiliary direction and the finite set `A₂`
  have := isInvertibleModule_phi_zero_pointSheaf x' L (twistN L x₀)
  have hP : cls ((thetaFunctor L (twistN L x₀) 0).obj (pointSheaf X x')) ∈
      Faltings.picZero ℂ X := by
    rw [cls_phi_zero_pointSheaf x' L (twistN L x₀), cls_twistN,
      show cls L + KL.phi X L x' + (-cls L - KL.phi X L x₀) =
        KL.phi X L x' - KL.phi X L x₀ by abel]
    exact sub_mem (phi_mem_picZero L x') (phi_mem_picZero L x₀)
  obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset B₂
  obtain ⟨w₀, -, hinf₀, hinv₀⟩ := key ![1, s₀] one_ne_zero (by simpa using hs₀)
  obtain ⟨A₂, hA₂, hA⟩ := exists_A2_finite_lmE (twistN L x₀) hdim hamp n hn hh0 hNS t D s hs hP
    (sectionU X (KL.mumfordBundle X L) (twistN L x₀) E e₁ (lmDual _ s) w₀) hrk hdegH hinf₀
    hinv₀
  exact ⟨A₂, hA₂, hA⟩

end AbelianPetri.Spectral.Theta
