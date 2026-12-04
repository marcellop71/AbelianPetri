/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Kodaira
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Exactness
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityComponents

/-!
# Injective endomorphisms of coherent sheaves on the surface are isomorphisms

`MonoEndIsIso` is **proved** (`monoEndIsIso`) on a proper surface with an ample `L`.

The cokernel `Q` of an injective `e : F → F` has `χ(Q ⊗ L^{n₁} ⊗ ⋯ ⊗ L^{n_r}) = 0` for every
twist (twisting is exact and `χ` additive). Such a `Q` is zero (`isZero_of_chi_twist_eq_zero`):
with `d = dim Supp Q`, Stacks 0BEN writes `χ` of the twists as `Σ_Z m_Z χ(Z, ·)` over the
`d`-dimensional components plus a polynomial of total degree `< d`; the `d`-th mixed difference
kills the polynomial (`altSum_eval_indicator_eq_zero`) and turns the rest into
`Σ_Z m_Z (L^d · Z) > 0` (Stacks 0BEV), unless the support is empty.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace AbelianPetri

/-- The `d`-th mixed difference of a polynomial of total degree `< d` in `d` variables
vanishes. -/
theorem altSum_eval_indicator_eq_zero (d : ℕ) (P : MvPolynomial (Fin d) ℚ)
    (hP : P.totalDegree < d) :
    ∑ T : Finset (Fin d), (-1 : ℚ) ^ (d - T.card) *
      eval (fun j => if j ∈ T then (1 : ℚ) else 0) P = 0 := by
  classical
  conv_lhs => rw [P.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hle := MvPolynomial.le_totalDegree hm
  obtain ⟨j, hj⟩ : ∃ j, m j = 0 := by
    by_contra hne
    push Not at hne
    have h1 : ∑ _j : Fin d, 1 ≤ ∑ j, m j :=
      Finset.sum_le_sum fun j _ => Nat.one_le_iff_ne_zero.2 (hne j)
    have h2 : m.sum (fun _ e => e) = ∑ j, m j := Finsupp.sum_fintype _ _ (fun _ => rfl)
    simp at h1
    omega
  let τ : Finset (Fin d) → Finset (Fin d) := fun T => if j ∈ T then T.erase j else insert j T
  have hτ : Function.Involutive τ := by
    intro T
    by_cases hjT : j ∈ T
    · simp [τ, hjT, Finset.insert_erase hjT]
    · simp [τ, hjT, Finset.erase_insert hjT]
  let σ : Finset (Fin d) ≃ Finset (Fin d) := hτ.toPerm τ
  set f : Finset (Fin d) → ℚ := fun T => (-1 : ℚ) ^ (d - T.card) *
      eval (fun j => if j ∈ T then (1 : ℚ) else 0) (monomial m (P.coeff m)) with hf
  have hneg : ∀ T, f (σ T) = - f T := by
    intro T
    have hev : eval (fun i => if i ∈ σ T then (1 : ℚ) else 0) (monomial m (P.coeff m)) =
        eval (fun i => if i ∈ T then (1 : ℚ) else 0) (monomial m (P.coeff m)) := by
      simp only [eval_monomial]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have hij : i ≠ j := fun h => (Finsupp.mem_support_iff.1 hi) (h ▸ hj)
      by_cases hjT : j ∈ T
      · simp [σ, τ, hjT, hij]
      · simp [σ, τ, hjT, hij]
    have hT : T.card ≤ d := by simpa using T.card_le_univ
    have hcard : (-1 : ℚ) ^ (d - (σ T).card) = - (-1 : ℚ) ^ (d - T.card) := by
      by_cases hjT : j ∈ T
      · have hc : (σ T).card + 1 = T.card := by
          simp only [σ, Function.Involutive.coe_toPerm, τ, hjT, ↓reduceIte]
          exact Finset.card_erase_add_one hjT
        rw [show d - (σ T).card = (d - T.card) + 1 by omega, pow_succ]
        ring
      · have hc : (σ T).card = T.card + 1 := by
          simp only [σ, Function.Involutive.coe_toPerm, τ, hjT, ↓reduceIte]
          exact Finset.card_insert_of_notMem hjT
        have hlt : T.card < d := by
          have := (σ T).card_le_univ
          simp at this
          omega
        rw [show d - T.card = (d - (σ T).card) + 1 by omega, pow_succ]
        ring
    simp only [hf, hev, hcard, neg_mul]
  have := Equiv.sum_comp σ f
  simp only [hneg, Finset.sum_neg_distrib] at this
  linarith

variable {X : Over (Spec (.of ℂ))}

/-- **A coherent sheaf all of whose twists by an ample `L` have `χ = 0` is zero.** With
`d = dim Supp Q`, the `d`-th mixed difference of `n ↦ χ(Q ⊗ L^{n₁+⋯+n_d})` is
`Σ_Z m_Z (L^d · Z)` (Stacks 0BEN: the rest has total degree `< d`), and that is positive
(Stacks 0BEV) as soon as the support is nonempty. -/
theorem isZero_of_chi_twist_eq_zero [IsProper X.hom] (hdimX : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (Q : X.left.Modules) (hQ : Q.IsCoherent)
    (h0 : ∀ (r : ℕ) (n : Fin r → ℤ),
      @eulerCharacteristic ℂ _ X.left X.hom _ (twistedSheaf Q (fun _ : Fin r => L) n)
        (@twistedSheaf_isCoherent X.left r Q (fun _ => L) _ hQ n) = 0) :
    IsZero Q := by
  have := hQ
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent Q hQ
  by_cases hemp : SheafOfModules.supp Q = ∅
  · exact Stacks.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty Q hemp
  exfalso
  -- the dimension of the support is a natural number
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim (SheafOfModules.supp Q) = (d : WithBot ℕ∞) := by
    have hle : topologicalKrullDim (SheafOfModules.supp Q) ≤ 2 :=
      hdimX ▸ topologicalKrullDim_subspace_le X.left (SheafOfModules.supp Q)
    have hne : topologicalKrullDim (SheafOfModules.supp Q) ≠ ⊥ := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hemp
      exact Order.krullDim_ne_bot_iff.2
        ⟨⟨closure {(⟨x, hx⟩ : SheafOfModules.supp Q)}, isIrreducible_singleton.closure,
          isClosed_closure⟩⟩
    induction h : topologicalKrullDim (SheafOfModules.supp Q) using WithBot.recBotCoe with
    | bot => exact absurd h hne
    | coe e =>
      induction e using ENat.recTopCoe with
      | top => rw [h] at hle; exact absurd hle (by decide)
      | coe k => exact ⟨k, rfl⟩
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  let Lf : Fin d → X.left.Modules := fun _ => L
  have : ∀ j, AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 (Lf j) := fun _ => hA
  obtain ⟨P, hP, hev⟩ :=
    exists_eulerPolynomial_sub_topDimComponents_totalDegree_lt ℂ X.hom Lf Q
  have hPsum : ∑ T : Finset (Fin d), (-1 : ℚ) ^ (d - T.card) *
      eval (fun j => if j ∈ T then (1 : ℚ) else 0) P = 0 := by
    rcases hP with h | h
    · simp [h]
    · rw [hd] at h
      exact altSum_eval_indicator_eq_zero d P (by exact_mod_cast h)
  have : IsNoetherian X.left :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field ℂ X.hom
  have hfin := finite_topDimIntegralSubscheme ℂ X.hom Q
  let := Fintype.ofFinite (TopDimIntegralSubscheme Q)
  have hne := nonempty_topDimIntegralSubscheme Q hcl hd
  let ind : Finset (Fin d) → Fin d → ℤ := fun T j => if j ∈ T then 1 else 0
  have hev' : ∀ T : Finset (Fin d), eval (fun j => if j ∈ T then (1 : ℚ) else 0) P =
      - ∑ Z : TopDimIntegralSubscheme Q, (Stacks.Chow.sheafMultiplicity Q Z.genericPt : ℚ) *
        (componentTwistEulerCharacteristic ℂ X.hom Lf Z (ind T) : ℚ) := by
    intro T
    have e := hev (ind T)
    rw [h0 d (ind T), finsum_eq_sum_of_fintype] at e
    have hx : (fun j => ((ind T j : ℤ) : ℚ)) = fun j => if j ∈ T then (1 : ℚ) else 0 := by
      funext j; simp [ind]
    rw [hx] at e
    rw [e]; push_cast; ring
  have hcomp : ∀ Z : TopDimIntegralSubscheme Q, 0 < ∑ T : Finset (Fin d),
      (-1 : ℤ) ^ (d - T.card) * componentTwistEulerCharacteristic ℂ X.hom Lf Z (ind T) := by
    intro Z
    have hdimZ : topologicalKrullDim Z.1.subscheme = (d : WithBot ℕ∞) := by rw [Z.2.2.2, hd]
    have hpos := intersectionNumber_pos ℂ X.hom Z.1.subschemeι d hdimZ Lf (fun _ => hamp)
    rw [intersectionNumber_eq_sum_eulerCharacteristic] at hpos
    exact hpos
  have hS : 0 < ∑ Z : TopDimIntegralSubscheme Q,
      (Stacks.Chow.sheafMultiplicity Q Z.genericPt : ℚ) *
        ∑ T : Finset (Fin d), (-1 : ℚ) ^ (d - T.card) *
          (componentTwistEulerCharacteristic ℂ X.hom Lf Z (ind T) : ℚ) := by
    obtain ⟨Z0⟩ := hne
    refine Finset.sum_pos (fun Z _ => mul_pos
      (by exact_mod_cast sheafMultiplicity_genericPt_pos ℂ X.hom Q Z)
      (by exact_mod_cast hcomp Z)) ⟨Z0, Finset.mem_univ _⟩
  simp_rw [hev'] at hPsum
  have : ∑ T : Finset (Fin d), (-1 : ℚ) ^ (d - T.card) *
      -∑ Z : TopDimIntegralSubscheme Q, (Stacks.Chow.sheafMultiplicity Q Z.genericPt : ℚ) *
        (componentTwistEulerCharacteristic ℂ X.hom Lf Z (ind T) : ℚ) =
      - ∑ Z : TopDimIntegralSubscheme Q, (Stacks.Chow.sheafMultiplicity Q Z.genericPt : ℚ) *
        ∑ T : Finset (Fin d), (-1 : ℚ) ^ (d - T.card) *
          (componentTwistEulerCharacteristic ℂ X.hom Lf Z (ind T) : ℚ) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun T _ => ?_
    ring
  linarith

/-- **`MonoEndIsIso` holds** on the abelian surface with an ample `L`: the cokernel `Q` of an
injective endomorphism has `χ(Q ⊗ L^m) = 0` for every twist, so `Q = 0`. -/
theorem monoEndIsIso [IsProper X.hom] (hdimX : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) : MonoEndIsIso X := by
  intro F hF e he
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let S : ShortComplex X.left.Modules := ShortComplex.mk e (cokernel.π e) (cokernel.condition e)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel e }
  have hQc : (cokernel e).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hF hF e
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  have hZ : IsZero (cokernel e) := by
    refine isZero_of_chi_twist_eq_zero hdimX L hamp _ hQc fun r n => ?_
    have h := eulerCharacteristic_twistedSheaf_add_of_shortExact ℂ X.hom (fun _ : Fin r => L)
      (fun G hG m => forall_finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom G hG m)
      hS hF hF hQc n
    simp only [S] at h
    linarith
  have : Epi e := Preadditive.epi_of_isZero_cokernel e hZ
  exact isIso_of_mono_of_epi e

/-- `SurfaceBackground33` without `MonoEndIsIso`. -/
def SurfaceBackground34 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ CurveQuotientZeroDim X L ∧
    LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `MonoEndIsIso` proved. -/
theorem mainTheorem_of_34
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground34 X L n) :
    MainTheorem :=
  mainTheorem_of_33 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hdiv, hBog, hcon, hF, hO, hZ, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hAdj, hdiv, hBog, hcon, hF, hO, hZ, hE, hKer, hImg, hM, hcan, h314, hext, h315,
      monoEndIsIso hdim L hamp, hcount, h1⟩

end AbelianPetri
