/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.StableSimple
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersectionLeadingTerm
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityComponents
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.Support

/-!
# Rank-zero sheaves have `c₁ · H ≥ 0`

`TorsionDegreeNonneg` is **proved** (`torsionDegreeNonneg`) for `L` ample on a surface.

For `Q` coherent of rank `0` the stalk at the generic point is `0`, so `Supp Q` is a proper closed
subset of the surface and has dimension at most `1`.

* Dimension at most `0`: `c₁ · H = 0` (`degH_eq_zero_of_supp`, Stacks 0AYT (5)).
* Dimension `1`: `c₁(Q) · H = χ(L ⊗ Q) - χ(Q)`, and by Stacks 0BEN
  (`exists_eulerPolynomial_sub_topDimComponents_totalDegree_lt`) this is
  `Σ_Z m_Z ((L|_Z) · Z)` over the one-dimensional integral components `Z` of the support, with
  multiplicities `m_Z > 0`. Each `(L · Z)` is positive by Stacks 0BEV (`intersectionNumber_pos`)
  because `L` is ample.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

/-- `χ` is invariant under isomorphism (no coherence needed). -/
theorem chi_congr (X : Over (Spec (.of ℂ))) {F G : X.left.Modules} (e : F ≅ G) :
    chi X F = chi X G := by
  unfold chi
  exact finsum_congr fun n => by simp only [hi, finrank_cohomologyOverField_eq_of_iso ℂ X.hom e n]

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [IsIntegral X.left] in
/-- **`χ(L ⊗ F) - χ(F) ≥ 0` for `F` with one-dimensional support**: Stacks 0BEN writes it as
`Σ_Z m_Z (L · Z)` over the one-dimensional components `Z` of `Supp F`, and each `(L · Z) > 0`
by Stacks 0BEV. -/
theorem chi_twist_sub_nonneg_of_supp_one [IsProper X.hom]
    (hamp : Scheme.Modules.IsAmple X.left L) {F : X.left.Modules} (hF : F.IsCoherent)
    (hd : topologicalKrullDim (SheafOfModules.supp F) = 1) :
    0 ≤ chi X (Scheme.Modules.tensorProductModule X.left L F) - chi X F := by
  have := hF
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  let Lf : Fin 1 → X.left.Modules := fun _ => L
  have : ∀ j, AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 (Lf j) := fun _ => hA
  obtain ⟨P, hP, hev⟩ :=
    exists_eulerPolynomial_sub_topDimComponents_totalDegree_lt ℂ X.hom Lf F
  have hconst : ∀ x y : Fin 1 → ℚ, MvPolynomial.eval x P = MvPolynomial.eval y P := by
    rcases hP with h | h
    · simp [h]
    · rw [hd] at h
      have h0 : P.totalDegree = 0 := by
        have h' : (P.totalDegree : WithBot ℕ∞) < ((1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
        have := WithBot.coe_lt_coe.1 h'
        exact Nat.lt_one_iff.1 (by exact_mod_cast this)
      intro x y
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0]
      simp
  let n1 : Fin 1 → ℤ := Function.update 0 0 ((0 : Fin 1 → ℤ) 0 + 1)
  have e1 := hev n1
  have e0 := hev 0
  rw [hconst (fun j => (n1 j : ℚ)) (fun j => ((0 : Fin 1 → ℤ) j : ℚ)), e0] at e1
  have : IsNoetherian X.left :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field ℂ X.hom
  have hfin := finite_topDimIntegralSubscheme ℂ X.hom F
  let := Fintype.ofFinite (TopDimIntegralSubscheme F)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at e1
  have hcomp : ∀ Z : TopDimIntegralSubscheme F,
      (0 : ℚ) < (componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 : ℚ) -
        componentTwistEulerCharacteristic ℂ X.hom Lf Z 0 := by
    intro Z
    have hdimZ : topologicalKrullDim Z.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
      rw [Z.2.2.2, hd]; rfl
    have hpos := intersectionNumber_pos ℂ X.hom Z.1.subschemeι 1 hdimZ Lf (fun _ => hamp)
    have hsum : intersectionNumber ℂ X.hom Z.1.subschemeι 1 hdimZ.le Lf =
        ∑ T : Finset (Fin 1), (-1 : ℤ) ^ (1 - T.card) *
          componentTwistEulerCharacteristic ℂ X.hom Lf Z (fun j => if j ∈ T then 1 else 0) := by
      rw [intersectionNumber_eq_sum_eulerCharacteristic]
      exact Finset.sum_congr rfl fun T _ => rfl
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    have hmem : (∅ : Finset (Fin 1)) ∉ ({{0}} : Finset (Finset (Fin 1))) := by decide
    have hz : (fun j : Fin 1 => if j ∈ (∅ : Finset (Fin 1)) then (1 : ℤ) else 0) = 0 := by
      funext j; simp
    have ho : (fun j : Fin 1 => if j ∈ ({0} : Finset (Fin 1)) then (1 : ℤ) else 0) = n1 := by
      funext j; fin_cases j; simp [n1]
    rw [huniv, Finset.sum_insert hmem, Finset.sum_singleton, hz, ho] at hsum
    simp only [Finset.card_empty, Finset.card_singleton] at hsum
    rw [hsum] at hpos
    norm_num at hpos
    have : (0 : ℤ) < componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 -
        componentTwistEulerCharacteristic ℂ X.hom Lf Z 0 := by linarith
    exact_mod_cast this
  have hS : 0 ≤ ∑ Z : TopDimIntegralSubscheme F,
      (Stacks.Chow.sheafMultiplicity F Z.genericPt : ℚ) *
        ((componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 : ℚ) -
          componentTwistEulerCharacteristic ℂ X.hom Lf Z 0) :=
    Finset.sum_nonneg fun Z _ => mul_nonneg
      (by exact_mod_cast (sheafMultiplicity_genericPt_pos ℂ X.hom F Z).le) (hcomp Z).le
  simp only [mul_sub, Finset.sum_sub_distrib] at hS
  have iso1 : twistedSheaf F Lf n1 ≅ Scheme.Modules.tensorProductModule X.left L F :=
    twistedSheafUpdateIso F Lf 0 0 ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso (twistedSheafZeroIso F Lf)).app L ≪≫
      Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace F L
  have h1 : chi X (twistedSheaf F Lf n1) = chi X (Scheme.Modules.tensorProductModule X.left L F) :=
    chi_congr X iso1
  have h0 : chi X (twistedSheaf F Lf 0) = chi X F := chi_congr X (twistedSheafZeroIso F Lf)
  have q : ∀ (G : X.left.Modules) [G.IsCoherent],
      (eulerCharacteristic ℂ X.hom G : ℤ) = chi X G := fun _ _ => rfl
  rw [q, q, h1, h0] at e1
  have : (0 : ℚ) ≤ (chi X (Scheme.Modules.tensorProductModule X.left L F) : ℚ) - chi X F := by
    linarith
  exact_mod_cast this

/-- A dimension below `2` other than `1` is at most `0`. -/
theorem le_zero_of_lt_two_of_ne_one (d : WithBot ℕ∞) (h2 : d < 2) (h1 : d ≠ 1) : d ≤ 0 := by
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h2 (by decide)
    | coe k =>
      have hk' : (k : ℕ∞) < 2 := WithBot.coe_lt_coe.1 h2
      have hk : k < 2 := by exact_mod_cast hk'
      have hk1 : k ≠ 1 := fun h => h1 (by subst h; rfl)
      have : k = 0 := by omega
      subst this
      exact le_rfl

/-- **`TorsionDegreeNonneg` holds** on a surface for an ample `L`. -/
theorem torsionDegreeNonneg [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) :
    TorsionDegreeNonneg X L := by
  intro Q hQ hr
  have hlt := rank_lt_aleph0_of_isCoherent Q hQ
  have hr0 : Scheme.Modules.rank Q = 0 := by
    unfold rk at hr
    rcases Cardinal.toNat_eq_zero.1 hr with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  have hgen : genericPoint X.left ∉ SheafOfModules.supp Q := by
    intro hm
    obtain ⟨a, ha⟩ := hm
    have hs : Subsingleton (Q.presheaf.stalk (genericPoint X.left)) := rank_zero_iff.1 hr0
    exact ha (@Subsingleton.elim _ hs _ _)
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent Q hQ
  have hne : SheafOfModules.supp Q ≠ Set.univ := fun h => hgen (h ▸ Set.mem_univ _)
  have hdlt := topologicalKrullDim_lt_of_isClosed_ne_univ hcl hne (by rw [hdimX]; decide)
  rw [hdimX] at hdlt
  by_cases h1 : topologicalKrullDim (SheafOfModules.supp Q) = 1
  · have := chi_twist_sub_nonneg_of_supp_one L hamp hQ h1
    unfold degH
    rw [hr]
    simpa using this
  · rw [degH_eq_zero_of_supp L hQ hr (le_zero_of_lt_two_of_ne_one _ hdlt h1)]

/-- `SurfaceBackground28` without `TorsionDegreeNonneg`, now a theorem. -/
def SurfaceBackground30 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ PushedDegree X L ∧ CurveQuotientZeroDim X L ∧
    LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ MonoEndIsIso X ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `TorsionDegreeNonneg` proved. -/
theorem mainTheorem_of_30
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground30 X L n) :
    MainTheorem :=
  mainTheorem_of_28 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD, hZ, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hME, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD, hZ, torsionDegreeNonneg L hdim hamp, hE,
      hKer, hImg, hM, hcan, h314, hext, h315, hME, hcount, h1⟩

end AbelianPetri
