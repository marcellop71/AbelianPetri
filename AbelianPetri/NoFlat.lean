/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LMStability
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper

/-!
# No flat subsheaf in `E^∨_{C,A}`

`LMNoFlatSubsheaf` derived (`lmNoFlatSubsheaf_of`) from five standard statements:

* `TrivialSemistable`: `𝒪_X^m` is μ_H-semistable, so a subsheaf has `c₁ · H ≤ 0`;
* `FlatInTrivial`: a subsheaf `G ⊆ 𝒪_X^m` with `c₁(G) · H = 0` lies in a trivial subsheaf
  `𝒪_X^k → 𝒪_X^m` with `k = rk G` (its saturation is `W ⊗ 𝒪_X`, by the determinant argument
  of `AbelianPetri.LMStability`; only this weaker form is used);
* `H0Detects`: a coherent `F` with `H⁰(F) = 0` has no nonzero map from `𝒪_X^k`; **proved**
  for `X` proper (`h0Detects`: Serre finiteness, `H⁰ = Γ(X, F)`, `SheafOfModules.freeHomEquiv`);
* `KernelToCurve`: the kernel of a nonzero `𝒪_X^k → i_* A` is coherent of rank `k` with
  `c₁ · H = -C · H = -H²` (its image is `i_*` of a nonzero subsheaf of `A`, `C` irreducible);
* `SameRankSubsheaf`: a subsheaf of the same rank has smaller or equal `c₁ · H` (the quotient
  is torsion, of effective `c₁`).

The proof: if `G ⊆ E^∨ ⊆ 𝒪^h` had `c₁(G)·H ≥ 0`, it would have `c₁(G)·H = 0` and lie in some
`j : 𝒪^k → 𝒪^h` with `k = rk G`. The composite `𝒪^k → i_* A` is nonzero, as otherwise `j`
lands in `E^∨`, which has no sections. So `G` lies in its kernel, of the same rank and
`c₁ · H = -H² < 0`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Zeta

namespace AbelianPetri

/-- A zero sheaf has rank `0`. -/
theorem rk_eq_zero_of_isZero {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {F : X.left.Modules}
    (h : IsZero F) : rk X F = 0 := by
  have hz : ∀ (U : X.left.Opensᵒᵖ) (a : F.presheaf.obj U), a = 0 := by
    intro U a
    have h1 : (𝟙 F : F ⟶ F) = 0 := h.eq_of_src _ _
    exact congrArg (fun φ : F ⟶ F => (φ.val.app U).hom a) h1
  have : Subsingleton (F.presheaf.stalk (genericPoint X.left)) := by
    constructor; intro a b
    obtain ⟨U, hU, x, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf a
    obtain ⟨V, hV, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf b
    rw [hz _ x, hz _ y, map_zero, map_zero]
  unfold rk Scheme.Modules.rank
  rw [rank_subsingleton']
  simp

section Statements

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- `𝒪_X^m` is μ_H-semistable (of slope `0`). -/
def TrivialSemistable : Prop :=
  ∀ (m : ℕ) (G : X.left.Modules) (ι : G ⟶ trivialSheaf X.left m), Mono ι → G.IsCoherent →
    degH X L G ≤ 0

/-- A subsheaf of `𝒪_X^m` with `c₁ · H = 0` lies in a trivial subsheaf of the same rank. -/
def FlatInTrivial : Prop :=
  ∀ (m : ℕ) (G : X.left.Modules) (ι : G ⟶ trivialSheaf X.left m), Mono ι → G.IsCoherent →
    degH X L G = 0 →
    ∃ (k : ℕ) (j : trivialSheaf X.left k ⟶ trivialSheaf X.left m) (g : G ⟶ trivialSheaf X.left k),
      g ≫ j = ι ∧ k = rk X G

/-- `H⁰(F) = 0` for a coherent `F`: no nonzero map `𝒪_X^k → F`. -/
def H0Detects : Prop :=
  ∀ F : X.left.Modules, F.IsCoherent → hi X F 0 = 0 →
    ∀ (k : ℕ) (φ : trivialSheaf X.left k ⟶ F), φ = 0

/-- The kernel of a nonzero `𝒪_X^k → i_* 𝒪_C(D)` is coherent of rank `k`, with
`c₁ · H = -H² = -2χ(H)`. -/
def KernelToCurve : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (k : ℕ) (φ : trivialSheaf X.left k ⟶ pushedLineBundle L t D), φ ≠ 0 →
    (kernel φ).IsCoherent ∧ rk X (kernel φ) = k ∧ degH X L (kernel φ) = -(2 * chi X L)

/-- A coherent subsheaf of the same rank has smaller or equal `c₁ · H`. -/
def SameRankSubsheaf : Prop :=
  ∀ (G K : X.left.Modules) (ι : G ⟶ K), Mono ι → G.IsCoherent → K.IsCoherent →
    rk X G = rk X K → degH X L G ≤ degH X L K

end Statements

/-- `H0Detects` holds on a scheme proper over `ℂ`. -/
theorem h0Detects {X : Over (Spec (.of ℂ))} [IsIntegral X.left] [IsProper X.hom] :
    H0Detects X := by
  intro F hF h0 k φ
  have hfd : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom F 0) :=
    @finiteDimensional_cohomologyOverField_of_isProper ℂ _ X.left X.hom _ F hF 0
  have hsub : Subsingleton (cohomologyOverField ℂ X.hom F 0) := Module.finrank_zero_iff.mp h0
  have hΓ : Subsingleton
      ((SheafOfModules.evaluation X.left.ringCatSheaf (op (⊤ : X.left.Opens))).obj F) :=
    (cohomologyOverFieldZeroIsoSections ℂ X.hom F).symm.toLinearEquiv.injective.subsingleton
  have hsec : Subsingleton F.sections := by
    constructor
    intro a b
    apply Subtype.ext
    funext U
    have f : op (⊤ : X.left.Opens) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
    rw [← a.2 f, ← b.2 f]
    exact congrArg _ (hΓ.elim (a.1 _) (b.1 _))
  apply F.freeHomEquiv.injective
  funext i
  exact Subsingleton.elim _ _


/-- **`E^∨_{C,A}` has no flat subsheaf**, from the standard statements. -/
theorem lmNoFlatSubsheaf_of {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L] (hpos : 0 < chi X L)
    (hT : TrivialSemistable X L) (hF : FlatInTrivial X L) (hH : H0Detects X)
    (hK : KernelToCurve X L) (hS : SameRankSubsheaf X L) : LMNoFlatSubsheaf X L := by
  intro t _ _ _ _ D s hLM hcohE G ι hι hG hrk
  by_contra hge
  push Not at hge
  let κ : lmDual _ s ⟶ trivialSheaf X.left _ := kernel.ι (evalMap _ s)
  have hκm : Mono κ := equalizer.ι_mono
  have hκe : κ ≫ evalMap (pushedLineBundle L t D) s = 0 :=
    kernel.condition (evalMap (pushedLineBundle L t D) s)
  have hκ : Mono (ι ≫ κ) := mono_comp _ _
  have h0 : degH X L G = 0 := le_antisymm (hT _ G (ι ≫ κ) hκ hG) hge
  obtain ⟨k, j, g, hgj, hk⟩ := hF _ G (ι ≫ κ) hκ hG h0
  have hgm : Mono g := by
    have : Mono (g ≫ j) := hgj ▸ hκ
    exact mono_of_mono g j
  by_cases hφ : j ≫ evalMap _ s = 0
  · have hj : j = kernel.lift _ j hφ ≫ κ := (kernel.lift_ι _ _ _).symm
    rw [hH (lmDual _ s) hcohE hLM.2 k (kernel.lift _ j hφ)] at hj
    have hj0 : j = 0 := hj.trans zero_comp
    have hz : ι ≫ κ = 0 := by rw [← hgj, hj0, comp_zero]
    have := rk_eq_zero_of_isZero (IsZero.of_mono_eq_zero _ hz)
    omega
  · obtain ⟨hKcoh, hKrk, hKdeg⟩ := hK t D k _ hφ
    have hg0 : g ≫ (j ≫ evalMap _ s) = 0 := by
      have h1 : (g ≫ j) ≫ evalMap _ s = 0 := by
        rw [hgj]; exact (Category.assoc ι κ _).trans (by rw [hκe]; exact comp_zero)
      exact (Category.assoc g j _).symm.trans h1
    have hg' : Mono (kernel.lift _ g hg0) := by
      have : Mono (kernel.lift _ g hg0 ≫ kernel.ι _) := by rw [kernel.lift_ι]; exact hgm
      exact mono_of_mono _ (kernel.ι _)
    have := hS G _ _ hg' hG hKcoh (by rw [hKrk, hk])
    rw [h0, hKdeg] at this
    omega

/-- `SurfaceBackgroundFinest` with `LMNoFlatSubsheaf` split (`H0Detects` proved). -/
def SurfaceBackground21 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ TrivialSemistable X L ∧ FlatInTrivial X L ∧
    KernelToCurve X L ∧ SameRankSubsheaf X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, Proposizione 2.1 reduced to standard
facts about sheaves on `X` and the curve. -/
theorem mainTheorem_of_21
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground21 X L n) :
    MainTheorem :=
  mainTheorem_of_finest fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, hK, hS, hE, hKer, hImg, hM, hcan, h314,
      hext, h315, hsimple, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have hpos : 0 < chi X L := by rw [hχ]; omega
    have : IsProper X.hom := inferInstance
    have hH : H0Detects X := h0Detects
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, lmNoFlatSubsheaf_of hpos hT hF hH hK hS, hE, hKer, hImg,
      hM, hcan, h314, hext, h315, hsimple, hcount, h1⟩

end AbelianPetri
