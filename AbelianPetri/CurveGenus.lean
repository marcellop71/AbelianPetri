/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.ZeroSection
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.StalkDepthTwo
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch

/-!
# Every smooth curve of `|L|` has genus `n + 1`

`Adjunction` (Notazione 1.1) is **proved** (`adjunction_of`) from `χ(𝒪_X) = 0` and `χ(L) = n`.
For `t ≠ 0` with `C = Z(t)` smooth:

* `C` is connected: a regular section of an ample line bundle on a connected proper scheme whose
  closed points have depth `≥ 2` has connected zero scheme (Stacks 0FD9), and `X` is smooth of
  dimension 2;
* so `C` is integral (smooth and connected) and of dimension `1` (an effective Cartier divisor on
  an integral surface);
* `χ(𝒪_C) = χ(𝒪_X) - χ(L⁻¹) = 0 - n` (`chi_unit_curve`, with `χ(L⁻¹) = χ(L)` by Serre duality),
  and on a proper integral curve over `ℂ`, `χ(𝒪_C) = 1 - g`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.SheafOfModules.Invertible

namespace AbelianPetri

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`χ(𝒪_C) = χ(𝒪_X) - χ(L⁻¹)`** for `C = Z(s)`, from `0 → L⁻¹ → 𝒪_X → i_* 𝒪_C → 0`. -/
theorem chi_unit_curve (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (s : L.sections) (ht : s.eval (Opposite.op ⊤) ≠ 0)
    [IsLocallyNoetherian (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subscheme]
    [IsProper ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
    X.hom)] :
    chiOn ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom)
        (SheafOfModules.unit (AlgebraicGeometry.zeroScheme X.left L
        (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf) =
      chi X (SheafOfModules.unit X.left.ringCatSheaf) - chi X (invL X L) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s ht
  have hOc : (SheafOfModules.unit X.left.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have hOCc : (SheafOfModules.unit (AlgebraicGeometry.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _
  have hpO :
      ((Scheme.Modules.pushforward (AlgebraicGeometry.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι).obj
      (SheafOfModules.unit (AlgebraicGeometry.zeroScheme X.left L
          (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf)).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _
        (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι _ _ _ hOCc
  have hIc := invL_isCoherent X L
  let : MonoidalCategory X.left.Modules :=
    Stacks.SheafOfModules.sheafTensorMonoidal X.left.sheaf.obj X.left.ringCatSheaf.property
  obtain ⟨f2, g2, w2, hS2⟩ :=
      AlgebraicGeometry.exists_shortExact_zeroScheme_unit_of_isRegularSection
    X.left L s hs (invL X L)
    (tensorPowerSuccIso X.left.presheaf X.left.ringCatSheaf.2 L (-1) ≪≫
      tensorPowerReindex X.left.presheaf X.left.ringCatSheaf.2 L (by norm_num : (-1 : ℤ) + 1 = 0))
  have c20 := @chi_add_of_shortExact X _ _ hS2 hIc hOc hpO
  dsimp only at c20
  have c2 : chi X (SheafOfModules.unit X.left.ringCatSheaf) = chi X (invL X L) +
      chi X ((Scheme.Modules.pushforward (AlgebraicGeometry.zeroScheme X.left L
          (s.eval (Opposite.op ⊤))).subschemeι).obj
        (SheafOfModules.unit (AlgebraicGeometry.zeroScheme X.left L
            (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf)) := c20
  have p2 : chi X
      ((Scheme.Modules.pushforward (AlgebraicGeometry.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι).obj
      (SheafOfModules.unit (AlgebraicGeometry.zeroScheme X.left L
          (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf)) =
      chiOn ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom)
          (SheafOfModules.unit (AlgebraicGeometry.zeroScheme X.left L
          (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf) :=
    eulerCharacteristic_pushforward_of_isClosedImmersion ℂ _ X.hom _ hOCc hpO
  linarith

/-- **`Adjunction` holds**: every smooth `C ∈ |L|` is a smooth projective curve of genus
`n + 1`, given `χ(𝒪_X) = 0` and `χ(L) = n`. -/
theorem adjunction_of (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hO : ChiStructureZero X) (hχ : chi X L = n) : Adjunction X L n := by
  intro t ht hsm
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := smooth_hom X
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (Opposite.op ⊤) = t :=
    ⟨_, Stacks.Divisors.sectionsOfTop_eval_top L t⟩
  have hsm' : Smooth ((Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom) := hsm
  have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s ht
  -- `C` is connected (Stacks 0FD9: `X` is smooth of dimension 2, so depth `≥ 2`)
  have hirr : IrreducibleSpace X.left := inferInstance
  have : ConnectedSpace X.left :=
    connectedSpace_iff_univ.2 (IrreducibleSpace.isIrreducible_univ X.left).isConnected
  have hconn : ConnectedSpace (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme :=
    Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple ℂ X.hom L hamp s hs
      (fun x hx => two_le_depth_stalk_of_smooth_of_irreducible ℂ X.hom (by rw [hdim]) x hx)
  -- so integral, being smooth
  have hint : IsIntegral (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme := isIntegral_of_smooth_of_connectedSpace
      ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
      X.hom)
  -- of dimension `1`
  have : Nonempty (Stacks.Divisors.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subscheme :=
      hconn.toNonempty
  have hdimC : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme = 1 :=
    Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero (k := ℂ) X.hom L _ ht (d := 1)
      (by rw [hdim]; rfl)
  have hprop : IsProper
      ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
      X.hom) := inferInstance
  have : LocallyOfFiniteType
      ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
      X.hom) := inferInstance
  have : IsSeparated ((Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom) := inferInstance
  have : QuasiCompact
      ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
      X.hom) := inferInstance
  have hcurve : IsCurve ℂ
      ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
      X.hom) :=
    { topologicalKrullDim_eq_one := hdimC }
  have hln : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian
        ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
        X.hom)
  -- genus
  have : IsIso ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
      X.hom).appTop) :=
    isIso_globalSections_of_isAlgClosed ℂ
        ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
        X.hom)
  have hg := eulerCharacteristic_unit_eq_one_sub_genus ℂ
      ((Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
      X.hom) hdimC.le
  have : IsLocallyNoetherian (AlgebraicGeometry.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme := hln
  have : IsProper ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫
      X.hom) := hprop
  have hc := chi_unit_curve X L s ht
  have hdual := chi_invL X hdim L hamp
  have h0 : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := hO
  refine ⟨⟨hprop, hsm', hcurve, hln⟩, ?_⟩
  change (genus ((Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom) : ℕ) = n + 1
  have e : chiOn ((Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom)
      (SheafOfModules.unit (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf) =
      1 - (genus ((Stacks.RegularSectionSequence.zeroScheme X.left L
          (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom) : ℤ) := hg
  have : (genus ((Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom) : ℤ) = n + 1 := by
    have hc' : chiOn ((Stacks.RegularSectionSequence.zeroScheme X.left L
        (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom)
        (SheafOfModules.unit (Stacks.RegularSectionSequence.zeroScheme X.left L
        (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf) =
        chi X (SheafOfModules.unit X.left.ringCatSheaf) - chi X (invL X L) := hc
    linarith
  exact_mod_cast this

/-- `SurfaceBackground35` without `Adjunction`. -/
def SurfaceBackground36 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧ ChiStructureZero X ∧
    LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `Adjunction` proved. -/
theorem mainTheorem_of_36
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground36 X L n) :
    MainTheorem :=
  mainTheorem_of_35 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hcon, hF, hO, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
    exact ⟨adjunction_of X hdim L hamp n hO hχ, hdiv, hBog, hcon, hF, hO, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hcount, h1⟩

end AbelianPetri
