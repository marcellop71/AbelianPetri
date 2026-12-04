/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.AbelianSurface
import Mordell.AlgebraicGeometry.Surface.RiemannRoch
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.Coherence

/-!
# `CurveDegree` from `ChiStructureZero`

For a curve `C = Z(t)` cut out by a section of `L` on the abelian surface `X`,
`χ(C, L|_C) - χ(C, 𝒪_C) = 2 χ(L)` (`curveDegree_of`), given `χ(𝒪_X) = 0`. Proved from:

* the two sequences `0 → 𝒪_X → L → i_*(L|_C) → 0` and `0 → L⁻¹ → 𝒪_X → i_* 𝒪_C → 0`
  (Stacks 0C6K, for the regular section `t ≠ 0` of `L` on the integral `X`), with
  `χ(X, i_* G) = χ(C, G)`;
* `χ(L⁻¹) = χ(L)` (`chi_invL`): Serre duality on a smooth projective surface
  (`Faltings.finrank_cohomologyOverField_eq_finrank_cohomologyOverField_canonical_twist`)
  with `K_X ≅ 𝒪_X` (`canonical_iso_unit`).

`SurfaceBackground32` drops `CurveDegree` from the named statements.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.SheafOfModules.Invertible

namespace AbelianPetri

section Duality

variable (k : Type) [Field k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k))

theorem eulerCharacteristic_eq_of_finrank_eq_zero' [IsProper f] (F : Y.Modules)
    [F.IsCoherent] (h : ∀ n, 3 ≤ n → Module.finrank k (cohomologyOverField k f F n) = 0) :
    eulerCharacteristic k f F =
      (Module.finrank k (cohomologyOverField k f F 0) : ℤ) -
        Module.finrank k (cohomologyOverField k f F 1) +
        Module.finrank k (cohomologyOverField k f F 2) := by
  rw [eulerCharacteristic_eq_finsum, finsum_eq_sum_of_support_subset (s := Finset.range 3)]
  · simp [Finset.sum_range_succ]
    ring
  · intro n hn
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hn ⊢
    by_contra hn'
    exact hn (by rw [h n (by omega)]; simp)

/-- **Serre duality, summed** (Mordell's private `eulerCharacteristic_canonical_twist`):
`χ(K_X ⊗ L⁻¹) = χ(L)` on a smooth projective geometrically integral surface. -/
theorem eulerCharacteristic_canonical_twist' [IsProjectiveVariety k f]
    [GeometricallyIntegral f] [SmoothOfRelativeDimension 2 f]
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [L.IsCoherent]
    [(twistedSheaf (Scheme.Modules.exteriorPower f.relativeDifferentials 2)
      (fun _ : Fin 1 => L) (fun _ => -1)).IsCoherent] :
    eulerCharacteristic k f (twistedSheaf (Scheme.Modules.exteriorPower f.relativeDifferentials 2)
      (fun _ : Fin 1 => L) (fun _ => -1)) = eulerCharacteristic k f L := by
  have S := Faltings.finrank_cohomologyOverField_eq_finrank_cohomologyOverField_canonical_twist
    k f L
  have S' : ∀ i : ℕ, i ≤ 2 → Module.finrank k (cohomologyOverField k f L i) =
      Module.finrank k (cohomologyOverField k f (twistedSheaf
        (Scheme.Modules.exteriorPower f.relativeDifferentials 2) (fun _ : Fin 1 => L)
        (fun _ => -1)) (2 - i)) := by
    intro i hi
    have h := S i
    rw [ite_eq_left (by omega), ite_eq_left (by omega), Int.toNat_natCast,
      show (2 - (i : ℤ)).toNat = 2 - i by omega] at h
    exact h
  rw [eulerCharacteristic_eq_of_finrank_eq_zero' k f L,
    eulerCharacteristic_eq_of_finrank_eq_zero' k f]
  · rw [S' 0 (by norm_num), S' 1 (by norm_num), S' 2 (by norm_num)]
    ring
  · intro n hn
    have h := S (2 - n)
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (2 - (2 - (n : ℤ))).toNat = n
        by omega] at h
    exact h.symm
  · intro n hn
    have h := S n
    rw [ite_eq_left (by omega), ite_eq_right (by omega), Int.toNat_natCast] at h
    exact h

end Duality

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- `L⁻¹`. -/
noncomputable abbrev invL (L : X.left.Modules)
    [SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L] : X.left.Modules :=
  tensorPower X.left.presheaf X.left.ringCatSheaf.2 L (-1)

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `L⁻¹` is coherent. -/
theorem invL_isCoherent [IsLocallyNoetherian X.left] (L : X.left.Modules)
    [SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L] :
    (invL X L).IsCoherent :=
  Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left _

/-- **`χ(L⁻¹) = χ(L)`** on an abelian surface: Serre duality with `K_X ≅ 𝒪_X`. -/
theorem chi_invL (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    [(invL X L).IsCoherent] : chi X (invL X L) = chi X L := by
  have := isProjectiveVariety X L hamp
  have := smoothOfRelativeDimension_two X hdim
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := invL_isCoherent X L
  obtain ⟨eK⟩ := canonical_iso_unit X hdim
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  let T := twistedSheaf (Scheme.Modules.exteriorPower X.hom.relativeDifferentials 2)
    (fun _ : Fin 1 => L) (fun _ => -1)
  let e : T ≅ invL X L :=
    tensorProductIso X.left.presheaf X.left.ringCatSheaf.2 eK (Iso.refl _) ≪≫
      tensorProductLeftUnitor X.left.presheaf X.left.ringCatSheaf.2 _
  have hTc : T.IsCoherent := Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e
  have h1 := eulerCharacteristic_canonical_twist' ℂ X.hom L
  have h2 := eulerCharacteristic_eq_of_iso ℂ X.hom e
  exact h2.symm.trans h1

/-- A section cutting out a curve is nonzero: the zero scheme of `0` is all of `X`. -/
theorem ne_zero_of_curve (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (t : Γ(L, ⊤)) [IsCurve ℂ (curveOf X L t)] :
    t ≠ 0 := by
  rintro rfl
  apply genericPoint_not_mem_curve L hdim 0
  have h0 : Stacks.RegularSectionSequence.zeroScheme X.left L 0 = ⊥ :=
    AlgebraicGeometry.zeroScheme_zero X.left L
  change genericPoint X.left ∈ Set.range
      (Stacks.RegularSectionSequence.zeroScheme X.left L 0).subschemeι
  rw [Scheme.IdealSheafData.range_subschemeι, h0, Scheme.IdealSheafData.support_bot]
  trivial

/-- **`CurveDegree` from `ChiStructureZero`.** On `C = Z(t)`, from `0 → 𝒪_X → L → L|_C → 0` and
`0 → L⁻¹ → 𝒪_X → 𝒪_C → 0`, `χ(L|_C) - χ(𝒪_C) = χ(L) + χ(L⁻¹) - 2 χ(𝒪_X)`, and
`χ(L⁻¹) = χ(L)` by Serre duality with `K_X ≅ 𝒪_X`. -/
theorem curveDegree_of (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (hχ : ChiStructureZero X) : CurveDegree X L := by
  intro t _ _ _ _
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have ht := ne_zero_of_curve X hdim L t
  have hdual := chi_invL X hdim L hamp
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (Opposite.op ⊤) = t :=
    ⟨_, Stacks.Divisors.sectionsOfTop_eval_top L t⟩
  have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s ht
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have : IsLocallyNoetherian
      (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subscheme :=
    ‹IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subscheme›
  have : IsProper
      ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom) :=
    ‹IsProper (curveOf X L _)›
  change chiOn ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom)
      ((Scheme.Modules.pullback
          (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj L) -
      chiOn ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom)
          (SheafOfModules.unit
              (AlgebraicGeometry.zeroScheme X.left L
                  (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf) = 2 * chi X L
  have hOc : (SheafOfModules.unit X.left.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback
          (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj L) 1 :=
        isFiniteLocallyFreeOfRank_pullback _ L 1
  have hAc :
      ((Scheme.Modules.pullback
          (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj
              L).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ
      ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom) _ 1
  have hOCc :
      (SheafOfModules.unit
          (AlgebraicGeometry.zeroScheme X.left L
              (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _
  have hpA :
      ((Scheme.Modules.pushforward
          (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj
              ((Scheme.Modules.pullback
                  (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj
                      L)).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _
        (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι _ _ _ hAc
  have hpO :
      ((Scheme.Modules.pushforward
          (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj
              (SheafOfModules.unit
                  (AlgebraicGeometry.zeroScheme X.left L
                      (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf)).IsCoherent :=
    @ProperCoherenceWitness.isCoherent_pushforward _ _
        (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι _ _ _ hOCc
  -- `0 → 𝒪_X → L → i_* (L|_C) → 0`
  obtain ⟨_, hS1⟩ := AlgebraicGeometry.shortExact_zeroScheme_of_isRegularSection X.left L s hs
  have c10 := @chi_add_of_shortExact X _ _ hS1 hOc hLc hpA
  dsimp only at c10
  have c1 : chi X L = chi X (SheafOfModules.unit X.left.ringCatSheaf) +
      chi X
          ((Scheme.Modules.pushforward
              (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj
                  ((Scheme.Modules.pullback
                      (AlgebraicGeometry.zeroScheme X.left L
                          (s.eval (Opposite.op ⊤))).subschemeι).obj L)) :=
        c10
  -- `0 → L⁻¹ → 𝒪_X → i_* 𝒪_C → 0`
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
      chi X
          ((Scheme.Modules.pushforward
              (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj
                  (SheafOfModules.unit
                      (AlgebraicGeometry.zeroScheme X.left L
                          (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf)) :=
        c20
  have p1 : chi X
      ((Scheme.Modules.pushforward
          (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj
              ((Scheme.Modules.pullback
                  (AlgebraicGeometry.zeroScheme X.left L
                      (s.eval (Opposite.op ⊤))).subschemeι).obj L)) =
      chiOn ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom)
          ((Scheme.Modules.pullback
              (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj L) :=
    eulerCharacteristic_pushforward_of_isClosedImmersion ℂ _ X.hom _ hAc hpA
  have p2 : chi X
      ((Scheme.Modules.pushforward
          (AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι).obj
              (SheafOfModules.unit
                  (AlgebraicGeometry.zeroScheme X.left L
                      (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf)) =
      chiOn ((AlgebraicGeometry.zeroScheme X.left L (s.eval (Opposite.op ⊤))).subschemeι ≫ X.hom)
          (SheafOfModules.unit
              (AlgebraicGeometry.zeroScheme X.left L
                  (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf) :=
    eulerCharacteristic_pushforward_of_isClosedImmersion ℂ _ X.hom _ hOCc hpO
  have h0 : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := hχ
  linarith

/-- `SurfaceBackground31` without `CurveDegree`. -/
def SurfaceBackground32 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ CurveQuotientZeroDim X L ∧
    LMStableE X L n ∧ ElementaryKernel X L n ∧
    ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ MonoEndIsIso X ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `CurveDegree` proved. -/
theorem mainTheorem_of_32
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground32 X L n) :
    MainTheorem :=
  mainTheorem_of_31 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hZ, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hME, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, curveDegree_of X hdim L hamp hO,
      hZ, hE, hKer, hImg, hM, hcan, h314, hext, h315, hME, hcount, h1⟩

end AbelianPetri
