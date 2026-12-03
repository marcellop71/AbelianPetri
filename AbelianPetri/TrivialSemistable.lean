/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CurveSheaf

/-!
# `𝒪_X^m` is μ_H-semistable

`TrivialSemistable` (a coherent `G ⊆ 𝒪_X^m` has `c₁(G) · H ≤ 0`) derived
(`trivialSemistable_of`) from `TorsionDegreeNonneg`, `ChiStructureZero` and

* `UnitTorsionFree`: a coherent subsheaf of `𝒪_X` of rank `0` is zero (`𝒪_X` is torsion free,
  `X` being integral). **Proved** (`unitTorsionFree`), so `TrivialSemistable` rests on
  `TorsionDegreeNonneg` and `ChiStructureZero` alone.

The proof:

* `degH_le_zero_of_mono_unit`: for `I ⊆ 𝒪_X` with quotient `Q`, `rk I + rk Q = 1`. If
  `rk Q = 0`, `c₁(I)·H = c₁(𝒪_X)·H - c₁(Q)·H = -χ(𝒪_X) - c₁(Q)·H ≤ 0`. Otherwise `rk I = 0`,
  so `I = 0`.
* induction on `m`, with `𝒪^{m+1} ≅ 𝒪 ⊞ 𝒪^m`: for `G ⊆ 𝒪^{m+1}` and `p : G → 𝒪` the first
  projection, `ker p ⊆ 𝒪^m` and `coim p ⊆ 𝒪`, and `c₁ · H` is additive on
  `0 → ker p → G → coim p → 0`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri

/-- A coherent subsheaf of `𝒪_X` of rank `0` is zero. -/
def UnitTorsionFree (X : Over (Spec (.of ℂ))) [IsIntegral X.left] : Prop :=
  ∀ (I : X.left.Modules) (j : I ⟶ structureModule X.left), Mono j → I.IsCoherent →
    rk X I = 0 → IsZero I

/-- **`UnitTorsionFree` holds**: over a nonempty affine `U` the sections of `I` have rank `0`
(Stacks 0HAG), so each is killed by a nonzero `a ∈ 𝒪(U)`, and its image in the domain `𝒪(U)`
is `0`. So `j` vanishes on affine opens, hence everywhere, and `I = 0` since `j` is mono. -/
theorem unitTorsionFree (X : Over (Spec (.of ℂ))) [IsIntegral X.left] : UnitTorsionFree X := by
  intro I j hj hI h0
  refine IsZero.of_mono_eq_zero j ?_
  have hq := (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    _ I hI).1
  have hlt := rank_lt_aleph0_of_isCoherent I hI
  have hr : Scheme.Modules.rank I = 0 := by
    unfold rk at h0
    rcases Cardinal.toNat_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  have happ : ∀ U : X.left.affineOpens, j.app U.1 = (0 : I ⟶ structureModule X.left).app U.1 := by
    intro U
    ext x
    change j.app U.1 x = 0
    by_cases hne : Nonempty U.1
    · have hrU := Scheme.Modules.rank_eq_rank_sections I U.2 (hne := hne)
      rw [hr] at hrU
      have : IsDomain Γ(X.left, U.1) := IsIntegral.component_integral U.1
      obtain ⟨a, ha, hax⟩ := rank_eq_zero_iff.1 hrU.symm x
      have h1 : a • j.app U.1 x = 0 := by
        rw [← Scheme.Modules.Hom.app_smul, hax, map_zero]
      have h2 : a * (show Γ(X.left, U.1) from j.app U.1 x) = 0 := h1
      exact (mul_eq_zero.1 h2).resolve_left ha
    · have hbot : U.1 = ⊥ := by
        ext y
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hy => hne ⟨⟨y, hy⟩⟩
      exact eq_zero_of_eq_bot (structureModule X.left) hbot _
  apply (Scheme.Modules.toPresheaf X.left).map_injective
  let N' : TopCat.Sheaf AddCommGrpCat X.left := ⟨(structureModule X.left).presheaf,
    (structureModule X.left).isSheaf⟩
  exact TopCat.Sheaf.hom_ext I.presheaf N' (B := fun U : X.left.affineOpens => U.1)
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using X.left.isBasis_affineOpens)
    happ

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- A coherent subsheaf of `𝒪_X` has `c₁ · H ≤ 0`. -/
theorem degH_le_zero_of_mono_unit [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hT : TorsionDegreeNonneg X L) (hO : ChiStructureZero X) (hU : UnitTorsionFree X)
    {I : X.left.Modules} (j : I ⟶ structureModule X.left) [Mono j] (hI : I.IsCoherent) :
    degH X L I ≤ 0 := by
  have hOc := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  let S : ShortComplex X.left.Modules := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel j }
  have hQ : (cokernel j).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hI hOc j
  have hrk := rankAdditive X S hS hI hOc hQ
  have hdeg := degH_add_of_shortExact L hS hI hOc hQ hrk
  change rk X (structureModule X.left) = rk X I + rk X (cokernel j) at hrk
  change degH X L (structureModule X.left) = degH X L I + degH X L (cokernel j) at hdeg
  have h1 : rk X (structureModule X.left) = 1 := rk_unit
  have h0 : degH X L (structureModule X.left) = 0 := by
    rw [degH_unit, show chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 from hO]; rfl
  by_cases hq : rk X (cokernel j) = 0
  · have := hT _ hQ hq
    omega
  · have hI0 : rk X I = 0 := by omega
    rw [degH_eq_zero_of_isZero L (hU I j inferInstance hI hI0) hI]

/-- **`TrivialSemistable`** from `TorsionDegreeNonneg`, `ChiStructureZero` and
`UnitTorsionFree`. -/
theorem trivialSemistable_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hT : TorsionDegreeNonneg X L) (hO : ChiStructureZero X) (hU : UnitTorsionFree X) :
    TrivialSemistable X L := by
  have hOc := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  intro m
  induction m with
  | zero =>
    intro G ι hι hG
    have hz : IsZero G := IsZero.of_mono ι (isZero_trivialSheaf_zero X.left)
    rw [degH_eq_zero_of_isZero L hz hG]
  | succ m ih =>
    intro G ι hι hG
    let e := trivialSheafSuccIso X.left m
    obtain ⟨p, hp⟩ : ∃ p : G ⟶ structureModule X.left, p = ι ≫ e.hom ≫ biprod.fst := ⟨_, rfl⟩
    let q : kernel p ⟶ trivialSheaf X.left m := kernel.ι p ≫ ι ≫ e.hom ≫ biprod.snd
    have hq : Mono q := by
      refine Preadditive.mono_of_cancel_zero _ fun {T} u hu => ?_
      have h1 : u ≫ kernel.ι p ≫ ι ≫ e.hom = 0 := by
        apply biprod.hom_ext
        · rw [zero_comp]
          simp only [Category.assoc]
          rw [show kernel.ι p ≫ ι ≫ e.hom ≫ biprod.fst = 0 by rw [← hp]; exact kernel.condition p,
            comp_zero]
        · rw [zero_comp]
          simp only [Category.assoc]
          exact hu
      have : Mono (kernel.ι p ≫ ι ≫ e.hom) := inferInstance
      exact (cancel_mono (kernel.ι p ≫ ι ≫ e.hom)).1 (by simpa using h1)
    have hK : (kernel p).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hG hOc p
    have hKdeg := ih (kernel p) q hq hK
    let S : ShortComplex X.left.Modules :=
      ShortComplex.mk (kernel.ι p) (Abelian.coimage.π p) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι p) }
    have hIc : (Abelian.coimage p).IsCoherent :=
      @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hG (kernel.ι p)
    let j := Abelian.coimageImageComparison p ≫ Abelian.image.ι p
    have hIdeg := degH_le_zero_of_mono_unit L hT hO hU j hIc
    have hdeg := degH_add_of_shortExact L hS hK hG hIc (rankAdditive X S hS hK hG hIc)
    change degH X L G = degH X L (kernel p) + degH X L (Abelian.coimage p) at hdeg
    omega

/-- `SurfaceBackground25` without `TrivialSemistable`, now a theorem. -/
def SurfaceBackground26 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ PushedDegree X L ∧ CurveQuotientDegree X L ∧
    TorsionDegreeNonneg X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧ ImageOnCurve X L ∧
    MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧ ExtensionStable X L ∧
    Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `TrivialSemistable` proved. -/
theorem mainTheorem_of_26
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground26 X L n) :
    MainTheorem :=
  mainTheorem_of_25 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD, hPQ, hD, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hsimple, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, trivialSemistable_of L hD hO (unitTorsionFree X), hF, hO,
      hPD, hPQ, hD, hE, hKer, hImg, hM, hcan, h314, hext, h315, hsimple, hcount, h1⟩

end AbelianPetri
