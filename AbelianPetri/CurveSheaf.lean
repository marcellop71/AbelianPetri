/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Trivial

/-!
# Subsheaves of `i_* A`

`CurveSubsheaf` (a nonzero coherent `Q ⊆ i_* A` has rank `0` and `c₁ · H = 2 χ(H)`) derived
(`curveSubsheaf_of`) from three statements about `i_* A` itself:

* `PushedRankZero`: `rk(i_* A) = 0`. **Proved** on a surface (`pushedRankZero_of`): the
  generic point is not on `C` (`genericPoint_not_mem_curve`: else `C → X` is a homeomorphism,
  but `dim C = 1`), and `i_* A` has no sections off `C`, so its generic stalk is `0`;
* `PushedDegree`: `c₁(i_* A) · H = C · H = 2 χ(H)`. With `c₁ · H` read as
  `χ(L ⊗ F) - χ(F) - rk(F) χ(L)`, this is `χ(C, A ⊗ L|_C) - χ(C, A) = deg(L|_C)` (projection
  formula, `χ` unchanged by a closed pushforward, Riemann–Roch on `C`) and
  `deg(L|_C) = C² = 2 χ(L)`;
* `CurveQuotientDegree`: for a nonzero `Q ⊆ i_* A` the quotient `i_* A / Q` has `c₁ · H = 0`.
  It is `i_*(A / B)` with `B ≠ 0` (`Q` is killed by the ideal of `C`), so it has finite
  support, and `L` is trivial near finitely many points.

The proof: `0 → Q → i_* A → i_* A / Q → 0` is exact, all three are coherent (`pushedCoherent`,
`SheafOfModules.cokernel_isCoherent`), and rank and `c₁ · H` are additive.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta Opposite

namespace AbelianPetri

section Statements

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- `rk(i_* 𝒪_C(D)) = 0`. -/
def PushedRankZero : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    rk X (pushedLineBundle L t D) = 0

/-- `c₁(i_* 𝒪_C(D)) · H = C · H = 2 χ(H)`. -/
def PushedDegree : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    degH X L (pushedLineBundle L t D) = 2 * chi X L

/-- The quotient of `i_* 𝒪_C(D)` by a nonzero coherent subsheaf has `c₁ · H = 0`. -/
def CurveQuotientDegree : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Q : X.left.Modules) (ι : Q ⟶ pushedLineBundle L t D), Mono ι → Q.IsCoherent →
    ¬ IsZero Q → degH X L (cokernel ι) = 0

end Statements

section RankZero

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- On a surface, the generic point is not on a curve `C_t`: otherwise `C_t → X` would be a
homeomorphism, and `dim C_t = 1`. -/
theorem genericPoint_not_mem_curve (hdim : topologicalKrullDim X.left = 2) (t : Γ(L, ⊤))
    [IsCurve ℂ (curveOf X L t)] :
    genericPoint X.left ∉ Set.range (curveι L t).base := by
  rintro ⟨x, hx⟩
  have hemb : Topology.IsClosedEmbedding (curveι L t).base :=
    (curveι L t).isClosedEmbedding
  have hsub : closure ({genericPoint X.left} : Set X.left) ⊆ Set.range (curveι L t).base :=
    hemb.isClosed_range.closure_subset_iff.2 (Set.singleton_subset_iff.2 ⟨x, hx⟩)
  have hcl : closure ({genericPoint X.left} : Set X.left) = Set.univ :=
    genericPoint_spec X.left
  have hsurj : Function.Surjective (curveι L t).base := fun y =>
    hsub (hcl ▸ Set.mem_univ y)
  have hh : IsHomeomorph (curveι L t).base :=
    isHomeomorph_iff_isEmbedding_surjective.2 ⟨hemb.isEmbedding, hsurj⟩
  have h1 := hh.topologicalKrullDim_eq
  have h2 : topologicalKrullDim (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      = 1 := IsCurve.topologicalKrullDim_eq_one (k := ℂ) (f := curveOf X L t)
  rw [h2, hdim] at h1
  exact absurd h1 (by decide)

/-- A sheaf of modules has only the zero section over an empty open. -/
theorem eq_zero_of_eq_bot {Y : Scheme.{0}} (A : Y.Modules) {W : Y.Opens} (hW : W = ⊥)
    (a : A.presheaf.obj (op W)) : a = 0 := by
  have hT := TopCat.Sheaf.isTerminalOfEqEmpty ((SheafOfModules.toSheaf _).obj A) hW
  have h1 : 𝟙 (A.presheaf.obj (op W)) = 0 := hT.hom_ext _ _
  exact congrArg (fun φ => φ.hom a) h1

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **`PushedRankZero` holds** on a surface: `i_* A` has no sections off `C`, and the generic
point is off `C`. -/
theorem pushedRankZero_of (hdim : topologicalKrullDim X.left = 2) : PushedRankZero X L := by
  intro t _ _ _ _ D
  have hη := genericPoint_not_mem_curve L hdim t
  have hcl : IsClosed (Set.range (curveι L t).base) :=
    (curveι L t).isClosedEmbedding.isClosed_range
  let U : X.left.Opens := ⟨_, hcl.isOpen_compl⟩
  have hηU : genericPoint X.left ∈ U := hη
  have hpre : ∀ W : X.left.Opens, W ≤ U → (curveι L t) ⁻¹ᵁ W = ⊥ := by
    intro W hW
    ext x
    simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hW hx ⟨x, rfl⟩
  let M := pushedLineBundle L t D
  have hz : ∀ (W : X.left.Opens) (hW : W ≤ U) (a : M.presheaf.obj (op W)), a = 0 :=
    fun W hW a => eq_zero_of_eq_bot _ (hpre W hW) a
  have hg : ∀ (V : X.left.Opens) (hV : genericPoint X.left ∈ V) (x : M.presheaf.obj (op V)),
      M.presheaf.germ V (genericPoint X.left) hV x = 0 := by
    intro V hV x
    rw [← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (inf_le_left : V ⊓ U ≤ V)) _
        (show genericPoint X.left ∈ V ⊓ U from ⟨hV, hηU⟩) x,
      hz (V ⊓ U) inf_le_right (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op x),
      map_zero]
  have : Subsingleton (M.presheaf.stalk (genericPoint X.left)) := by
    constructor
    intro a b
    obtain ⟨V, hV, x, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf a
    obtain ⟨W, hW, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf b
    rw [hg V hV x, hg W hW y]
  unfold rk Scheme.Modules.rank
  rw [rank_subsingleton']
  simp

end RankZero

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`CurveSubsheaf`** from `PushedRankZero`, `PushedDegree` and `CurveQuotientDegree`. -/
theorem curveSubsheaf_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hR : PushedRankZero X L) (hD : PushedDegree X L) (hQ : CurveQuotientDegree X L) :
    CurveSubsheaf X L := by
  intro t _ _ _ _ D Q ι hι hQc hQnz
  have hM := pushedCoherent X L t D
  let S : ShortComplex X.left.Modules := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
  have hC : (cokernel ι).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hQc hM ι
  have hrk := rankAdditive X S hS hQc hM hC
  have hdeg := degH_add_of_shortExact L hS hQc hM hC hrk
  change rk X (pushedLineBundle L t D) = rk X Q + rk X (cokernel ι) at hrk
  change degH X L (pushedLineBundle L t D) = degH X L Q + degH X L (cokernel ι) at hdeg
  have h1 := hR t D
  have h2 := hD t D
  have h3 := hQ t D Q ι hι hQc hQnz
  exact ⟨by omega, by omega⟩

/-- `SurfaceBackground24` with `CurveSubsheaf` split (`PushedRankZero` proved). -/
def SurfaceBackground25 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ TrivialSemistable X L ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ PushedDegree X L ∧ CurveQuotientDegree X L ∧
    TorsionDegreeNonneg X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧ ImageOnCurve X L ∧
    MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧ ExtensionStable X L ∧
    Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `CurveSubsheaf` split. -/
theorem mainTheorem_of_25
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground25 X L n) :
    MainTheorem :=
  mainTheorem_of_24 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, hO, hPD, hPQ, hD, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hsimple, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, hO,
      curveSubsheaf_of (pushedRankZero_of L hdim) hPD hPQ, hD, hE, hKer,
      hImg, hM, hcan, h314, hext, h315, hsimple, hcount, h1⟩

end AbelianPetri
