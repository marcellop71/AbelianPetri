/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.NoFlat
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.AdditivityUnconditional
import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
import StacksFrontier.AlgebraicGeometry.LocalCohomology.ImprovingCoherentModules.KernelCokernel
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import StacksFrontier.AlgebraicGeometry.FiniteTypeSubmodule.Affine
import StacksFrontier.AlgebraicGeometry.Modules.RestrictLocality

/-!
# A subsheaf of the same rank

`SameRankSubsheaf` (a coherent subsheaf `G ⊆ K` with `rk G = rk K` has `c₁(G)·H ≤ c₁(K)·H`)
derived from one statement, `TorsionDegreeNonneg`. Its other ingredient, `RankAdditive` (the
rank is additive on short exact sequences of coherent sheaves), is **proved** (`rankAdditive`:
Stacks 0HAI, `Scheme.Modules.rank_of_shortExact`, plus finiteness of the rank of a coherent
sheaf, `rank_lt_aleph0_of_isCoherent`, read on the sections over an affine open, Stacks 0HAG).

* `TorsionDegreeNonneg`: a coherent sheaf of rank `0` has `c₁ · H ≥ 0` (its support is a proper
  closed subset, and `c₁` is the class of the divisorial part, which is effective).

Everything else is in the library:

* `chi_add_of_shortExact`: `χ` is additive (Stacks 08AA,
  `AlgebraicGeometry.eulerCharacteristic_add_of_shortExact`, with no hypothesis beyond
  properness);
* `L ⊗ -` is exact for invertible `L`
  (`Stacks.Cohomology.AmpleH1.shortExact_map_tensorLeft`) and keeps coherence (Stacks 01CE,
  `tensorSheaf_isCoherent`);
* the cokernel of a map of coherent sheaves is coherent (Stacks 01BY, `cokernel_isCoherent`).

With these, `degH` (defined as `χ(L ⊗ F) - χ(F) - rk(F) χ(L)`) is additive
(`degH_add_of_shortExact`), and for `0 → G → K → Q → 0` with `rk Q = 0`,
`c₁(K)·H - c₁(G)·H = c₁(Q)·H ≥ 0`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

section Statements

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- The rank is additive on short exact sequences of coherent sheaves. -/
def RankAdditive : Prop :=
  ∀ S : ShortComplex X.left.Modules, S.ShortExact → S.X₁.IsCoherent → S.X₂.IsCoherent →
    S.X₃.IsCoherent → rk X S.X₂ = rk X S.X₁ + rk X S.X₃

/-- A coherent sheaf of rank `0` has `c₁ · H ≥ 0`. -/
def TorsionDegreeNonneg : Prop :=
  ∀ Q : X.left.Modules, Q.IsCoherent → rk X Q = 0 → 0 ≤ degH X L Q

end Statements

/-- A coherent sheaf on an integral scheme has finite rank. -/
theorem rank_lt_aleph0_of_isCoherent {Y : Scheme.{0}} [IsIntegral Y] (F : Y.Modules)
    (hF : F.IsCoherent) : Scheme.Modules.rank F < Cardinal.aleph0 := by
  obtain ⟨hq, hft⟩ :=
    @Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _ F hF
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  rw [Scheme.Modules.rank_eq_rank_sections F hU]
  have : IsDomain Γ(Y, U) := IsIntegral.component_integral U
  have : Module.Finite Γ(Y, U) Γ(F, U) :=
    Stacks.AlgebraicGeometry.FiniteTypeSubmodule.module_finite_sections_of_isFiniteType_restrict
      F hU (isFiniteType_restrict U.ι F)
  exact Module.rank_lt_aleph0 _ _

/-- **`RankAdditive` holds** (Stacks 0HAI). -/
theorem rankAdditive (X : Over (Spec (.of ℂ))) [IsIntegral X.left] : RankAdditive X := by
  intro S hS h₁ h₂ h₃
  have q₁ := (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    _ _ h₁).1
  have q₂ := (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    _ _ h₂).1
  have q₃ := (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    _ _ h₃).1
  have h := Scheme.Modules.rank_of_shortExact S hS
  unfold rk
  rw [h]
  exact Cardinal.toNat_add (rank_lt_aleph0_of_isCoherent _ h₁) (rank_lt_aleph0_of_isCoherent _ h₃)


variable {X : Over (Spec (.of ℂ))}

/-- **Stacks 08AA** in the notation of `AbelianPetri.Sheaves`. -/
theorem chi_add_of_shortExact [IsProper X.hom] {S : ShortComplex X.left.Modules}
    (hS : S.ShortExact) (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent) :
    chi X S.X₂ = chi X S.X₁ + chi X S.X₃ :=
  @eulerCharacteristic_add_of_shortExact ℂ _ X.left X.hom _ S hS h₁ h₂ h₃

/-- `F ↦ L ⊗ F`. -/
noncomputable abbrev twist (L : X.left.Modules) : X.left.Modules ⥤ X.left.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} X.left.sheaf).obj L

variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

theorem twist_obj (F : X.left.Modules) :
    (twist L).obj F = Scheme.Modules.tensorProductModule X.left L F := rfl

theorem isCoherent_twist [IsLocallyNoetherian X.left] {F : X.left.Modules}
    (hF : F.IsCoherent) : ((twist L).obj F).IsCoherent := by
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  have : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hA
  have hL := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X.left L
  exact @SheafOfModules.tensorSheaf_isCoherent X.left.toRingedSpace L F hL hF

instance twist_preservesZeroMorphisms : (twist L).PreservesZeroMorphisms :=
  Stacks.Cohomology.AmpleH1.tensorLeft_preservesZeroMorphisms X.left L

theorem shortExact_twist {S : ShortComplex X.left.Modules} (hS : S.ShortExact) :
    (S.map (twist L)).ShortExact :=
  Stacks.Cohomology.AmpleH1.shortExact_map_tensorLeft X.left L hS

variable [IsIntegral X.left]

/-- `c₁ · H` is additive on short exact sequences on which the rank is. -/
theorem degH_add_of_shortExact [IsProper X.hom] [IsLocallyNoetherian X.left]
    {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (h₁ : S.X₁.IsCoherent)
    (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
    (hrk : rk X S.X₂ = rk X S.X₁ + rk X S.X₃) :
    degH X L S.X₂ = degH X L S.X₁ + degH X L S.X₃ := by
  have hχ := chi_add_of_shortExact hS h₁ h₂ h₃
  have hχL := chi_add_of_shortExact (shortExact_twist L hS)
    (isCoherent_twist L h₁) (isCoherent_twist L h₂) (isCoherent_twist L h₃)
  simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃, twist_obj] at hχL
  unfold degH
  rw [hχ, hχL, hrk]
  push_cast
  ring

/-- **`SameRankSubsheaf`** from rank additivity and `TorsionDegreeNonneg`. -/
theorem sameRankSubsheaf_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hR : RankAdditive X) (hD : TorsionDegreeNonneg X L) : SameRankSubsheaf X L := by
  intro G K ι hι hG hK hrk
  let S : ShortComplex X.left.Modules := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
  have hQ : (cokernel ι).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hG hK ι
  have hrkS := hR S hS hG hK hQ
  have hdeg := degH_add_of_shortExact L hS hG hK hQ hrkS
  have hQ0 : rk X (cokernel ι) = 0 := by
    change rk X K = rk X G + rk X (cokernel ι) at hrkS
    omega
  have := hD _ hQ hQ0
  change degH X L K = degH X L G + degH X L (cokernel ι) at hdeg
  omega

/-- `SurfaceBackground21` with `SameRankSubsheaf` replaced by `TorsionDegreeNonneg`. -/
def SurfaceBackground22 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ TrivialSemistable X L ∧ FlatInTrivial X L ∧
    KernelToCurve X L ∧ TorsionDegreeNonneg X L ∧ LMStableE X L n ∧
    ElementaryKernel X L n ∧ ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧
    Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `SameRankSubsheaf` reduced to
`TorsionDegreeNonneg`. -/
theorem mainTheorem_of_22
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground22 X L n) :
    MainTheorem :=
  mainTheorem_of_21 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, hK, hD, hE, hKer, hImg, hM, hcan, h314,
      hext, h315, hsimple, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, hK, sameRankSubsheaf_of L (rankAdditive X) hD, hE,
      hKer, hImg, hM, hcan, h314, hext, h315, hsimple, hcount, h1⟩

end AbelianPetri
