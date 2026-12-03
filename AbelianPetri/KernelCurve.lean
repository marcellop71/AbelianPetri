/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SameRank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.ShortExact
import StacksFrontier.AlgebraicGeometry.ProperMapping
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk

/-!
# The kernel of a map to a sheaf on the curve

`KernelToCurve` (the kernel of a nonzero `φ : 𝒪_X^k → i_* A` is coherent of rank `k` with
`c₁ · H = -H²`) derived (`kernelToCurve_of`) from two statements:

* `TrivialDegreeZero`: `c₁(𝒪_X^k) · H = 0` (this is `χ(𝒪_X) = 0` on an abelian surface, with
  `χ` additive on direct sums);
* `CurveSubsheaf`: a nonzero coherent subsheaf `Q ⊆ i_* A` has rank `0` and `c₁ · H = C · H`,
  which is `H² = 2 χ(H)` (`Q = i_* B` for `B = A(-Z) ⊆ A`, and by the projection formula and
  Riemann–Roch on `C`, `χ(L ⊗ i_* B) - χ(i_* B) = deg(L|_C) = C · H`).

The proof: `0 → ker φ → 𝒪_X^k → coim φ → 0` is exact, `coim φ ⊆ i_* A` is nonzero because
`φ ≠ 0`, and rank and `c₁ · H` are additive (`rankAdditive`, `degH_add_of_shortExact`).

Proved here: `𝒪_X^k` is coherent (`trivialSheaf_isCoherent`, a finite sum of coherent sheaves)
of rank `k` (`rk_trivialSheaf`, it is finite locally free of rank `k`), and `i_* A` is coherent
(`pushedCoherent`: `A` is invertible on the Noetherian curve, and a proper pushforward of a
coherent sheaf is coherent, Stacks 02O5).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri

section Statements

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- `c₁(𝒪_X^k) · H = 0`. -/
def TrivialDegreeZero : Prop :=
  ∀ k : ℕ, degH X L (trivialSheaf X.left k) = 0

/-- `i_* 𝒪_C(D)` is coherent. -/
def PushedCoherent : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    (pushedLineBundle L t D).IsCoherent

/-- A nonzero coherent subsheaf of `i_* 𝒪_C(D)` has rank `0` and `c₁ · H = C · H = 2 χ(H)`. -/
def CurveSubsheaf : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Q : X.left.Modules) (ι : Q ⟶ pushedLineBundle L t D), Mono ι → Q.IsCoherent →
    ¬ IsZero Q → rk X Q = 0 ∧ degH X L Q = 2 * chi X L

end Statements

/-- `𝒪_Y^k` is coherent on a locally Noetherian scheme. -/
theorem trivialSheaf_isCoherent (Y : Scheme.{0}) [IsLocallyNoetherian Y] (k : ℕ) :
    (trivialSheaf Y k).IsCoherent :=
  Stacks.AlgebraicGeometry.ProperMapping.isCoherent_sigma_modules _ fun _ =>
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Y

/-- `𝒪_X^k` has rank `k`. -/
theorem rk_trivialSheaf (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (k : ℕ) :
    rk X (trivialSheaf X.left k) = k := by
  have := SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv (X := X.left) (Fin k) k
    (Equiv.refl _)
  have h := SheafOfModules.rank_stalk_of_isFiniteLocallyFreeOfRank (trivialSheaf X.left k) k
    (genericPoint X.left)
  have h' : Scheme.Modules.rank (trivialSheaf X.left k) = k := h
  unfold rk
  rw [h']
  simp

/-- **`PushedCoherent` holds.** -/
theorem pushedCoherent (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] [IsLocallyNoetherian X.left] :
    PushedCoherent X L := by
  intro t _ _ _ _ D
  set A := Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)
  have : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      A.obj := A.property
  have hA := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ A.obj
  exact @ProperCoherenceWitness.isCoherent_pushforward _ _ (curveι L t) _ _ A.obj hA

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`KernelToCurve`** from `TrivialDegreeZero` and `CurveSubsheaf`. -/
theorem kernelToCurve_of [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hT : TrivialDegreeZero X L) (hC : CurveSubsheaf X L) : KernelToCurve X L := by
  intro t _ _ _ _ D k φ hφ
  have hTc := trivialSheaf_isCoherent X.left k
  have hTr := rk_trivialSheaf X k
  have hTd := hT k
  have hM := pushedCoherent X L t D
  have hKc : (kernel φ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hTc hM φ
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι φ) (Abelian.coimage.π φ) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι φ) }
  have hQc : (Abelian.coimage φ).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hKc hTc (kernel.ι φ)
  let ι : Abelian.coimage φ ⟶ pushedLineBundle L t D :=
    Abelian.coimageImageComparison φ ≫ Abelian.image.ι φ
  have hfac : Abelian.coimage.π φ ≫ ι = φ := Abelian.coimage_image_factorisation φ
  have hQ : ¬ IsZero (Abelian.coimage φ) := fun h => hφ (by rw [← hfac, h.eq_of_src ι 0,
    comp_zero])
  obtain ⟨hQr, hQd⟩ := hC t D _ ι inferInstance hQc hQ
  have hrk := rankAdditive X S hS hKc hTc hQc
  have hdeg := degH_add_of_shortExact L hS hKc hTc hQc hrk
  change rk X (trivialSheaf X.left k) = rk X (kernel φ) + rk X (Abelian.coimage φ) at hrk
  change degH X L (trivialSheaf X.left k) =
    degH X L (kernel φ) + degH X L (Abelian.coimage φ) at hdeg
  refine ⟨hKc, by omega, by omega⟩

/-- `SurfaceBackground22` with `KernelToCurve` split. -/
def SurfaceBackground23 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ TrivialSemistable X L ∧ FlatInTrivial X L ∧
    TrivialDegreeZero X L ∧ CurveSubsheaf X L ∧
    TorsionDegreeNonneg X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧ ImageOnCurve X L ∧
    MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧ ExtensionStable X L ∧
    Prop315 X L ∧ StableIsSimple X L ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `KernelToCurve` split. -/
theorem mainTheorem_of_23
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground23 X L n) :
    MainTheorem :=
  mainTheorem_of_22 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, hTI, hC, hD, hE, hKer, hImg, hM, hcan,
      h314, hext, h315, hsimple, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hT, hF, kernelToCurve_of hTI hC, hD, hE, hKer, hImg,
      hM, hcan, h314, hext, h315, hsimple, hcount, h1⟩

end AbelianPetri
