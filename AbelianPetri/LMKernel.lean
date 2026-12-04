/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.ElementaryModification
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeReflexive

/-!
# The Lazarsfeld–Mukai kernel `E^∨`: its invariants

`LMConstruction` (Costruzione pp. 8–9) is **proved** from `LMGeneration` (`lmConstruction_of`),
given `χ(𝒪_X) = 0` and `χ(L) = n`. `LMGeneration` is the standard part: a base-point-free
`A = 𝒪_C(D)` has `h⁰(A) > 0`, and a basis of `H⁰(C, A)` gives a surjection `𝒪_X^h → i_* A`
inducing an isomorphism on `H⁰`. The rest is computed here: `E^∨` is torsion free as a subsheaf of
`𝒪_X^h` (`isTorsionFree_trivialSheaf`), and additivity on `0 → E^∨ → 𝒪_X^h → i_* A → 0` gives
`rk = h`, `c₁ · H = 0 - 2n` and `χ = h χ(𝒪_X) - (deg A - n) = n - deg A` (`chi_trivialSheaf`,
`chi_pushedLineBundle`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left]

omit [IsIntegral X.left] in
/-- `χ(𝒪_X^k) = k χ(𝒪_X)`. -/
theorem chi_trivialSheaf [IsProper X.hom] [IsLocallyNoetherian X.left] (k : ℕ) :
    chi X (trivialSheaf X.left k) = k * chi X (SheafOfModules.unit X.left.ringCatSheaf) := by
  have hU := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  induction k with
  | zero =>
    rw [chi_eq_zero_of_isZero (isZero_trivialSheaf_zero X.left) (trivialSheaf_isCoherent _ 0)]
    simp
  | succ k ih =>
    let e := trivialSheafSuccIso X.left k
    let S₁ := ShortComplex.mk (biprod.inl : structureModule X.left ⟶ _)
      (biprod.snd : _ ⟶ trivialSheaf X.left k) (by simp)
    let S₂ := ShortComplex.mk (biprod.inl ≫ e.inv) (e.hom ≫ biprod.snd) (by simp)
    have hS₂ : S₂.ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := S₁) (S₂ := S₂) (Iso.refl _) e.symm (Iso.refl _)
          (by simp [S₁, S₂]) (by simp [S₁, S₂]))
        (show S₁.ShortExact from (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact)
    have hc := trivialSheaf_isCoherent X.left
    have := chi_add_of_shortExact hS₂ hU (hc (k + 1)) (hc k)
    change chi X (trivialSheaf X.left (k + 1)) =
      chi X (SheafOfModules.unit X.left.ringCatSheaf) + chi X (trivialSheaf X.left k) at this
    rw [this, ih]
    push_cast
    ring

/-- `𝒪_X^k` is torsion free: it is finite locally free, hence reflexive. -/
theorem isTorsionFree_trivialSheaf (k : ℕ) :
    Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree (trivialSheaf X.left k) := by
  have := SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv (X := X.left) (Fin k) k
    (Equiv.refl _)
  exact Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_isReflexive _
    (Stacks.AlgebraicGeometry.ReflexiveModules.isReflexive_of_isFiniteLocallyFree _)

section Statements

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Global generation by a basis** (Costruzione p. 8): for base-point-free `A = 𝒪_C(D)` on a
smooth `C ∈ |H|`, `h⁰(A) > 0` and a basis `s` of `H⁰(C, A)` makes `ℂ^h ⊗ 𝒪_X → i_* A` onto, with
`H⁰` of its kernel zero (`H⁰(𝒪_X^h) → H⁰(C, A)` is the isomorphism given by the basis). -/
def LMGeneration : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsBasePointFree (curveOf X L t) D →
    0 < h0 (curveOf X L t) D ∧
      ∃ s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections, IsLMData L t D s

end Statements

/-- **`LMConstruction` from `LMGeneration`**, given `χ(𝒪_X) = 0` and `χ(L) = n`: on
`0 → E^∨ → 𝒪_X^h → i_* A → 0`, `E^∨` is a subsheaf of the torsion-free `𝒪_X^h`, and rank,
`c₁ · H` and `χ` are additive, with `(h, 0, 0)` on `𝒪_X^h` and `(0, 2n, deg A - n)` on `i_* A`. -/
theorem lmConstruction_of (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hO : ChiStructureZero X) (hχ : chi X L = n) (hG : LMGeneration X L) :
    LMConstruction X L n := by
  intro t _ _ _ _ D hD
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨hpos, s, hs⟩ := hG t D hD
  have hepi : Epi (evalMap _ s) := hs.1
  have hM := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left (h0 (curveOf X L t) D)
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hM (evalMap _ s)
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι (evalMap (pushedLineBundle L t D) s))
      (evalMap (pushedLineBundle L t D) s)
      (kernel.condition (evalMap (pushedLineBundle L t D) s))
  have hmono : Mono (kernel.ι (evalMap (pushedLineBundle L t D) s)) := equalizer.ι_mono
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    hmono hepi
  have hrk := rankAdditive X S hS hKc hT hM
  have hdeg := degH_add_of_shortExact L hS hKc hT hM hrk
  have hchi := chi_add_of_shortExact hS hKc hT hM
  change rk X (trivialSheaf X.left _) = rk X (lmDual _ s) + rk X (pushedLineBundle L t D) at hrk
  change degH X L (trivialSheaf X.left _) =
    degH X L (lmDual _ s) + degH X L (pushedLineBundle L t D) at hdeg
  change chi X (trivialSheaf X.left _) = chi X (lmDual _ s) + chi X (pushedLineBundle L t D)
    at hchi
  have hR := pushedRankZero_of L hdim t D
  have hPD := pushedDegree_of L (pushedRankZero_of L hdim) (curveDegree_of X hdim L hamp hO) t D
  have hg : genus (curveOf X L t) = n + 1 :=
    (adjunction_of X hdim L hamp n hO hχ t (ne_zero_of_isCurve X L hdim t) inferInstance).2
  have hPc := chi_pushedLineBundle L t D
  rw [hg] at hPc
  have hTr := rk_trivialSheaf X (h0 (curveOf X L t) D)
  have hTd := trivialDegreeZero_of L hO (h0 (curveOf X L t) D)
  have hTc := chi_trivialSheaf (X := X) (h0 (curveOf X L t) D)
  have h0' : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := hO
  rw [h0', mul_zero] at hTc
  refine ⟨s, hs, hKc, Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_injective_app
    (kernel.ι (evalMap (pushedLineBundle L t D) s))
    (fun U => @Scheme.Modules.injective_app_of_mono _ _ _ _ hmono U) (isTorsionFree_trivialSheaf _),
    hpos, by omega, by rw [hχ] at hPD; linarith, ?_⟩
  push_cast at hPc
  linarith

/-- `SurfaceBackground37` with `LMConstruction` replaced by `LMGeneration`. -/
def SurfaceBackground38 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMGeneration X L ∧ FlatInTrivial X L ∧ ChiStructureZero X ∧
    LMStableE X L n ∧ ImageOnCurve X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧
    Prop314 X L ∧ ExtensionStable X L ∧ Prop315 X L ∧ HomCount X L ∧
    InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `LMConstruction` reduced to
`LMGeneration`. -/
theorem mainTheorem_of_38
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground38 X L n) :
    MainTheorem :=
  mainTheorem_of_37 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hdiv, hBog, hgen, hF, hO, hE, hImg, hM,
      hcan, h314, hext, h315, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
    exact ⟨hdiv, hBog, lmConstruction_of X hdim L hamp n hO hχ hgen, hF, hO, hE, hImg, hM,
      hcan, h314, hext, h315, hcount, h1⟩

end AbelianPetri
