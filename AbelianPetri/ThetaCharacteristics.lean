/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilAllDegrees
import AbelianPetri.Spectral.PetriGMinusOne
import AbelianPetri.Rigidity.FixedCurveCount

/-!
# Theta-characteristics on the generic curve of `|L|`

`PencilAllDegrees.lean` stated **`ClaimT`** (no theta-characteristic with `h⁰ ≥ 2` on the
generic curve of `|L|`) as a hypothesis. It is proved here, from two theorems already in Lean
and no new geometry:

* `h⁰(D) = 2`: Petri for pencils in degree `g - 1` (`petri_pencils_degree_gMinusOne`) gives
  `L(K - 2D) = 0` (`h0_eq_zero_of_petriCondition_pencil`), against `K ∼ 2D`.
* `h⁰(D) ≥ 3`: for a closed point `p`, `D' = D - p` has degree `g - 2` and `h⁰(D') ≥ 2`
  (`Sard.Deg.finrank_le_sub_single`). A nonzero `h ∈ L(K - 2D) ⊆ L(K - 2D')` and two
  independent `s₁, s₂ ∈ L(D')` give the nonzero kernel element `s₁ ⊗ h s₂ - s₂ ⊗ h s₁` of the
  Petri map of `D'` (`petriMap_not_injective_of_linearIndependent`), against the main theorem
  (part 2) in degree `g - 2 ≠ g - 1`.

## Proved here

* `petriMap_not_injective_of_linearIndependent`: two independent sections of `D` and a nonzero
  `h ∈ L(K - 2D)` make the Petri map of `D` non-injective (any `h⁰(D) ≥ 2`).
* `noThetaPencil_of_petri`: on a curve of genus `n + 1`, Petri for pencils in degree `n` and
  Petri in every rank `r ≥ 1` in degree `n - 1` give `NoThetaPencil`.
* `claimT : ClaimT` (thm:B = thm:T of `paper/degree-g-1.tex`): on the generic curve of `|L|`
  no theta-characteristic has two independent sections.
* `NoThetaPencilTwo`, `claimT_exactlyTwo`: the paper's Claim T (no theta-characteristic with
  exactly two sections) on the generic curve.
* `petriCondition_pencil_iff_noThetaPencilTwo` (prop:theta): on a curve with Petri for pencils
  in every degree `< g - 1`, Petri for pencils in degree `g - 1` holds iff no
  theta-characteristic has exactly two sections.
* `splitThinPoint_holds`: `Rigidity.SplitThinPoint`, unconditionally (the chain of
  `Spectral/PetriGMinusOne.lean`, stated on its own).
* `homIsOne_veryGeneric` (thm:T2, first sentence, very-generic form in `|L|`): outside
  countably many hypersurfaces of `|L|`, on a smooth `C_t` every base-point-free pencil of
  degree `g - 1` has `hom(E, Q) = 1`.

## Not proved here

* thm:T2 in the form "the locus `hom(E, Q) ≥ 2` does not dominate" (a proper Zariski-closed
  subset, not countably many hypersurfaces): it needs constructibility of that locus
  (`DegreeGMinusOne.HomLocusConstructible`), not proved. The family of all curves of genus `g`
  (rather than `|L|`) is not in the statement.
-/

open AlgebraicGeometry CategoryTheory TensorProduct Stacks.Zeta

universe u

namespace AbelianPetri

/-! ### Two independent sections and a section of `K - 2D` -/

section Curve

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {C : Scheme.{u}} (f : C ⟶ Spec (.of Ω))
  [IsProper f] [Smooth f] [IsCurve Ω f] [IsLocallyNoetherian C]

/-- **Two independent sections and a section of `K - 2D`.** If `s₀, s₁ ∈ L(D)` are linearly
independent and `0 ≠ h ∈ L(K - 2D)`, then `s₀ ⊗ h s₁ - s₁ ⊗ h s₀` is a nonzero element of the
kernel of the Petri map of `D`. No hypothesis on `h⁰(D)`. -/
theorem petriMap_not_injective_of_linearIndependent {D K : ClosedPoint C →₀ ℤ}
    (s : Fin 2 → (letI := ffAlg f; rrSpace f D)) (hs : letI := ffAlg f; LinearIndependent Ω s)
    {h : C.functionField} (hh : letI := ffAlg f; h ∈ rrSpace f (K - 2 • D)) (h0 : h ≠ 0) :
    ¬ Function.Injective (petriMap f D K) := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  intro hinj
  let a : rrSpace f (K - D) :=
    ⟨h * (s 0 : C.functionField), mul_mem_rrSpace_of_mem_sub_two_nsmul f hh (s 0).2⟩
  let c : rrSpace f (K - D) :=
    ⟨h * (s 1 : C.functionField), mul_mem_rrSpace_of_mem_sub_two_nsmul f hh (s 1).2⟩
  have hz : s 0 ⊗ₜ[Ω] c - s 1 ⊗ₜ[Ω] a = 0 := by
    refine hinj (Eq.trans ?_ (map_zero (petriMap f D K)).symm)
    rw [map_sub, petriMap_tmul, petriMap_tmul]
    change ((s 0 : rrSpace f D) : C.functionField) * (h * (s 1 : rrSpace f D)) -
      (s 1 : rrSpace f D) * (h * (s 0 : rrSpace f D)) = 0
    ring
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span hs).coord 0)
  have hφs : ∀ i, φ (s i) = (Module.Basis.span hs).coord 0 (Module.Basis.span hs i) := by
    intro i
    have e := congrArg (fun F => F (Module.Basis.span hs i)) hφ
    simpa [Module.Basis.span_apply] using e
  have hφ0 : φ (s 0) = 1 := by rw [hφs]; simp
  have hφ1 : φ (s 1) = 0 := by rw [hφs]; simp
  have hc : c = 0 := by
    have e := congrArg (fun z => TensorProduct.lid Ω _ (φ.rTensor _ z)) hz
    simpa [hφ0, hφ1] using e
  have hs1 : ((s 1 : rrSpace f D) : C.functionField) ≠ 0 := fun e =>
    hs.ne_zero 1 (Subtype.ext e)
  exact mul_ne_zero h0 hs1 (congrArg Subtype.val hc)

end Curve

/-! ### On a curve over `ℂ` -/

section Complex

variable {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
  [IsLocallyNoetherian C]

/-- `h⁰(D) ≥ 2` gives two linearly independent sections of `D`. -/
theorem exists_linearIndependent_pair_of_two_le_h0 {D : ClosedPoint C →₀ ℤ}
    (h : 2 ≤ h0 f D) :
    letI := ffAlg f
    ∃ s : Fin 2 → rrSpace f D, LinearIndependent ℂ s := by
  let := ffAlg f
  have : IsIntegral C := inferInstance
  have : FiniteDimensional ℂ (rrSpace f D) := rrSpaceFinite f D
  let b := Module.finBasis ℂ (rrSpace f D)
  exact ⟨b ∘ Fin.castLE h, b.linearIndependent.comp _ (Fin.castLE_injective h)⟩

/-- **No theta-characteristic with `h⁰ ≥ 2`, from Petri.** On a curve of genus `n + 1`, Petri
for pencils in degree `n = g - 1` and Petri in every rank `r ≥ 1` in degree `n - 1 = g - 2`
give `NoThetaPencil`. For `h⁰(D) = 2` this is `h0_eq_zero_of_petriCondition_pencil`; for
`h⁰(D) ≥ 3`, `D - p` has two independent sections in degree `g - 2` and a non-injective Petri
map (`petriMap_not_injective_of_linearIndependent`). -/
theorem noThetaPencil_of_petri {n : ℕ} (hg : genus f = n + 1) (h1 : PetriCondition f 1 n)
    (h2 : ∀ r : ℕ, 1 ≤ r → PetriCondition f r (n - 1)) : NoThetaPencil f := by
  intro D K hK hdeg hne
  by_contra hlt
  have hKd := hK.1
  rw [hg] at hKd
  push_cast at hKd
  have hDdeg : divDeg D = n := by omega
  rcases (show h0 f D = 2 ∨ 3 ≤ h0 f D by omega) with h2' | h3
  · apply hne
    have hP : PetriCondition f 1 (genus f - 1) := by rw [hg, Nat.add_sub_cancel]; exact h1
    exact h0_eq_zero_of_petriCondition_pencil f hP D K hK hdeg h2'
  · let := ffAlg f
    have : IsIntegral C := inferInstance
    have hD0 : D ≠ 0 := by
      rintro rfl
      have := Sanity.h0_le_one_of_deg_zero f Sanity.divDeg_zero
      omega
    obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.2 hD0
    have hle : D - Finsupp.single P 1 ≤ D := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
    have hD' : h0 f D ≤ h0 f (D - Finsupp.single P 1) + 1 := Sard.Deg.finrank_le_sub_single f D P
    have hn1 : 1 ≤ n := by
      have := Sanity.h0_le_deg_add_one f (D := D) (by omega)
      omega
    have hD'deg : divDeg (D - Finsupp.single P 1) = ((n - 1 : ℕ) : ℤ) := by
      rw [Sanity.divDeg_sub, Sanity.divDeg_point]; omega
    obtain ⟨s, hs⟩ := exists_linearIndependent_pair_of_two_le_h0 f (D := D - Finsupp.single P 1)
      (by omega)
    have hle2 : K - 2 • D ≤ K - 2 • (D - Finsupp.single P 1) := by
      rw [two_nsmul, two_nsmul]; exact sub_le_sub_left (add_le_add hle hle) K
    have hbot : rrSpace f (K - 2 • D) ≠ ⊥ := fun hb => hne (by
      change Module.finrank ℂ (rrSpace f (K - 2 • D)) = 0
      rw [hb]; exact finrank_bot ℂ _)
    obtain ⟨h, hmem, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact petriMap_not_injective_of_linearIndependent f s hs (rrSpace_mono f hle2 hmem) hh0
      (h2 (h0 f (D - Finsupp.single P 1) - 1) (by omega) _ K hK hD'deg (by omega))

/-- **No theta-characteristic with exactly two sections** (the paper's Claim T, on one curve):
if `K - 2D` has degree `0` and a nonzero section then `h⁰(D) ≠ 2`. Weaker than
`NoThetaPencil`. -/
def NoThetaPencilTwo : Prop :=
  ∀ D K : ClosedPoint C →₀ ℤ, IsCanonicalDivisor f K → 2 * divDeg D = divDeg K →
    h0 f (K - 2 • D) ≠ 0 → h0 f D ≠ 2

omit [IsProper f] [Smooth f] [IsCurve ℂ f] [IsLocallyNoetherian C] in
theorem noThetaPencilTwo_of_noThetaPencil [IsProper f] [Smooth f] [IsCurve ℂ f]
    [IsLocallyNoetherian C] (h : NoThetaPencil f) : NoThetaPencilTwo f :=
  fun D K hK hdeg hne h2 => by have := h D K hK hdeg hne; omega

/-- **prop:theta.** On a curve with Petri for pencils in every degree `< g - 1`: Petri for
pencils in degree `g - 1` holds iff no theta-characteristic has exactly two sections. The two
directions are `h0_eq_zero_of_petriCondition_pencil` and the proof of
`petriCondition_pencil_of_noThetaPencil`, which uses its hypothesis only at `h⁰ = 2`. -/
theorem petriCondition_pencil_iff_noThetaPencilTwo
    (hlow : ∀ d : ℕ, (d : ℤ) < genus f - 1 → PetriCondition f 1 d) :
    PetriCondition f 1 (genus f - 1) ↔ NoThetaPencilTwo f := by
  refine ⟨fun hP D K hK hdeg hne h2 => hne (h0_eq_zero_of_petriCondition_pencil f hP D K hK
    hdeg h2), fun hT => ?_⟩
  intro D K hK hdeg hh0
  obtain ⟨D', hle, hbpf, hh⟩ := basePointRemoval f D (by omega)
  refine petri_of_removal f hle hh (by omega) ?_
  have hd0 : 0 ≤ divDeg D' := Sanity.deg_nonneg_of_h0_pos f (by omega)
  have hd1 := divDeg_mono hle
  by_cases hlt : divDeg D' < genus f - 1
  · exact hlow (divDeg D').toNat (by omega) D' K hK (by omega) (by omega)
  · refine petriMap_injective_of_basePointFree_pencil f hbpf (by omega)
      (rrSpace_eq_bot_of_h0_eq_zero f ?_)
    have hKd := hK.1
    by_cases he : 2 * divDeg D' = divDeg K
    · by_contra hne
      exact hT D' K hK he hne (by omega)
    · exact Sanity.h0_eq_zero_of_deg_neg f (by rw [divDeg_sub_two_nsmul]; omega)

end Complex

/-- `NoThetaPencilTwo` for a curve that is known to be smooth and projective by a proof. -/
def NoThetaPencilTwo' {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) : Prop :=
  ∀ [IsProper f] [Smooth f] [IsCurve ℂ f] [IsLocallyNoetherian C], NoThetaPencilTwo f

/-! ### The generic curve of `|L|` -/

/-- **thm:B (= thm:T, Lean's `ClaimT`), proved.** On the generic curve of `|L|`, under the
hypotheses of `MainTheorem`, no theta-characteristic has two independent sections: Petri for
pencils in degree `g - 1` (`petri_pencils_degree_gMinusOne`) and the main theorem in degree
`g - 2` (`mainTheorem`, part 2), through `noThetaPencil_of_petri`. -/
theorem claimT : ClaimT := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  refine Generically.mono ?_ (Generically.and (mainTheorem X hdim L hamp n hn hh0 hNS).2
    (Spectral.Reconstruct.petri_pencils_degree_gMinusOne hdim hamp hn hh0 hNS))
  rintro t ⟨⟨hsm, hpet⟩, -, hpen⟩ -
  unfold NoThetaPencil'
  intro _ _ _ _
  exact noThetaPencil_of_petri _ hsm.2 (hpen n) fun r hr => hpet r (n - 1) hr (by omega)

/-- **Claim T of the paper, proved.** On the generic curve of `|L|`, under the hypotheses of
`MainTheorem`, no theta-characteristic has exactly two sections. -/
theorem claimT_exactlyTwo :
    ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
    ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
    ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      Generically X L n (fun t =>
        IsSmoothCurveOfGenus X L t (n + 1) → NoThetaPencilTwo' (curveOf X L t)) := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  refine Generically.mono ?_ (claimT X hdim L hamp n hn hh0 hNS)
  intro t hT hsm
  unfold NoThetaPencilTwo'
  intro _ _ _ _
  exact noThetaPencilTwo_of_noThetaPencil _ (hT hsm)

/-! ### thm:T2, very generically -/

section T2

open Rigidity DegreeGMinusOne PencilChiZero Spectral.Reconstruct

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- **`SplitThinPoint`, unconditionally**: for every non-closed point `x` of `X`, outside
countably many hypersurfaces of `|L|`, every base-point-free pencil of degree `n` on a smooth
`C_t` with a rational quotient datum over `x` has `hom(E, Q) = 1`. The chain of
`Spectral/PetriGMinusOne.lean` (`splitThinPoint_of_m5Zero`, `m5ZeroAt_of_inputs` and its six
proved inputs). -/
theorem splitThinPoint_holds : SplitThinPoint X L n :=
  splitThinPoint_of_m5Zero hdim hamp hn hh0 hNS fun x _ =>
    m5ZeroAt_of_inputs hdim hamp hn hh0 hNS ptPull (pullTwist X) pullFold pullComp
      (pencilConst X) (matTwist X) x

/-- **thm:T2, first sentence, very-generic form in `|L|`.** Outside countably many
hypersurfaces of `|L|`, on a smooth `C_t` of genus `g = n + 1` every base-point-free pencil of
degree `g - 1` has `hom(E, Q) = 1`. -/
theorem homIsOne_veryGeneric :
    VeryGenerically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) → HomIsOneAt X L n t) :=
  homIsOne_veryGeneric_of_splitThinPoint hdim hamp hn hh0 hNS
    (formsDescend_of_formsInvariant hdim hamp hn hh0 hNS (formsInvariant X L hdim))
    (countableZeroCurves X hdim) (splitThinPoint_holds hdim hamp hn hh0 hNS)

end T2

end AbelianPetri
