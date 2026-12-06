/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NormaliseG1
import AbelianPetri.Spectral.NormaliseG1CoreAlg

/-!
# G1 at a point, step 4: the Möbius relation from the coincidence relation

For two pencils `P`, `P'` over the same point `x` (`PencilAt`), the **coincidence relation**
`R = {(l, l') | ∃ p, (p, l) ∈ Z_φ ∧ (p, l') ∈ Z_{φ'}} ⊆ ℂ²` (`coincidence`). This file reduces
`G1Core X L n x` (hence `NormalisationAt` and `NormalisationTypes` at `refZ`) to properties of
`R` alone, and proves the part of them that follows from the existing fibre lemmas.

## Proved

* `affineRelated_of_mobiusCoincide`: if `(M(l), l) ∈ R` for infinitely many `l` and one Möbius
  `M`, then `Z_φ` is an affine image of `Z_{φ'}` (closure argument + one common point fixes a
  fibre; the pole of `M` is excluded by D4, so `M` is affine).
* `finite_coincidence_fibre`: every fibre of `R` is finite (F1, D4, (A)), in both directions.
* `mobiusCoincide_of_inputs`: from `CoincidenceInputs` (via
  `PlaneCurve.exists_mobius_of_isPlaneClosed`).
* `genericMobius_of_affineRelated`, `g1Core_of_g1Inputs`, `normalisationAt_of_g1Inputs`,
  `normalisationTypes_of_g1Inputs`.

## NOT proved (the hypothesis `G1Inputs X L n x`)

For every pair of pencils over `x`, `CoincidenceInputs`:
* `R` Zariski closed in `ℂ²` (`PlaneCurve.IsPlaneClosed`): image of the closed set
  `W ×_X W' ⊆ X × 𝔸²` under the proper projection, with `ℂ`-points of a closed subset of `𝔸²`
  the common zeros of an ideal (scheme-theoretic; not formalised);
* `R` infinite (B1: the two incidence curves share infinitely many points);
* all but finitely many fibres of `R`, in each direction, have at most one point (from `A₂`
  finite and A3; `A₂` is proved finite only inside `Theta`'s route T, from the general-position
  hypotheses that `PencilAt` now carries).
The route through `κ(x)` and the action of `H_x` (steps 1–3 of the plan) is not used.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Normalise

open Stacks.AlgebraicGeometry.ReflexiveModules
open KLVanish DegDiv ExceptionalCurveContraction PencilIncidenceFibres
open DegreeGMinusOne (dualCurve PtIn)
open AbelianPetri.PencilFamily PencilIncidence IncidenceScheme IncidenceRational

attribute [local instance] AlgebraicGeometry.modulesLinear

section Coincide

variable {X : Over (Spec (.of ℂ))}

/-- **The coincidence relation** of two incidences: the pairs `(l, l')` such that some `ℂ`-point
`p` has `(p, l) ∈ Z` and `(p, l') ∈ Z'`. -/
def coincidence (Z Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) : Set (ℂ × ℂ) :=
  {r | ∃ p, (p, r.1) ∈ Z ∧ (p, r.2) ∈ Z'}

/-- **Infinitely many coincidences along a Möbius graph**: for infinitely many `l`,
`(M(l), l)` is a coincidence, `M(l) = (a l + b)/(c l + d)`, `ad - bc ≠ 0`. Weaker than
`GenericMobius` (no cofinite set, no fibre equality). -/
def MobiusCoincide (Z Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) : Prop :=
  ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
    {l : ℂ | c * l + d ≠ 0 ∧ ((a * l + b) / (c * l + d), l) ∈ coincidence Z Z'}.Infinite

end Coincide

section Two

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ}
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)
  {x : X.left}

include hdim hamp hn hh0 hNS

/-- **G1 from infinitely many Möbius coincidences.** If `(M(l), l)` is a coincidence of
`Z_φ` and `Z_{φ'}` for infinitely many `l`, then `M` is affine and `Z_φ` is the image of
`Z_{φ'}` under it, as sets. The basis `(dφ - bq, aq - cφ)` of the first pencil has incidence
`Z_φ ∘ M` off the pole; it and `Z_{φ'}` are closed and share points over infinitely many `l`,
so over every `l` (`exists_ptIn_inter_of_infinite`), and one common point fixes a fibre
(`inZ_iff_of_common`): the two incidences are equal. Over the pole the first is `ker q`, over
`K(L)` (D4), the second never is: so there is no pole, `c = 0`. -/
theorem affineRelated_of_mobiusCoincide (P P' : PencilAt X L n x)
    (h : MobiusCoincide P.zSet P'.zSet) : AffineRelated P.zSet P'.zSet := by
  obtain ⟨a, b, c, d, hdet, hinf⟩ := h
  let φ'' := d • P.φ - b • P.q
  let q'' := a • P.q - c • P.φ
  have hq'' : q'' ≠ 0 := fun h0 => by
    have h1 : (-c) • P.φ + a • P.q = 0 := by rw [← h0]; simp only [q'']; module
    obtain ⟨h2, h3⟩ := eq_zero_of_smul_add_smul P.hq P.hφ h1
    exact hdet (by rw [h3, neg_eq_zero.1 h2]; ring)
  have hφ'' : ∀ e : ℂ, φ'' ≠ e • q'' := fun e h0 => hdet (by
    have h1 : (d + e * c) • P.φ + (-b - e * a) • P.q = 0 := by
      have h2 : φ'' - e • q'' = 0 := by rw [h0, sub_self]
      rw [← h2]; simp only [φ'', q'']; module
    obtain ⟨h3, h4⟩ := eq_zero_of_smul_add_smul P.hq P.hφ h1
    linear_combination a * h3 + c * h4)
  have hlin : ∀ l : ℂ, φ'' - l • q'' = (c * l + d) • P.φ - (a * l + b) • P.q := fun l => by
    simp only [φ'', q'']; module
  have hgen : ∀ l : ℂ, c * l + d ≠ 0 → ∀ p,
      InZ L φ'' q'' p l ↔ InZ L P.φ P.q p ((a * l + b) / (c * l + d)) := fun l hl p => by
    have e : φ'' - l • q'' = (c * l + d) • (P.φ - ((a * l + b) / (c * l + d)) • P.q) := by
      rw [hlin, smul_sub, smul_smul, mul_div_cancel₀ _ hl]
    exact (exists_ne_zero_iff_of_iso (kernelIsoOfEq e)).trans
      (exists_ne_zero_iff_of_iso (kernelSmulIso _ hl))
  obtain ⟨W'', hW'', hm''⟩ := P.exists_isClosed hdim hamp hn hh0 hNS φ'' q'' hq'' hφ''
  obtain ⟨W', hW', hm'⟩ := P'.exists_isClosed hdim hamp hn hh0 hNS P'.φ P'.q P'.hq P'.hφ
  let T := {r : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ | c * r.2 + d ≠ 0 ∧
    InZ L P.φ P.q r.1 ((a * r.2 + b) / (c * r.2 + d)) ∧ InZ L P'.φ P'.q r.1 r.2}
  have hT : ∀ r ∈ T, PtIn X W'' r.1 r.2 ∧ PtIn X W' r.1 r.2 := fun r hr =>
    ⟨(hm'' _ _).2 ((hgen r.2 hr.1 r.1).2 hr.2.1), (hm' _ _).2 hr.2.2⟩
  have hTinf : (Prod.snd '' T).Infinite := hinf.mono (by
    rintro l ⟨hl, p, h1, h2⟩
    exact ⟨(p, l), ⟨hl, h1, h2⟩, rfl⟩)
  -- the two incidences agree everywhere
  have heq : ∀ l p, InZ L φ'' q'' p l ↔ InZ L P'.φ P'.q p l := fun l p => by
    obtain ⟨p₀, h1, h2⟩ := exists_ptIn_inter_of_infinite hW'' hW' T hT hTinf l
    exact inZ_iff_of_common hdim hamp hn hh0 hNS P P' φ'' q'' hφ'' P'.φ P'.q P'.hφ
      ((hm'' _ _).1 h1) ((hm' _ _).1 h2) p
  -- no pole
  have hc : c = 0 := by
    by_contra hc
    set l₀ : ℂ := -d / c with hl₀
    have hpole : c * l₀ + d = 0 := by rw [hl₀]; field_simp; ring
    have hval : a * l₀ + b ≠ 0 := by
      intro h0
      apply hdet
      have : c * (a * l₀ + b) = 0 := by rw [h0, mul_zero]
      rw [hl₀] at this
      field_simp at this
      linear_combination -this
    obtain ⟨p₀, h1, h2⟩ := exists_ptIn_inter_of_infinite hW'' hW' T hT hTinf l₀
    have e : φ'' - l₀ • q'' = (-(a * l₀ + b)) • P.q := by
      rw [hlin, hpole, zero_smul, zero_sub, neg_smul]
    have h0 := (P.hom_kernel_q_iff hdim hamp hn hh0 hNS p₀).1
      ((exists_ne_zero_iff_of_iso ((kernelIsoOfEq e).trans
        (kernelSmulIso _ (neg_ne_zero.2 hval)))).1 ((hm'' _ _).1 h1))
    exact P'.phi_ne_zero hdim hamp hn hh0 hNS ((hm' _ _).1 h2) h0
  subst hc
  have hd : d ≠ 0 := fun h0 => hdet (by rw [h0]; ring)
  have ha : a ≠ 0 := fun h0 => hdet (by rw [h0]; ring)
  have hα : a / d ≠ 0 := div_ne_zero ha hd
  refine ⟨a / d, b / d, hα, ?_⟩
  ext ⟨p, l⟩
  constructor
  · intro hz
    refine ⟨(p, (l - b / d) / (a / d)), ?_, ?_⟩
    · change InZ L P'.φ P'.q p _
      rw [← heq, hgen _ (by rw [zero_mul, zero_add]; exact hd)]
      have hv : (a * ((l - b / d) / (a / d)) + b) / (0 * ((l - b / d) / (a / d)) + d) = l := by
        field_simp; ring
      rw [hv]
      exact hz
    · simp only [Prod.mk.injEq, true_and]
      field_simp; ring
  · rintro ⟨⟨p', l'⟩, hz, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h1 := (heq l' p').2 hz
    rw [hgen _ (by rw [zero_mul, zero_add]; exact hd)] at h1
    have hv : (a * l' + b) / (0 * l' + d) = a / d * l' + b / d := by
      rw [zero_mul, zero_add, add_div, mul_div_right_comm]
    rw [hv] at h1
    exact h1

end Two

/-! ### The coincidence relation of two pencils over `x`, and the inputs of step 4 -/

section Inputs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
theorem mem_coincidence_comm {Z Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)} {l l' : ℂ} :
    (l, l') ∈ coincidence Z Z' ↔ (l', l) ∈ coincidence Z' Z :=
  ⟨fun ⟨p, h, h'⟩ => ⟨p, h', h⟩, fun ⟨p, h', h⟩ => ⟨p, h, h'⟩⟩

variable (X L) in
/-- **The inputs of step 4 for two pencils over `x` (not proved here).** For the coincidence
relation `R` of `Z_φ` and `Z_{φ'}`: `R` is Zariski closed in `ℂ²` (it is the image of the closed
`W ×_X W'` under the proper projection `X × 𝔸² → 𝔸²`), infinite (B1: infinitely many common
points of the two incidence curves), and all but finitely many of its fibres in either
direction have at most one point (`A₂` finite and A3). -/
def CoincidenceInputs {n : ℕ} {x : X.left} (P P' : PencilAt X L n x) : Prop :=
  PlaneCurve.IsPlaneClosed (coincidence P.zSet P'.zSet) ∧
    (coincidence P.zSet P'.zSet).Infinite ∧
    {l | ¬ {l' | (l, l') ∈ coincidence P.zSet P'.zSet}.Subsingleton}.Finite ∧
    {l' | ¬ {l | (l, l') ∈ coincidence P.zSet P'.zSet}.Subsingleton}.Finite

variable (X L) in
/-- `CoincidenceInputs` for every pair of pencils over `x`. -/
def G1Inputs (n : ℕ) (x : X.left) : Prop :=
  ∀ P P' : PencilAt X L n x, CoincidenceInputs X L P P'

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `AffineRelated` gives `GenericMobius` (`c = 0`, `d = 1`, no exceptional set). -/
theorem genericMobius_of_affineRelated {Z Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)}
    (h : AffineRelated Z Z') : GenericMobius Z Z' := by
  obtain ⟨α, β, hα, rfl⟩ := h
  refine ⟨α, β, 0, 1, by simpa using hα, ∅, Set.finite_empty, fun l _ _ p => ?_⟩
  rw [zero_mul, zero_add, div_one]
  refine ⟨fun ⟨⟨p', l'⟩, hm, he⟩ => ?_, fun hm => ⟨(p, l), hm, rfl⟩⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have : l' = l := mul_left_cancel₀ hα (add_right_cancel he)
  rwa [this] at hm

variable (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ}
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)
  {x : X.left}

include hdim hamp hn hh0 hNS

/-- **The fibres of the coincidence relation are finite** (proved): over `l` there are finitely
many `p` with `(p, l) ∈ Z_φ` (F1), each with `φ_L(p) ≠ 0` (D4), hence on finitely many lines
`(p, l') ∈ Z_{φ'}` (A). -/
theorem finite_coincidence_fibre (P P' : PencilAt X L n x) (l : ℂ) :
    {l' | (l, l') ∈ coincidence P.zSet P'.zSet}.Finite := by
  have hF := (finite_inZ_fibre hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2 P.q
    P.φ P.hφ l).1
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS P'.t P'.D P'.s P'.hD P'.hs
  refine (hF.biUnion fun p hp => (_root_.AbelianPetri.Spectral.finite_inZ_line hdim hamp hNS
    P'.j P'.q P'.w P'.hS hE P'.φ (P.phi_ne_zero hdim hamp hn hh0 hNS hp)).1).subset ?_
  rintro l' ⟨p, hp, hp'⟩
  exact Set.mem_biUnion (x := p) hp hp'

/-- **Step 4 from its inputs**: the plane-curve lemma `exists_mobius_of_isPlaneClosed` gives
infinitely many coincidences along a Möbius graph. -/
theorem mobiusCoincide_of_inputs (P P' : PencilAt X L n x) (h : CoincidenceInputs X L P P') :
    MobiusCoincide P.zSet P'.zSet := by
  obtain ⟨hcl, hinf, hv1, hh1⟩ := h
  refine PlaneCurve.exists_mobius_of_isPlaneClosed hcl hinf
    (finite_coincidence_fibre hdim hamp hn hh0 hNS P P') (fun l' => ?_) hv1 hh1
  refine (finite_coincidence_fibre hdim hamp hn hh0 hNS P' P l').subset fun l hl => ?_
  exact mem_coincidence_comm.1 hl

/-- **`G1Core` from `G1Inputs`.** -/
theorem g1Core_of_g1Inputs (hI : G1Inputs X L n x) : G1Core X L n x := fun P P' =>
  genericMobius_of_affineRelated (affineRelated_of_mobiusCoincide hdim hamp hn hh0 hNS P P'
    (mobiusCoincide_of_inputs hdim hamp hn hh0 hNS P P' (hI P P')))

/-- **`NormalisationAt` at `x` from `G1Inputs`**, with the reference incidence `refZ`. -/
theorem normalisationAt_of_g1Inputs (hI : G1Inputs X L n x) :
    NormalisationAt X L n x (refZ X L n x) :=
  normalisationAt_of_g1Core hdim hamp hn hh0 hNS x (g1Core_of_g1Inputs hdim hamp hn hh0 hNS hI)

/-- **Contract (i) + (ii) of `Normalise` from `G1Inputs`.** -/
theorem normalisationTypes_of_g1Inputs (hI : G1Inputs X L n x) :
    NormalisationTypes X L n x (refZ X L n x) :=
  normalisationTypes_of_g1Core hdim hamp hn hh0 hNS x (g1Core_of_g1Inputs hdim hamp hn hh0 hNS hI)

end Inputs

end AbelianPetri.Spectral.Normalise
