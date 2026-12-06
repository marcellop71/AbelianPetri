/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NormaliseG1Core
import AbelianPetri.Spectral.NormaliseG1InputsA2

/-!
# G1 at a point: the inputs of step 4

`NormaliseG1Core` reduces `G1Core X L n x` to `G1Inputs X L n x`: for every pair of pencils
`P`, `P'` over `x`, the coincidence relation `R ⊆ ℂ²` of `Z_φ`, `Z_{φ'}` is (1) Zariski closed,
(2) infinite, and (3) almost all of its fibres, in both directions, have at most one point.

## Proved

* (3): `finite_not_subsingleton_fibre`, `finite_not_subsingleton_fibre'`, from `A₂` finite for
  a pencil in general position (`Theta.exists_A2_finite_pencil`, `NormaliseG1InputsA2`, via
  `PencilAt.exists_A2`), the one-pair-of-classes structure of a fibre of `Z_φ` and (A)
  (`finite_inZ_line`: at most `dim Hom(P_p, E')` values over `p`).
* (2) reduced to the dual curves: `coincidence_infinite_of_dualCurve` (and
  `coincidence_infinite_of_common`): `R` is infinite once `dualCurve(P) ∩ dualCurve(P')` is.
* `g1Inputs_of_g1Remaining`, `normalisationTypes_of_g1Remaining`.

## NOT proved (`G1Remaining X L n x`)

* (1) `PlaneCurve.IsPlaneClosed (coincidence P.zSet P'.zSet)`: the image in `𝔸²` of the closed
  `W ×_X W' ⊆ X × 𝔸²` (`isClosed_inZ` for both pencils) under the proper projection, plus the
  Nullstellensatz description of the `ℂ`-points of a closed subset of `𝔸²_ℂ`.
* (2) B1: `(dualCurve X L P.t P.D P.K ∩ dualCurve X L P'.t P'.D P'.K).Infinite`. Both dual curves
  contain, off `φ_L = 0` and up to `a ↦ a⁻¹`, the `X`-projection of `Z₀` resp. `Z₀'`
  (`RationalQuotientDatum.fst_subset`), two curves whose generic points both map to `x`; what is
  missing is that such a projection contains all but finitely many `ℂ`-points of `closure {x}`
  (or that `{a | Hom(P_a, E') ≠ 0}` is the set of `ℂ`-points of a closed subset of `X`, which
  then contains `x` and every specialisation of `x`).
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

section Inputs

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

/-- **`A₂` for a pencil over `x`** (`Theta.exists_A2_finite_pencil`): finitely many points
`a` with `φ_L(a) ≠ 0` and `dim Hom(P_a, E) ≥ 2`. -/
theorem PencilAt.exists_A2 (P : PencilAt X L n x) :
    ∃ A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X), A₂.Finite ∧
      ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
        2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ P.s) → a ∈ A₂ :=
  Theta.exists_A2_finite_pencil hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2 P.j
    P.q P.w P.hS P.φ P.hq P.hφ P.hdeg P.hg P.hQ P.hepi P.hepi'

/-- **Finitely many `l` over any point** (`finite_inZ_line` off `K(L)`, none over `K(L)` by
D4). -/
theorem PencilAt.finite_inZ_line_any (P : PencilAt X L n x)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : {l | InZ L P.φ P.q a l}.Finite := by
  by_cases ha : KL.phi X L a = 0
  · exact Set.finite_empty.subset fun l hl => P.phi_ne_zero hdim hamp hn hh0 hNS hl ha
  · exact (_root_.AbelianPetri.Spectral.finite_inZ_line hdim hamp hNS P.j P.q P.w P.hS
      (KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS P.t P.D P.s P.hD P.hs) P.φ ha).1

/-- **(3) Almost every vertical fibre of the coincidence relation has at most one point.** Off
the finitely many `l` with a point of `A₂(P')` over them, take `(p₁, l), (p₂, l) ∈ Z_φ` with
`(p₁, l₁), (p₂, l₂) ∈ Z_{φ'}`: `φ_L(p₂) = ± φ_L(p₁)` (one pair of classes per fibre of `Z_φ`), so
`(p₁, l₂) ∈ Z_{φ'}` (saturation), and `p₁ ∉ A₂(P')` with `φ_L(p₁) ≠ 0` allows one value only
((A), `dim Hom(P_{p₁}, E') ≤ 1`). -/
theorem finite_not_subsingleton_fibre (P P' : PencilAt X L n x) :
    {l | ¬ {l' | (l, l') ∈ coincidence P.zSet P'.zSet}.Subsingleton}.Finite := by
  obtain ⟨A, hA, hA2⟩ := P'.exists_A2 hdim hamp hn hh0 hNS
  refine (hA.biUnion fun a _ => P.finite_inZ_line_any hdim hamp hn hh0 hNS a).subset
    fun l hl => ?_
  by_contra hno
  apply hl
  rintro l₁ ⟨p₁, h₁, h₁'⟩ l₂ ⟨p₂, h₂, h₂'⟩
  have h₁ : InZ L P.φ P.q p₁ l := h₁
  have h₂ : InZ L P.φ P.q p₂ l := h₂
  have h₁' : InZ L P'.φ P'.q p₁ l₁ := h₁'
  have h₂' : InZ L P'.φ P'.q p₂ l₂ := h₂'
  have hp₁ : p₁ ∉ A := fun hm => hno (Set.mem_biUnion hm h₁)
  have hφ₁ := P.phi_ne_zero hdim hamp hn hh0 hNS h₁
  have h₃ : InZ L P'.φ P'.q p₁ l₂ := by
    refine P'.inZ_of_phi hdim hamp hn hh0 hNS P'.φ P'.q P'.hφ h₂' ?_
    rcases P.phi_of_inZ hdim hamp hn hh0 hNS P.φ P.q P.hφ h₁ h₂ with h | h
    · exact Or.inl h.symm
    · right
      rw [h, neg_neg]
  obtain ⟨hf, hc⟩ := _root_.AbelianPetri.Spectral.finite_inZ_line hdim hamp hNS P'.j P'.q P'.w
    P'.hS (KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS P'.t P'.D P'.s P'.hD P'.hs) P'.φ hφ₁
  have hr : Module.finrank ℂ (fibreBundle L p₁ ⟶ lmE _ P'.s) < 2 := by
    by_contra h
    exact hp₁ (hA2 p₁ hφ₁ (by omega))
  exact (Set.ncard_le_one hf).1 (by omega) l₁ h₁' l₂ h₃

/-- **(3), the horizontal fibres** (`finite_not_subsingleton_fibre` for `(P', P)`). -/
theorem finite_not_subsingleton_fibre' (P P' : PencilAt X L n x) :
    {l' | ¬ {l | (l, l') ∈ coincidence P.zSet P'.zSet}.Subsingleton}.Finite := by
  refine (finite_not_subsingleton_fibre hdim hamp hn hh0 hNS P' P).subset fun l' hl' h => ?_
  exact hl' fun l₁ h₁ l₂ h₂ => h (mem_coincidence_comm.1 h₁) (mem_coincidence_comm.1 h₂)

/-- **(2) from common points.** Infinitely many points `a` carrying a point of both incidences
give infinitely many coincidences: each `(l, l')` comes from the finitely many `a` over `l`
(F1). -/
theorem coincidence_infinite_of_common (P P' : PencilAt X L n x)
    (h : {a | (∃ l, InZ L P.φ P.q a l) ∧ ∃ l', InZ L P'.φ P'.q a l'}.Infinite) :
    (coincidence P.zSet P'.zSet).Infinite := by
  intro hfin
  refine h ((hfin.biUnion fun r _ => (finite_inZ_fibre hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc
    P.s P.hD P.hs P.h2 P.q P.φ P.hφ r.1).1).subset ?_)
  rintro a ⟨⟨l, hl⟩, l', hl'⟩
  exact Set.mem_biUnion (x := (l, l')) ⟨a, hl, hl'⟩ hl

/-- A point of the dual curve of `P` carries a point of `Z_φ` (`fst_image_inZ_eq_curve`). -/
theorem PencilAt.exists_inZ_of_mem_dualCurve (P : PencilAt X L n x)
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (ha : a ∈ dualCurve X L P.t P.D P.K) :
    ∃ l, InZ L P.φ P.q a l := by
  obtain ⟨⟨_, l⟩, ⟨-, hz⟩, rfl⟩ := (Set.ext_iff.1 (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS
    P.t P.D P.K P.hKc P.s P.hD P.hs P.j P.q P.w P.hS P.φ) a).2 ha
  exact ⟨l, hz⟩

/-- **(2) from the dual curves**: the coincidence relation is infinite as soon as the two dual
curves share infinitely many points. -/
theorem coincidence_infinite_of_dualCurve (P P' : PencilAt X L n x)
    (h : (dualCurve X L P.t P.D P.K ∩ dualCurve X L P'.t P'.D P'.K).Infinite) :
    (coincidence P.zSet P'.zSet).Infinite :=
  coincidence_infinite_of_common hdim hamp hn hh0 hNS P P' (h.mono fun _ ha =>
    ⟨P.exists_inZ_of_mem_dualCurve hdim hamp hn hh0 hNS ha.1,
      P'.exists_inZ_of_mem_dualCurve hdim hamp hn hh0 hNS ha.2⟩)

variable (X L) in
/-- **What remains of `G1Inputs` (not proved here)**: for every pair of pencils over `x`, the
coincidence relation is Zariski closed in `ℂ²` (input (1)) and the two dual curves share
infinitely many points (input (2), B1). Input (3) is proved
(`finite_not_subsingleton_fibre`, `finite_not_subsingleton_fibre'`). -/
def G1Remaining (n : ℕ) (x : X.left) : Prop :=
  ∀ P P' : PencilAt X L n x, PlaneCurve.IsPlaneClosed (coincidence P.zSet P'.zSet) ∧
    (dualCurve X L P.t P.D P.K ∩ dualCurve X L P'.t P'.D P'.K).Infinite

/-- **`G1Inputs` from `G1Remaining`.** -/
theorem g1Inputs_of_g1Remaining (h : G1Remaining X L n x) : G1Inputs X L n x := fun P P' =>
  ⟨(h P P').1, coincidence_infinite_of_dualCurve hdim hamp hn hh0 hNS P P' (h P P').2,
    finite_not_subsingleton_fibre hdim hamp hn hh0 hNS P P',
    finite_not_subsingleton_fibre' hdim hamp hn hh0 hNS P P'⟩

/-- **Contract (i) + (ii) of `Normalise` from `G1Remaining`.** -/
theorem normalisationTypes_of_g1Remaining (h : G1Remaining X L n x) :
    NormalisationTypes X L n x (refZ X L n x) :=
  normalisationTypes_of_g1Inputs hdim hamp hn hh0 hNS
    (g1Inputs_of_g1Remaining hdim hamp hn hh0 hNS h)

end Inputs

end AbelianPetri.Spectral.Normalise
