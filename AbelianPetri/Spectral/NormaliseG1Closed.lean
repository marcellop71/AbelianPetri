/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NormaliseG1Inputs

/-!
# G1 at a point: the coincidence relation is Zariski closed (input (1) of `G1Remaining`)

## Proved

* `isPlaneClosed_ptIn`: for `X` proper over `ℂ` and closed `Z₁, Z₂ ⊆ X × 𝔸¹`, the set of
  `(l, l') ∈ ℂ²` such that some `ℂ`-point `a` of `X` has `(a, l) ∈ Z₁` and `(a, l') ∈ Z₂` is the
  common zero set of a set of polynomials in `ℂ[X][Y]` (`PlaneCurve.IsPlaneClosed`).
  Proof: `𝔸² = Spec ℂ[X][Y]` (`plane`), `X × 𝔸²` the pullback of `X → Spec ℂ` along
  `𝔸² → Spec ℂ`; `W = q₁⁻¹ Z₁ ∩ q₂⁻¹ Z₂` is closed (`qᵢ : X × 𝔸² → X × 𝔸¹`), its image `V` under
  the proper projection to `𝔸²` is closed, so `V = V(I)`. A `ℂ`-point `(u, v)` of `𝔸²` is the
  prime `ker (evalEval u v)`, in `V(I)` iff every `F ∈ I` vanishes at `(u, v)`. A point of `W`
  over it gives, through a closed point of the (Jacobson) fibre and `pointOfClosedPoint`, a
  `ℂ`-point of `X × 𝔸²` over `(u, v)` in `W`, whose `X`-component is the required `a`.
* `isPlaneClosed_coincidence`: input (1) of `G1Remaining`, `IsPlaneClosed (coincidence P.zSet
  P'.zSet)` for two pencils over `x` (`PencilAt.exists_isClosed` for both).
* `g1Remaining_of_dualCurve`: `G1Remaining X L n x` from input (2) alone.

## Not proved here

Input (2) of `G1Remaining` (B1, the two dual curves share infinitely many points).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Polynomial Polynomial.Bivariate

namespace AbelianPetri.Spectral.Normalise

open PencilFamily PencilIncidence
open DegreeGMinusOne (PtIn)

/-! ### The affine plane and `X × 𝔸²` -/

section Plane

/-- The affine plane `𝔸² = Spec ℂ[X][Y]` (`X` the inner variable). -/
noncomputable abbrev plane : Scheme.{0} := Spec (.of ℂ[X][Y])

/-- Its structure map. -/
noncomputable abbrev planeStr : plane ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X][Y]))

/-- The first coordinate `𝔸² → 𝔸¹` (the inner variable). -/
noncomputable abbrev planeFst : plane ⟶ aff1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ[X] →+* ℂ[X][Y]))

/-- The second coordinate `𝔸² → 𝔸¹` (the outer variable). -/
noncomputable abbrev planeSnd : plane ⟶ aff1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) (Polynomial.X : ℂ[X][Y])).toRingHom)

/-- The `ℂ`-point `(u, v)` of `𝔸²`. -/
noncomputable abbrev planePt (u v : ℂ) : Spec (.of ℂ) ⟶ plane :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalEvalRingHom u v))

theorem planeFst_aff1Str : planeFst ≫ aff1Str = planeStr := by
  rw [← Spec.map_comp]
  congr 1

theorem planeSnd_aff1Str : planeSnd ≫ aff1Str = planeStr := by
  rw [← Spec.map_comp]
  congr 1
  ext c
  simp [Polynomial.algebraMap_apply]

theorem planePt_planeFst (u v : ℂ) : planePt u v ≫ planeFst = aff1Pt u := by
  rw [← Spec.map_comp]
  congr 1
  ext p
  · simp
  · simp

theorem planePt_planeSnd (u v : ℂ) : planePt u v ≫ planeSnd = aff1Pt v := by
  rw [← Spec.map_comp]
  congr 1
  ext p
  · simp [Polynomial.algebraMap_apply]
  · simp

theorem planePt_planeStr (u v : ℂ) : planePt u v ≫ planeStr = 𝟙 _ := by
  rw [← planeFst_aff1Str, ← Category.assoc, planePt_planeFst, aff1Pt_aff1Str]

instance : LocallyOfFiniteType planeStr := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The unique point of `Spec ℂ`, as a point of the scheme. -/
noncomputable def specPt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ

/-- The ideal of the point `Spec ψ`, `ψ : R → ℂ`, is `ker ψ`. -/
theorem mem_asIdeal_spec_map_iff {R : CommRingCat} (ψ : R ⟶ CommRingCat.of ℂ) (F : R) :
    F ∈ PrimeSpectrum.asIdeal (R := R) ((Spec.map ψ) specPt) ↔
      ψ.hom F = 0 := by
  change F ∈ (PrimeSpectrum.comap ψ.hom (IsLocalRing.closedPoint ℂ)).asIdeal ↔ _
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    Ideal.eq_bot_of_prime (IsLocalRing.closedPoint ℂ).asIdeal, Ideal.mem_bot]

/-- A ring map `ℂ[X][Y] → ℂ` over `ℂ` is evaluation at its values on the two variables. -/
theorem ringHom_eq_evalEvalRingHom (ψ : ℂ[X][Y] →+* ℂ)
    (hψ : ∀ c : ℂ, ψ (algebraMap ℂ ℂ[X][Y] c) = c) :
    ψ = Polynomial.evalEvalRingHom (ψ (Polynomial.C Polynomial.X)) (ψ Polynomial.X) := by
  have h : ψ.comp Polynomial.C = (Polynomial.evalEvalRingHom (ψ (Polynomial.C Polynomial.X))
      (ψ Polynomial.X)).comp Polynomial.C :=
    Polynomial.ringHom_ext (fun c => by simpa [Polynomial.algebraMap_apply] using hψ c)
      (by simp)
  exact Polynomial.ringHom_ext (fun p => congrArg (fun f : ℂ[X] →+* ℂ => f p) h) (by simp)

variable (X : Over (Spec (.of ℂ)))

/-- `X × 𝔸²`. -/
noncomputable abbrev famPlane : Scheme.{0} := pullback X.hom planeStr

/-- The projection `X × 𝔸² → 𝔸²`. -/
noncomputable abbrev famPlaneProj : famPlane X ⟶ plane := pullback.snd X.hom planeStr

/-- `X × 𝔸² → X × 𝔸¹`, `(a, l, l') ↦ (a, l)`. -/
noncomputable def famPlaneFst : famPlane X ⟶ fam X :=
  pullback.lift (pullback.fst X.hom planeStr) (famPlaneProj X ≫ planeFst) (by
    rw [pullback.condition, Category.assoc, planeFst_aff1Str])

/-- `X × 𝔸² → X × 𝔸¹`, `(a, l, l') ↦ (a, l')`. -/
noncomputable def famPlaneSnd : famPlane X ⟶ fam X :=
  pullback.lift (pullback.fst X.hom planeStr) (famPlaneProj X ≫ planeSnd) (by
    rw [pullback.condition, Category.assoc, planeSnd_aff1Str])

end Plane

/-! ### The image of `Z₁ ×_X Z₂` in `𝔸²` -/

section Closed

variable {X : Over (Spec (.of ℂ))} [IsProper X.hom]

/-- **The coincidence set of two closed subsets of `X × 𝔸¹` is Zariski closed in `ℂ²`**, for
`X` proper over `ℂ`: the pairs `(l, l')` with a `ℂ`-point `a` of `X`, `(a, l) ∈ Z₁` and
`(a, l') ∈ Z₂`, are the common zeros of a set of polynomials in `ℂ[X][Y]`. -/
theorem isPlaneClosed_ptIn {Z₁ Z₂ : Set (fam X)} (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) :
    PlaneCurve.IsPlaneClosed {r : ℂ × ℂ | ∃ a, PtIn X Z₁ a r.1 ∧ PtIn X Z₂ a r.2} := by
  set W : Set (famPlane X) := (famPlaneFst X).base ⁻¹' Z₁ ∩ (famPlaneSnd X).base ⁻¹' Z₂
  have hW : IsClosed W :=
    (h₁.preimage (famPlaneFst X).continuous).inter (h₂.preimage (famPlaneSnd X).continuous)
  have hV : IsClosed ((famPlaneProj X).base '' W) := (famPlaneProj X).isClosedMap _ hW
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus (R := ℂ[X][Y]) _).1 hV
  have hmem : ∀ u v (F : ℂ[X][Y]), F ∈ PrimeSpectrum.asIdeal (R := ℂ[X][Y])
      ((planePt u v) specPt) ↔ Polynomial.evalEval u v F = 0 :=
    fun u v F =>
      (mem_asIdeal_spec_map_iff (CommRingCat.ofHom (Polynomial.evalEvalRingHom u v)) F).trans
        (by simp)
  have key : ∀ u v, (∃ a, PtIn X Z₁ a u ∧ PtIn X Z₂ a v) ↔
      (planePt u v) specPt ∈ (famPlaneProj X).base '' W := by
    intro u v
    constructor
    · rintro ⟨a, ha₁, ha₂⟩
      have ha : a.left ≫ X.hom = 𝟙 _ := Over.w a
      let s : Spec (.of ℂ) ⟶ famPlane X :=
        pullback.lift a.left (planePt u v) (by rw [ha, planePt_planeStr]; rfl)
      have e₁ : s ≫ famPlaneFst X = incPt a u := by
        refine pullback.hom_ext ?_ ?_
        · simp [s, famPlaneFst, incPt]
        · simp [s, famPlaneFst, incPt, planePt_planeFst]
      have e₂ : s ≫ famPlaneSnd X = incPt a v := by
        refine pullback.hom_ext ?_ ?_
        · simp [s, famPlaneSnd, incPt]
        · simp [s, famPlaneSnd, incPt, planePt_planeSnd]
      refine ⟨s specPt, ⟨?_, ?_⟩, ?_⟩
      · change (famPlaneFst X) (s specPt) ∈ Z₁
        rw [← Scheme.Hom.comp_apply, e₁]
        exact ha₁
      · change (famPlaneSnd X) (s specPt) ∈ Z₂
        rw [← Scheme.Hom.comp_apply, e₂]
        exact ha₂
      · rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
    · rintro ⟨w, hwW, hw⟩
      have : JacobsonSpace (famPlane X) :=
        LocallyOfFiniteType.jacobsonSpace (famPlaneProj X ≫ planeStr)
      have hpt : IsClosed {(planePt u v) specPt} := by
        refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := ℂ[X][Y]) _).2 ?_
        have he : PrimeSpectrum.asIdeal (R := ℂ[X][Y])
            ((planePt u v) specPt) =
            RingHom.ker (Polynomial.evalEvalRingHom u v) := by
          ext F
          rw [hmem, RingHom.mem_ker, Polynomial.coe_evalEvalRingHom]
        rw [he]
        exact RingHom.ker_isMaximal_of_surjective _ fun c =>
          ⟨Polynomial.C (Polynomial.C c), by simp⟩
      obtain ⟨y, ⟨hyW, hy⟩, hyc⟩ := nonempty_inter_closedPoints
        (Z := W ∩ (famPlaneProj X).base ⁻¹' {(planePt u v) specPt})
        ⟨w, hwW, hw⟩ (hW.inter (hpt.preimage (famPlaneProj X).continuous)).isLocallyClosed
      have hyc' : IsClosed ({y} : Set (famPlane X)) := mem_closedPoints_iff.1 hyc
      set p := pointOfClosedPoint (famPlaneProj X ≫ planeStr) y hyc'
      have hp : p ≫ famPlaneProj X ≫ planeStr = 𝟙 _ := pointOfClosedPoint_comp _ y hyc'
      have hpy : p specPt = y := pointOfClosedPoint_apply _ y hyc' _
      set ψ := Spec.preimage (p ≫ famPlaneProj X)
      have hψ : Spec.map ψ = p ≫ famPlaneProj X := Spec.map_preimage _
      have hψc : ∀ c : ℂ, ψ.hom (algebraMap ℂ ℂ[X][Y] c) = c := by
        intro c
        have h := hp
        rw [← Category.assoc, ← hψ, ← Spec.map_comp, ← Spec.map_id] at h
        exact congrArg (fun f => f.hom c) (Spec.map_injective h)
      have hker : ∀ F, ψ.hom F = 0 ↔ Polynomial.evalEval u v F = 0 := by
        intro F
        have hq : (Spec.map ψ) specPt = (planePt u v) specPt := by
          rw [hψ, Scheme.Hom.comp_apply, hpy]
          exact hy
        rw [← mem_asIdeal_spec_map_iff, ← hmem, hq]
      have hu : ψ.hom (Polynomial.C Polynomial.X) = u := by
        have h := (hker (Polynomial.C Polynomial.X - Polynomial.C (Polynomial.C u))).2
          (by simp [Polynomial.evalEval_C])
        have hc := hψc u
        rw [Polynomial.algebraMap_apply] at hc
        rw [map_sub, sub_eq_zero] at h
        rw [h]
        simpa using hc
      have hv : ψ.hom Polynomial.X = v := by
        have h := (hker (Polynomial.X - Polynomial.C (Polynomial.C v))).2 (by simp)
        have hc := hψc v
        rw [Polynomial.algebraMap_apply] at hc
        rw [map_sub, sub_eq_zero] at h
        rw [h]
        simpa using hc
      have hpp : p ≫ famPlaneProj X = planePt u v := by
        rw [← hψ]
        congr 1
        ext1
        rw [ringHom_eq_evalEvalRingHom ψ.hom hψc, hu, hv]
        rfl
      let a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X := Over.homMk (p ≫ pullback.fst X.hom planeStr) (by
        rw [Category.assoc, pullback.condition]
        exact hp)
      have e₁ : incPt a u = p ≫ famPlaneFst X := by
        refine pullback.hom_ext ?_ ?_
        · simp [a, famPlaneFst, incPt]
        · simp [famPlaneFst, incPt, reassoc_of% hpp, planePt_planeFst]
      have e₂ : incPt a v = p ≫ famPlaneSnd X := by
        refine pullback.hom_ext ?_ ?_
        · simp [a, famPlaneSnd, incPt]
        · simp [famPlaneSnd, incPt, reassoc_of% hpp, planePt_planeSnd]
      refine ⟨a, ?_, ?_⟩
      · change (incPt a u) specPt ∈ Z₁
        rw [e₁, Scheme.Hom.comp_apply, hpy]
        exact hyW.1
      · change (incPt a v) specPt ∈ Z₂
        rw [e₂, Scheme.Hom.comp_apply, hpy]
        exact hyW.2
  refine ⟨I, Set.ext fun r => ?_⟩
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, key, hI]
  refine (PrimeSpectrum.mem_zeroLocus (R := ℂ[X][Y]) _ _).trans ?_
  exact ⟨fun h F hF => (hmem r.1 r.2 F).1 (h hF), fun h F hF => (hmem r.1 r.2 F).2 (h F hF)⟩

end Closed

/-! ### Input (1) of `G1Remaining` -/

section Pencil

open Stacks.Zeta
open scoped CategoryTheory.MonObj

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

/-- **Input (1) of `G1Remaining`: the coincidence relation of two pencils over `x` is Zariski
closed in `ℂ²`** (`isPlaneClosed_ptIn` for the closed incidences of `PencilAt.exists_isClosed`). -/
theorem isPlaneClosed_coincidence (P P' : PencilAt X L n x) :
    PlaneCurve.IsPlaneClosed (coincidence P.zSet P'.zSet) := by
  obtain ⟨W, hW, hm⟩ := P.exists_isClosed hdim hamp hn hh0 hNS P.φ P.q P.hq P.hφ
  obtain ⟨W', hW', hm'⟩ := P'.exists_isClosed hdim hamp hn hh0 hNS P'.φ P'.q P'.hq P'.hφ
  have he : coincidence P.zSet P'.zSet = {r : ℂ × ℂ | ∃ a, PtIn X W a r.1 ∧ PtIn X W' a r.2} :=
    Set.ext fun r => exists_congr fun a => and_congr (hm a r.1).symm (hm' a r.2).symm
  rw [he]
  exact isPlaneClosed_ptIn hW hW'

/-- **`G1Remaining` is B1 alone**: input (1) is `isPlaneClosed_coincidence`. -/
theorem g1Remaining_of_dualCurve
    (h : ∀ P P' : PencilAt X L n x,
      (DegreeGMinusOne.dualCurve X L P.t P.D P.K ∩
        DegreeGMinusOne.dualCurve X L P'.t P'.D P'.K).Infinite) :
    G1Remaining X L n x := fun P P' =>
  ⟨isPlaneClosed_coincidence hdim hamp hn hh0 hNS P P', h P P'⟩

end Pencil

end AbelianPetri.Spectral.Normalise
