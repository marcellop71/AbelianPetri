/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NormaliseG1Inputs

/-!
# G1 at a point, input (2): the dual curves of two pencils over `x` meet infinitely often (B1)

For two pencils `P`, `P'` over `x` (`PencilAt`):
`(dualCurve X L P.t P.D P.K ∩ dualCurve X L P'.t P'.D P'.K).Infinite` (`infinite_dualCurve_inter`),
which `NormaliseG1Inputs.coincidence_infinite_of_dualCurve` turns into input (2) of `G1Inputs`.

## Proof (semicontinuity route)

* `PencilAt.exists_isClosed_hom`: `{a | Hom(P_a, E) ≠ 0}` is the set of `ℂ`-points of the
  closed set `supp Φ²(𝒲)` (`𝒲 = lmDual`, `Theta.notMem_supp_thetaFunctor_iff`,
  `Theta.finrank_hom_dualSheaf_eq`, `SheafOfModules.isClosed_supp`).
* `PencilAt.mem_dualCurve_iff`, `PencilAt.mem_dualCurve_of_inv`: the dual curve is
  `{φ_L ≠ 0} ∩` that locus, and is stable under `a ↦ a⁻¹`.
* `PencilAt.mem_of_isClosed_hom`: `x` lies in the locus of `P'`. The closed points of the
  (Jacobson, integral) datum curve `Z₀'` lie over the locus or over `K(L)`; `eq_univ_or_eq_univ`
  and the datum's `cover` exclude the second, so the generic point of `Z₀'` maps into the locus.
* `infinite_dualCurve_inter`: the `ℂ`-points of `Z₀` (datum of `P`) specialise from `x`, so they
  lie in the locus of `P'`; off `K(L)` they lie in both dual curves, and their classes cover,
  up to sign, the infinitely many classes of the dual curve of `P`.

## Result and what is NOT proved

`normalisationTypes_of_isPlaneClosed`: `NormalisationTypes X L n x (refZ X L n x)` from input
(1) alone, `PlaneCurve.IsPlaneClosed (coincidence P.zSet P'.zSet)` for every pair of pencils over
`x`. Input (1) is not proved here.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Normalise

open Stacks.AlgebraicGeometry.ReflexiveModules
open KLVanish DegDiv ExceptionalCurveContraction PencilIncidenceFibres
open DegreeGMinusOne (dualCurve PtIn)
open AbelianPetri.PencilFamily PencilIncidence IncidenceScheme IncidenceRational
open AbelianPetri.Rigidity (genPt toX)

attribute [local instance] AlgebraicGeometry.modulesLinear KernelsDet.ofRank_one

section Coordinate

variable {X : Over (Spec (.of ℂ))}

/-- The `X`-coordinate of a closed point of `Z₀` over `(a, l)` is `a`. -/
theorem toX_eq_pointOf (Z₀ : Closeds (fam X)) (w : redSub Z₀) {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X}
    {l : ℂ} (h : (redι Z₀).base w = (incPt a l).base (IsLocalRing.closedPoint ℂ)) :
    (toX X Z₀).base w = pointOf X a := by
  change (famX X).base ((redι Z₀).base w) = _
  rw [h]
  exact congrArg (fun k ↦ k.base (IsLocalRing.closedPoint ℂ)) (incPt_famX a l)

end Coordinate

section B1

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

/-- **`{a | Hom(P_a, E) ≠ 0}` is the set of `ℂ`-points of a closed subset of `X`**: the support
of `𝒯 = Φ²(𝒲)`, `𝒲 = lmDual` (coherent, so its support is closed). At a `ℂ`-point `a`,
`a ∉ supp 𝒯 ↔ h²(𝒲 ⊗ P_a) = 0` (`Theta.notMem_supp_thetaFunctor_iff`) and
`h²(𝒲 ⊗ P_a) = dim Hom(P_a, 𝒲^∨)` (`Theta.finrank_hom_dualSheaf_eq`), `𝒲^∨ = E`. -/
theorem PencilAt.exists_isClosed_hom (P : PencilAt X L n x) :
    ∃ S : Set X.left, IsClosed S ∧ ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      pointOf X a ∈ S ↔ ∃ u : fibreBundle L a ⟶ lmE _ P.s, u ≠ 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hM := pushedCoherent X L P.t P.D
  have hW := isFiniteLocallyFree_lmDual_of_isLMData hdim L P.t P.D P.s P.hs
  have hWc : (lmDual _ P.s).IsCoherent := Theta.isCoherent_lmDual hM P.s
  have : (lmDual _ P.s).IsCoherent := hWc
  have hT := Theta.isCoherent_thetaSheaf L L hM P.s
  have : ((Theta.thetaFunctor L L 2).obj (lmDual _ P.s)).IsFiniteType :=
    SheafOfModules.IsCoherent.isFiniteType
  refine ⟨_root_.SheafOfModules.supp ((Theta.thetaFunctor L L 2).obj (lmDual _ P.s)),
    SheafOfModules.isClosed_supp _, fun a => ?_⟩
  have := isInvertibleModule_fibreBundle L a
  have hP : (fibreBundle L a).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left _
  have hE : (lmE _ P.s).IsCoherent :=
    KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS P.t P.D P.s P.hD P.hs
  have : FiniteDimensional ℂ (fibreBundle L a ⟶ dualSheaf (lmDual _ P.s)) :=
    Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X _ _ hP hE
  have h1 := Theta.notMem_supp_thetaFunctor_iff hdim L L hWc a (IsLocalRing.closedPoint ℂ)
  have h2 := Theta.finrank_hom_dualSheaf_eq hdim (lmDual _ P.s) (fibreBundle L a) hW
  have key : (∃ u : fibreBundle L a ⟶ lmE _ P.s, u ≠ 0) ↔
      hi X (tens X.left (lmDual _ P.s) (fibreBundle L a)) 2 ≠ 0 := by
    rw [← h2, ← Nat.pos_iff_ne_zero]
    exact (Module.finrank_pos_iff_exists_ne_zero
      (M := fibreBundle L a ⟶ dualSheaf (lmDual _ P.s))).symm
  rw [key]
  exact not_not.symm.trans h1.not

/-- **The dual curve as a `Hom` locus** (`fst_image_inZ_eq`, `fst_image_inZ_eq_curve`). -/
theorem PencilAt.mem_dualCurve_iff (P : PencilAt X L n x) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    a ∈ dualCurve X L P.t P.D P.K ↔
      KL.phi X L a ≠ 0 ∧ ∃ u : fibreBundle L a ⟶ lmE _ P.s, u ≠ 0 := by
  have hcurve : {y | KL.phi X L y ≠ 0 ∧ ∃ u : fibreBundle L y ⟶ lmE _ P.s, u ≠ 0} =
      dualCurve X L P.t P.D P.K :=
    (fst_image_inZ_eq hdim hamp n hn hh0 hNS P.t P.D P.K P.s P.hD P.hs P.j P.q P.w P.hS
      P.φ).symm.trans
      (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.j P.q
        P.w P.hS P.φ)
  rw [← hcurve]
  rfl

/-- **The dual curve is stable under `a ↦ a⁻¹`** (saturation of the fibres of `Z_φ`). -/
theorem PencilAt.mem_dualCurve_of_inv (P : PencilAt X L n x)
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (h : a⁻¹ ∈ dualCurve X L P.t P.D P.K) :
    a ∈ dualCurve X L P.t P.D P.K := by
  obtain ⟨l, hl⟩ := P.exists_inZ_of_mem_dualCurve hdim hamp hn hh0 hNS h
  have hz : InZ L P.φ P.q a l := P.inZ_of_phi hdim hamp hn hh0 hNS P.φ P.q P.hφ hl
    (Or.inr (by rw [phi_inv, neg_neg]))
  exact (Set.ext_iff.1 (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD
    P.hs P.j P.q P.w P.hS P.φ) a).1 ⟨(a, l), ⟨P.phi_ne_zero hdim hamp hn hh0 hNS hz, hz⟩, rfl⟩

/-- **`x` lies in the closed `Hom` locus of every pencil over it.** On the integral (Jacobson)
`Z₀` of the datum, every closed point lies over `K(L)` or, by `fst_subset` and the symmetry of
the dual curve, in the `Hom` locus; both preimages are closed, so one of them is all of `Z₀`
(`eq_univ_or_eq_univ`). Not the first: the datum's `cover` gives a point of `Z₀` off `K(L)`. So
the generic point of `Z₀`, and its image `x`, lie in the `Hom` locus. -/
theorem PencilAt.mem_of_isClosed_hom (P : PencilAt X L n x) {S : Set X.left} (hS : IsClosed S)
    (hSiff : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
      pointOf X a ∈ S ↔ ∃ u : fibreBundle L a ⟶ lmE _ P.s, u ≠ 0) : x ∈ S := by
  obtain ⟨Z₀, hint, hdat, hgen⟩ := P.datum
  rw [← hgen]
  have : JacobsonSpace (redSub Z₀) :=
    LocallyOfFiniteType.jacobsonSpace (redι Z₀ ≫ famX X ≫ X.hom)
  have hfinK : (KL.kernelSet X L).Finite := openKLFinite X hdim L hamp n hn hh0 hNS
  let B : Set X.left := ⋃ k ∈ KL.kernelSet X L, {pointOf X k}
  have hB : IsClosed B := hfinK.isClosed_biUnion fun k _ => isClosed_pointOf (a := k)
  have hcl : closedPoints (redSub Z₀) ⊆ (toX X Z₀).base ⁻¹' S ∪ (toX X Z₀).base ⁻¹' B := by
    intro w hw
    obtain ⟨a, l, hpt, hal⟩ := exists_ptIn_of_isClosed Z₀ w (mem_closedPoints_iff.1 hw)
    have hxa := toX_eq_pointOf Z₀ w hal
    by_cases hφ : KL.phi X L a = 0
    · right
      rw [Set.mem_preimage, hxa]
      exact Set.mem_biUnion ((KL.mem_kernelSet_iff X L a).2 hφ) rfl
    · left
      rw [Set.mem_preimage, hxa, hSiff]
      rcases hdat.fst_subset a l hpt hφ with h | h
      · exact ((P.mem_dualCurve_iff hdim hamp hn hh0 hNS a).1 h).2
      · exact ((P.mem_dualCurve_iff hdim hamp hn hh0 hNS a).1
          (P.mem_dualCurve_of_inv hdim hamp hn hh0 hNS h)).2
  rcases eq_univ_or_eq_univ (hS.preimage (toX X Z₀).continuous)
    (hB.preimage (toX X Z₀).continuous) hcl with h | h
  · have hg : genericPoint (redSub Z₀) ∈ (toX X Z₀).base ⁻¹' S := h ▸ Set.mem_univ _
    exact hg
  · exfalso
    have hinf : (KL.phi X L '' dualCurve X L P.t P.D P.K).Infinite :=
      DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS P.t P.hg P.D P.K P.hKc
        P.hD P.h2 P.hdeg
    obtain ⟨_, y, hy, rfl⟩ := hinf.nonempty
    have hy0 : KL.phi X L y ≠ 0 := hy.1
    obtain ⟨a, l, hpt, hya⟩ := hdat.cover y hy
    obtain ⟨w, -, hw⟩ := exists_isClosed_of_ptIn Z₀ hpt
    have hwB : (toX X Z₀).base w ∈ B := (h ▸ Set.mem_univ w : w ∈ (toX X Z₀).base ⁻¹' B)
    rw [toX_eq_pointOf Z₀ w hw] at hwB
    obtain ⟨k, hk, hka⟩ := Set.mem_iUnion₂.1 hwB
    have hak : a = k := KL.pointOf_injective X hka
    have ha0 : KL.phi X L a = 0 := by rw [hak]; exact (KL.mem_kernelSet_iff X L k).1 hk
    rcases hya with h' | h' <;> exact hy0 (by simp [h', ha0])

/-- **B1: the dual curves of two pencils over `x` share infinitely many points.** Every `ℂ`-point
`b` of the datum curve `Z₀` of `P` specialises from `x`, which lies in the closed `Hom` locus of
`P'` (`mem_of_isClosed_hom`), so `Hom(P_b, E') ≠ 0`; off `K(L)` such `b` lie in both dual
curves (`fst_subset`, symmetry). They are infinitely many: their classes, up to sign, cover the
classes of the dual curve of `P` (`cover`), which are infinitely many
(`DualCurveInfinite.globalDualCurveInfinite`). -/
theorem infinite_dualCurve_inter (P P' : PencilAt X L n x) :
    (dualCurve X L P.t P.D P.K ∩ dualCurve X L P'.t P'.D P'.K).Infinite := by
  obtain ⟨S, hS, hSiff⟩ := P'.exists_isClosed_hom hdim hamp hn hh0 hNS
  have hx : x ∈ S := P'.mem_of_isClosed_hom hdim hamp hn hh0 hNS hS hSiff
  obtain ⟨Z₀, hint, hdat, hgen⟩ := P.datum
  have hsub : {b | KL.phi X L b ≠ 0 ∧ ∃ m, PtIn X Z₀ b m} ⊆
      dualCurve X L P.t P.D P.K ∩ dualCurve X L P'.t P'.D P'.K := by
    rintro b ⟨hφ, m, hb⟩
    refine ⟨?_, ?_⟩
    · rcases hdat.fst_subset b m hb hφ with h | h
      · exact h
      · exact P.mem_dualCurve_of_inv hdim hamp hn hh0 hNS h
    · rw [P'.mem_dualCurve_iff hdim hamp hn hh0 hNS]
      refine ⟨hφ, (hSiff b).1 ?_⟩
      obtain ⟨w, -, hw⟩ := exists_isClosed_of_ptIn Z₀ hb
      have h2 : genPt X Z₀ ⤳ (toX X Z₀).base w :=
        ((genericPoint_spec (redSub Z₀)).specializes trivial).map (toX X Z₀).continuous
      rw [hgen, toX_eq_pointOf Z₀ w hw] at h2
      exact h2.mem_closed hS hx
  refine Set.Infinite.mono hsub fun hfin => ?_
  have hinf : (KL.phi X L '' dualCurve X L P.t P.D P.K).Infinite :=
    DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS P.t P.hg P.D P.K P.hKc
      P.hD P.h2 P.hdeg
  refine hinf ((hfin.biUnion fun b _ =>
    (Set.toFinite ({KL.phi X L b, -KL.phi X L b} : Set _))).subset ?_)
  rintro _ ⟨y, hy, rfl⟩
  have hy0 : KL.phi X L y ≠ 0 := hy.1
  obtain ⟨a, l, hpt, hya⟩ := hdat.cover y hy
  have hφa : KL.phi X L a ≠ 0 := by
    intro h0
    rcases hya with h | h <;> exact hy0 (by simp [h, h0])
  refine Set.mem_biUnion (x := a) ⟨hφa, l, hpt⟩ ?_
  rcases hya with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **`NormalisationTypes` at `refZ` from input (1) alone**: B1 (`infinite_dualCurve_inter`) and
(3) are proved, so `IsPlaneClosed` of every coincidence relation is all that is left. -/
theorem normalisationTypes_of_isPlaneClosed
    (h : ∀ P P' : PencilAt X L n x, PlaneCurve.IsPlaneClosed (coincidence P.zSet P'.zSet)) :
    NormalisationTypes X L n x (refZ X L n x) :=
  normalisationTypes_of_g1Remaining hdim hamp hn hh0 hNS fun P P' =>
    ⟨h P P', infinite_dualCurve_inter hdim hamp hn hh0 hNS P P'⟩

end B1

end AbelianPetri.Spectral.Normalise
