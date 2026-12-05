/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.IncidenceAction
import AbelianPetri.IncidenceDegree
import AbelianPetri.OpenPoints

/-!
# The rationality step: a second homomorphism gives a rational quotient

**Later files.** Hypothesis (C) is removed in `HomLocus.lean` and hypothesis (G0) is proved in
`DualCurveInfinite.lean`; `PencilDegreeGMinusOne.lean` states the result with (G′) alone. As
written, (G′) also implies a small part of (G0) (a dual curve with a single class up to sign
admits a degenerate datum), so it is the count of the note together with that.

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen` (3), Lemma `lem:gonal`). This file joins `IncidenceScheme` (the curve `Z₀`),
`IncidenceDegree` (the degree of `ℂ(Z₀)` over `ℂ(l)` is at most the number of points of a general
fibre), `IncidenceAction` (the group `K(L) ⋊ {±1}` on `Z₀`, the orbit bound) and `IncidenceCurve`
(Artin, Lüroth) and so completes the step

> a second homomorphism `φ : E → Q`, `φ ∉ ℂ q`, makes the dual curve, modulo `K(L) ⋊ {±1}`,
> carry a function field with rational invariants.

## Proved here

* `exists_ptIn_of_isDominant`: a closed `Z₀ ⊂ X × 𝔸¹` dominating `𝔸¹` has a `ℂ`-point over
  every `l` (`X` proper, so `Z₀ → 𝔸¹` is closed).
* `IsRationalQuotient g H`: for `g : W ⟶ 𝔸¹` and `H ≤ Aut W`, the group `H` acts over `𝔸¹`,
  faithfully on `ℂ(W)`, the coordinate `l` is transcendental, `ℂ(W)^H = ℂ(l)`, `ℂ(W)^H ≅ ℂ(t)`
  and every `ℂ ⊊ E' ⊆ ℂ(W)^H` is `≅ ℂ(t)`.
* `EigenCorrespondence.exists_rational_quotient`: for an `EigenCorrespondence` `Z` and `K(L)`
  finite, `Z ∪ ι Z` has an irreducible component `Z₀`, integral, dominating `𝔸¹`, with finite
  fibres, a point over every `l`, such that the image `H` of the stabiliser of `Z₀` in
  `K(L) ⋊ {±1}` (`actGroup`) is finite and `IsRationalQuotient (redA Z₀) H`. The orbit bound
  `|Z₀ ∩ {l}| ≤ |H|` for general `l` (`exists_finite_ncard_le_actGroup`) is turned into
  `[ℂ(Z₀) : ℂ(l)] ≤ |H|` by `IncidenceDegree.finrank_adjoin_coordOf_le`.
* `RationalQuotientDatum X L t D K Z₀`: the conclusion, with the link to the dual curve that the
  `EigenCorrespondence` gives: the points of `Z₀` off `φ_L = 0` project into
  `dualCurve ∪ dualCurve⁻¹` (`fst_subset`), every point of the dual curve has, up to sign, the
  class `φ_L` of a point of `Z₀` (`cover`), and a fibre of `Z₀` lies over one pair `±c` of
  classes (`fibre_pm`). `rationalQuotientDatum_of_eigenCorrespondence`.
* `exists_rationalQuotientDatum_of_not_mem_span`: a second homomorphism `φ ∉ ℂ q` on a
  base-point-free pencil with infinite dual curve gives a `RationalQuotientDatum`
  (`eigenCorrespondence_of_not_mem_span`, `openKLFinite`).
* `NoRationalQuotientAt`, `GlobalNoRationalQuotient` **(G')**, and
  `petri_pencils_degree_gMinusOne_of_noRationalQuotient`: (G0), (G'), (C) give the Petri property
  for pencils in every degree on the generic curve
  (`globalNoEigenCorrespondence_of_noRationalQuotient`, then
  `DegreeGMinusOne.petri_pencils_degree_gMinusOne_of`).

## What the datum does not say

* There is no dual abelian surface in it: the dual curve `D_B ⊂ X̂` appears only through
  `dualCurve ⊂ X(ℂ)` and the classes `φ_L(x)`, and "modulo `K(L) ⋊ {±1}`" is "up to
  `φ_L(x) = ± φ_L(a)`". That `ℂ(Z₀)^H` is the function field of (a component of) `D_B / ±1` is
  not stated.
* `Z₀` is a component of `Z ∪ ι Z`, not of `Z`, and a curve in `X × 𝔸¹`, not in `X`: its
  projection to `X` is not shown to be birational onto its image. The field with rational
  invariants is `ℂ(Z₀)`.
* `H` is the image in `Aut Z₀` of the stabiliser of `Z₀` in `K(L) ⋊ {±1}`, not the stabiliser:
  a reflection `x ↦ x⁻¹ k` may fix `Z₀` pointwise.
* `cover` gives classes, not points, and does not say that `Z₀` is the only component.

## What remains

With this file the step (G1) of `DegreeGMinusOne` is proved, and the hypothesis (G') that
replaces (G) is exactly the count: outside countably many hypersurfaces of `|L|`, no
base-point-free pencil of degree `n` on `C_t` has a `RationalQuotientDatum` (paper, Theorem
`thm:T2` / Theorem `thm:hrk`: KLM Thm 5.3 or the countability of rational curves on the Kummer
surface, the Fourier–Mukai dictionary of Prop. `prop:fm`, compactified Jacobians). (G0) and (C)
are unchanged.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.IncidenceRational

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceAction
open IntermediateField PencilIncidenceFibres
open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish PencilChiZero

attribute [local instance] AlgebraicGeometry.modulesLinear

section Surjective

variable {X : Over (Spec (.of ℂ))} [IsProper X.hom]

/-- **A closed set dominating `𝔸¹` has a point over every `l`.** `X` is proper, so
`Z₀ → 𝔸¹` is a closed map; its image is closed and dense. A closed point of the fibre over `l`
is a `ℂ`-point `(a, l)`. -/
theorem exists_ptIn_of_isDominant (Z₀ : Closeds (fam X)) [IsDominant (redA Z₀)] (l : ℂ) :
    ∃ a, PtIn X Z₀ a l := by
  have hcl : IsClosed (Set.range (redA Z₀).base) := (redA Z₀).isClosedMap.isClosed_range
  have hsurj : Set.range (redA Z₀).base = Set.univ := by
    rw [← hcl.closure_eq]
    exact (redA Z₀).denseRange.closure_eq
  have : JacobsonSpace (redSub Z₀) :=
    LocallyOfFiniteType.jacobsonSpace (redι Z₀ ≫ famX X ≫ X.hom)
  obtain ⟨w₀, hw₀⟩ : (aff1Pt l).base (IsLocalRing.closedPoint ℂ) ∈ Set.range (redA Z₀).base :=
    hsurj ▸ Set.mem_univ _
  obtain ⟨y, hy, hycl⟩ := nonempty_inter_closedPoints
    (Z := (redA Z₀).base ⁻¹' {(aff1Pt l).base (IsLocalRing.closedPoint ℂ)}) ⟨w₀, hw₀⟩
    ((isClosed_aff1Pt l).preimage (redA Z₀).continuous).isLocallyClosed
  obtain ⟨a, l', h1, h2⟩ := exists_ptIn_of_isClosed Z₀ y (mem_closedPoints_iff.1 hycl)
  have hy' : (redA Z₀).base y = (aff1Pt l).base (IsLocalRing.closedPoint ℂ) := hy
  have hl : l' = l := by
    refine aff1Pt_apply_injective ?_
    rw [← hy', ← famA_incPt_apply a l', ← h2]
    rfl
  exact ⟨a, hl ▸ h1⟩

end Surjective

section Quotient

variable {W : Scheme.{0}} [IsIntegral W]

/-- **The quotient of `W` by `H` is rational, with coordinate `l`.** For `g : W ⟶ 𝔸¹` and a
subgroup `H` of `Aut W`: `H` acts over `𝔸¹`, faithfully on `ℂ(W)`; the coordinate `l` of `𝔸¹` is
transcendental over `ℂ` in `ℂ(W)`; the fixed field `ℂ(W)^H` is `ℂ(l)`, it is `ℂ`-isomorphic to
`ℂ(t)`, and so is every intermediate field `ℂ ⊊ E' ⊆ ℂ(W)^H`. -/
def IsRationalQuotient (g : W ⟶ aff1) (H : Subgroup (Aut W)) : Prop :=
  ∃ hH : ∀ σ : H, (H.subtype σ).asIso.hom ≫ g = g,
    letI := ffAlgebra g
    letI := ffAction H.subtype
    haveI := smulCommClass_ffAction g H.subtype hH
    FaithfulSMul H W.functionField ∧ Transcendental ℂ (coordOf g) ∧
    (FixedPoints.intermediateField H : IntermediateField ℂ W.functionField) = ℂ⟮coordOf g⟯ ∧
    Nonempty ((FixedPoints.intermediateField H : IntermediateField ℂ W.functionField) ≃ₐ[ℂ]
      RatFunc ℂ) ∧
    ∀ E' : IntermediateField ℂ W.functionField,
      E' ≤ FixedPoints.intermediateField H → E' ≠ ⊥ → Nonempty (E' ≃ₐ[ℂ] RatFunc ℂ)

/-- **`IsRationalQuotient` from the degree bound** `[ℂ(W) : ℂ(l)] ≤ |H|` (Artin:
`IncidenceCurve.fixedPoints_eq_adjoin`; Lüroth:
`IncidenceCurve.nonempty_algEquiv_of_le_fixedPoints`). -/
theorem isRationalQuotient_of_finrank_le (g : W ⟶ aff1) (H : Subgroup (Aut W)) [IsDominant g]
    [IsSeparated g] [Finite H] (hH : ∀ σ : H, (H.subtype σ).asIso.hom ≫ g = g)
    (hfd : letI := ffAlgebra g; FiniteDimensional ℂ⟮coordOf g⟯ W.functionField)
    (hdeg : letI := ffAlgebra g;
      Module.finrank ℂ⟮coordOf g⟯ W.functionField ≤ Nat.card H) :
    IsRationalQuotient g H := by
  refine ⟨hH, ?_⟩
  let := ffAlgebra g
  let := ffAction H.subtype
  have := smulCommClass_ffAction g H.subtype hH
  have hfaith := faithfulSMul_subgroup g H hH
  let := Fintype.ofFinite H
  have hdeg' : Module.finrank ℂ⟮coordOf g⟯ W.functionField ≤ Fintype.card H := by
    rwa [← Nat.card_eq_fintype_card]
  have hf := smul_coordOf g H.subtype hH
  have htr := transcendental_coordOf g
  exact ⟨hfaith, htr, IncidenceCurve.fixedPoints_eq_adjoin H (coordOf g) hf hdeg',
    IncidenceCurve.nonempty_algEquiv_fixedPoints H (coordOf g) hf htr hdeg',
    fun E' hE' hne => IncidenceCurve.nonempty_algEquiv_of_le_fixedPoints H (coordOf g) hf htr
      hdeg' hE' hne⟩

end Quotient

section Eigen

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]
variable {t : Γ(L, ⊤)} [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
  {Z : Set (fam X)}

/-- The fibres of `Z ∪ ι Z` are finite. -/
theorem EigenCorrespondence.finite_symmClosed (h : EigenCorrespondence X L t D K Z) (l : ℂ) :
    {a | PtIn X (symmClosed X ⟨Z, h.isClosed⟩) a l}.Finite :=
  ((h.fibre_finite l).union ((h.fibre_finite l).preimage inv_injective.injOn)).subset
    fun a ha => (ptIn_symmClosed X _ a l).1 ha

/-- A fibre of `Z ∪ ι Z` lies over one pair `±c` of classes. -/
theorem EigenCorrespondence.symmClosed_pm (h : EigenCorrespondence X L t D K Z) (l : ℂ) :
    ∃ c, ∀ a, PtIn X (symmClosed X ⟨Z, h.isClosed⟩) a l →
      KL.phi X L a = c ∨ KL.phi X L a = -c := by
  obtain ⟨c, hc⟩ := h.fibre_pm l
  refine ⟨c, fun b hb => ?_⟩
  rcases (ptIn_symmClosed X _ b l).1 hb with hb | hb
  · exact hc b hb
  · rcases hc b⁻¹ hb with h1 | h1
    · exact Or.inr (by rw [← h1, phi_inv, neg_neg])
    · exact Or.inl (by rw [phi_inv] at h1; exact neg_injective h1)

/-- **The rational quotient of an eigenvalue correspondence.** For an `EigenCorrespondence` `Z`
(and `K(L)` finite), `Z ∪ ι Z` has an irreducible component `Z₀`, an integral curve dominating
`𝔸¹` with finite fibres and a point over every `l`, such that the image `H` in `Aut Z₀` of the
stabiliser of `Z₀` in `K(L) ⋊ {±1}` is finite, acts faithfully on `F = ℂ(Z₀)` over `𝔸¹`, has
fixed field `F^H = ℂ(l) ≅ ℂ(t)`, and every `ℂ ⊊ E' ⊆ F^H` is `≅ ℂ(t)`. -/
theorem EigenCorrespondence.exists_rational_quotient (h : EigenCorrespondence X L t D K Z)
    (hK : (KL.kernelSet X L).Finite) :
    ∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)) (_ : IsDominant (redA Z₀)),
      Z₀ ≤ symmClosed X ⟨Z, h.isClosed⟩ ∧ IsIrreducible (Z₀ : Set (fam X)) ∧
      (∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite) ∧ (∀ l : ℂ, ∃ a, PtIn X Z₀ a l) ∧
      Finite (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀) ∧
      IsRationalQuotient (redA Z₀) (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀) := by
  have : Finite (klSubgroup X L) := hK.to_subtype
  have hinf' : {l : ℂ | ∃ a, PtIn X (symmClosed X ⟨Z, h.isClosed⟩) a l}.Infinite :=
    h.snd_image_infinite.mono (by
      rintro l ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨p.1, (ptIn_symmClosed X _ _ _).2 (Or.inl hp)⟩)
  obtain ⟨Z₀, hint, hdom, hle, hirr, hmax, -, -, -, -, hfd⟩ :=
    IncidenceScheme.exists_curve_component _ (EigenCorrespondence.finite_symmClosed h) hinf'
  have hA := actGroup_redA (pmGroup X (klSubgroup X L)).subtype Z₀ (pmGroup_famA X _)
  have hfin₀ : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite := fun l =>
    (EigenCorrespondence.finite_symmClosed h l).subset fun a ha => hle ha
  obtain ⟨B, hB, hcard⟩ := exists_finite_ncard_le_actGroup _ Z₀ hfin₀ hle hirr hmax
    (EigenCorrespondence.stab_pmGroup_eq_top h) Set.finite_empty fun l a a' _ ha ha' =>
      EigenCorrespondence.exists_pmGroup_apply h l a a' ha ha'
  refine ⟨Z₀, hint, hdom, hle, hirr, hfin₀, exists_ptIn_of_isDominant Z₀, inferInstance,
    isRationalQuotient_of_finrank_le (redA Z₀) _ hA hfd ?_⟩
  refine IncidenceDegree.finrank_adjoin_coordOf_le Z₀ _ Bᶜ hB.infinite_compl fun l hl => ?_
  rw [← (hfin₀ l).cast_ncard_eq]
  exact_mod_cast hcard l hl

end Eigen

section Datum

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ)

/-- **A rational quotient for `(C_t, D)`**: a closed `Z₀ ⊂ X × 𝔸¹`, irreducible, with finite
nonempty fibres over the `ℂ`-points of `𝔸¹`, each over one pair `±c` of classes; its `ℂ`-points
off `φ_L = 0` project into `dualCurve ∪ dualCurve⁻¹`, every point of the dual curve has, up to
sign, the class of a point of `Z₀`; and the image `H` in `Aut Z₀` of the stabiliser of `Z₀` in
`K(L) ⋊ {±1}` is finite with `ℂ(Z₀)^H = ℂ(l)` rational (`IsRationalQuotient`). On paper: the
dual curve modulo `K(L) ⋊ {±1}`, that is `D_B / ±1`, is a rational curve (Remark `rem:eigen` (3),
Lemma `lem:gonal`). The definition mentions neither `E_{C,A}`, nor `Q`, nor a homomorphism. -/
structure RationalQuotientDatum (t : Γ(L, ⊤)) [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (Z₀ : Closeds (fam X)) : Prop where
  isIrreducible : IsIrreducible (Z₀ : Set (fam X))
  fibre_finite : ∀ l : ℂ, {a | PtIn X Z₀ a l}.Finite
  fibre_nonempty : ∀ l : ℂ, ∃ a, PtIn X Z₀ a l
  fibre_pm : ∀ l : ℂ, ∃ c, ∀ a, PtIn X Z₀ a l → KL.phi X L a = c ∨ KL.phi X L a = -c
  fst_subset : ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), PtIn X Z₀ a l →
    KL.phi X L a ≠ 0 → a ∈ dualCurve X L t D K ∨ a⁻¹ ∈ dualCurve X L t D K
  cover : ∀ x ∈ dualCurve X L t D K, ∃ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ),
    PtIn X Z₀ a l ∧ (KL.phi X L x = KL.phi X L a ∨ KL.phi X L x = -KL.phi X L a)
  rational : ∃ (_ : IsIntegral (redSub Z₀)) (_ : IsDominant (redA Z₀)),
    Finite (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀) ∧
    IsRationalQuotient (redA Z₀) (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀)

/-- **(G') at `t`**: no base-point-free pencil `D` of degree `n` on `C_t` has a rational
quotient datum. -/
def NoRationalQuotientAt (t : Γ(L, ⊤)) : Prop :=
  ∀ [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    h0 (curveOf X L t) D = 2 → divDeg D = n →
    ∀ Z₀ : Closeds (fam X), ¬ RationalQuotientDatum X L t D K Z₀

/-- **(G') No rational quotient, very generically** (paper, Theorem `thm:T2`, or Theorem
`thm:hrk` for `r = 1`): outside countably many hypersurfaces of `|L|`, no base-point-free pencil
of degree `n` on a smooth `C_t` has a rational quotient datum. This is the count alone: the
rationality step (Remark `rem:eigen` (3), Lemma `lem:gonal`) is
`rationalQuotientDatum_of_eigenCorrespondence`. -/
def GlobalNoRationalQuotient : Prop :=
  VeryGenerically X L n (fun t => IsSmoothCurveOfGenus X L t (n + 1) →
    NoRationalQuotientAt X L n t)

end Datum

section Proofs

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **An eigenvalue correspondence gives a rational quotient datum** (`K(L)` finite): the
component `Z₀` of `Z ∪ ι Z` of `EigenCorrespondence.exists_rational_quotient`, with the link to
the dual curve from `fst_image` and `fibre_pm`. -/
theorem rationalQuotientDatum_of_eigenCorrespondence {t : Γ(L, ⊤)} [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {Z : Set (fam X)} (h : EigenCorrespondence X L t D K Z) (hK : (KL.kernelSet X L).Finite) :
    ∃ Z₀ : Closeds (fam X), RationalQuotientDatum X L t D K Z₀ := by
  obtain ⟨Z₀, hint, hdom, hle, hirr, hfin, hne, hH, hrat⟩ :=
    EigenCorrespondence.exists_rational_quotient h hK
  have hsym : ∀ a l, PtIn X Z₀ a l → PtIn X Z a l ∨ PtIn X Z a⁻¹ l := fun a l ha =>
    (ptIn_symmClosed X ⟨Z, h.isClosed⟩ a l).1 (hle ha)
  have hmem : ∀ a l, PtIn X Z a l → KL.phi X L a ≠ 0 → a ∈ dualCurve X L t D K :=
    fun a l ha hφ => h.fst_image ▸ ⟨(a, l), ⟨hφ, ha⟩, rfl⟩
  refine ⟨Z₀, hirr, hfin, hne, fun l => ?_, fun a l ha hφ => ?_, fun x hx => ?_,
    hint, hdom, hH, hrat⟩
  · obtain ⟨c, hc⟩ := EigenCorrespondence.symmClosed_pm h l
    exact ⟨c, fun a ha => hc a (hle ha)⟩
  · rcases hsym a l ha with ha | ha
    · exact Or.inl (hmem a l ha hφ)
    · refine Or.inr (hmem a⁻¹ l ha ?_)
      rw [phi_inv]
      exact neg_ne_zero.2 hφ
  · rw [← h.fst_image] at hx
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    obtain ⟨a, ha⟩ := hne p.2
    obtain ⟨c, hc⟩ := EigenCorrespondence.symmClosed_pm h p.2
    refine ⟨a, p.2, ha, ?_⟩
    rcases hc p.1 ((ptIn_symmClosed X _ _ _).2 (Or.inl hp)) with h1 | h1 <;>
      rcases hc a (hle ha) with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (by rw [h1, h2, neg_neg])
    · exact Or.inr (by rw [h1, h2])
    · exact Or.inl (h1.trans h2.symm)

/-- **A second homomorphism gives a rational quotient datum.** For a base-point-free pencil `D`
on `C_t` with infinite dual curve, the canonical sequence `0 → 𝒪_X^m → E → Q → 0` and
`φ : E → Q` not a multiple of `q`: `eigenCorrespondence_of_not_mem_span`, `openKLFinite` and
`rationalQuotientDatum_of_eigenCorrespondence`. -/
theorem exists_rationalQuotientDatum_of_not_mem_span (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2) (hinf : (KL.phi X L '' dualCurve X L t D K).Infinite)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ Z₀ : Closeds (fam X), RationalQuotientDatum X L t D K Z₀ := by
  obtain ⟨Z, hZ⟩ := eigenCorrespondence_of_not_mem_span hdim hamp n hn hh0 hNS t D K hKc s hD
    hs h2 hinf j q w hS hq φ hφ
  exact rationalQuotientDatum_of_eigenCorrespondence hZ (openKLFinite X hdim L hamp n hn hh0 hNS)

/-- **(G') at `t` gives (G) at `t`** (`K(L)` finite). -/
theorem noEigenCorrespondenceAt_of_noRationalQuotientAt (hK : (KL.kernelSet X L).Finite)
    (n : ℕ) (t : Γ(L, ⊤)) (h : NoRationalQuotientAt X L n t) :
    NoEigenCorrespondenceAt X L n t := by
  intro _ _ _ _ D K hKc hD h2 hdeg Z hZ
  obtain ⟨Z₀, hZ₀⟩ := rationalQuotientDatum_of_eigenCorrespondence hZ hK
  exact h D K hKc hD h2 hdeg Z₀ hZ₀

/-- **(G') gives (G)** (`K(L)` finite): the rationality step. -/
theorem globalNoEigenCorrespondence_of_noRationalQuotient (hK : (KL.kernelSet X L).Finite)
    (n : ℕ) (h : GlobalNoRationalQuotient X L n) : GlobalNoEigenCorrespondence X L n := by
  obtain ⟨b, Q, hb, hQ, hbad⟩ := h
  exact ⟨b, Q, hb, hQ, fun c hc hsm =>
    noEigenCorrespondenceAt_of_noRationalQuotientAt hK n _ (hbad c hc hsm)⟩

/-- **The Petri property for pencils in every degree on the generic curve, from (G0), (G') and
(C)**: `DegreeGMinusOne.petri_pencils_degree_gMinusOne_of`, with the hypothesis (G) replaced by
the count (G') through the rationality step. -/
theorem petri_pencils_degree_gMinusOne_of_noRationalQuotient
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (hG0 : GlobalDualCurveInfinite X L n) (hG' : GlobalNoRationalQuotient X L n)
    (hC : HomLocusConstructible X L n) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_pencils_degree_gMinusOne_of hdim hamp n hn hh0 hNS hG0
    (globalNoEigenCorrespondence_of_noRationalQuotient
      (openKLFinite X hdim L hamp n hn hh0 hNS) n hG') hC

end Proofs

end AbelianPetri.IncidenceRational
