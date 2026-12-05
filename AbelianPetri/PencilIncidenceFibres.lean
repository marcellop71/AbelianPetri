/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilIncidence
import AbelianPetri.KernelsHigherRank
import AbelianPetri.OpenPoints

/-!
# The `ℂ`-points of the incidence `Z ⊂ X × 𝔸¹`: fibres, projection, symmetry

Part of the second proof for pencils in degree `g - 1` and of its higher-rank version
(`paper/degree-g-1.pdf`, Remark `rem:eigen`, Lemma `lem:gonal`), after `PencilIncidence.lean`,
where the incidence `Z = {(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}` is shown closed in `X × 𝔸¹`
(`PencilIncidence.isClosed_incidence_lmE`). Here its `ℂ`-points are described by combining the
pointwise statements of `KernelsEigen`, `KernelsPicZero`, `KernelsSymmetry` and
`KernelsHigherRank`: the fibres of `Z` over `𝔸¹` are finite unions of `K(L)`-orbits of
`±`-pairs, and its image in `X` is the preimage under `φ_L` of the dual curve.

Notation: `x` ranges over the `ℂ`-points `𝟙_ _ ⟶ X`, `P_x = t_x^* L ⊗ L⁻¹`
(`KLVanish.fibreBundle`, of class `φ_L(x)`, `KLVanish.cls_fibreBundle`), `E = E_{C,A}`,
`Q = i_*(A^∨ ⊗ K_C)`, `q : E → Q` the canonical map (kernel `𝒪_X^m`) and `φ : E → Q` with
`φ ∉ ℂ q`. `InZ L φ q x l` is the predicate whose `ℂ`-points `PencilIncidence` shows closed.

## Proved here

* `isClosed_inZ`: `PencilIncidence.isClosed_incidence_lmE` restated with `InZ`.
* `inZ_of_phi_eq`, `inZ_mul_of_mem_kernelSet`: membership of `(x, l)` depends on `φ_L(x)` alone,
  so each fibre `Z_l` is a union of `K(L)`-cosets; in particular `(x, l) ∈ Z`, `k ∈ K(L)` give
  `(x k, l) ∈ Z`.
* (F1) `phi_eq_or_eq_neg_of_inZ`, `exists_inZ_fibre_subset`: for `h⁰(A) = 2`, two points of
  `Z_l` have `φ_L(y) = ±φ_L(x)`, so `Z_l ⊂ φ_L⁻¹{c, -c}` for some `c`;
  `finite_inZ_fibre`: `Z_l` is finite with at most `2 |K(L)|` points (`K(L)` finite:
  `openKLFinite`).
* (F2) `fst_image_inZ_eq`, `fst_image_inZ_eq_curve`: the projection to `X` of
  `Z ∩ {φ_L(x) ≠ 0}` is `{x : φ_L(x) ≠ 0, Hom(P_x, E) ≠ 0}`, that is
  `{x : φ_L(x) ≠ 0, h⁰(C, B ⊗ (P_x|_C)^∨) ≠ 0}`, `B = A^∨ ⊗ K_C` (any `φ`, any `h⁰(A)`).
* (F3) `inZ_inv`: for `h⁰(A) = 2`, `(x, l) ∈ Z` and `2 φ_L(x) ≠ 0` give `(-x, l) ∈ Z`.
* (F4) `inZ_iff_of_phi_eq_zero`: over `φ_L(x) = 0`, `(x, l) ∈ Z` iff `ker(φ - l q)` has a nonzero
  section.
* Higher rank (`h⁰(A)` arbitrary): `classes_inZ_fibre` (the classes `φ_L(y)`, `y ∈ Z_l`, are at
  most `h⁰(A)`), `finite_inZ_fibre_higherRank` (`Z_l` finite).
* (F5) `infinite_snd_image_inZ`: if the classes `φ_L(x) ≠ 0` with `Hom(P_x, E) ≠ 0` are
  infinitely many (the dual curve is infinite), the projection of `Z ∩ {φ_L ≠ 0}` to `𝔸¹` takes
  infinitely many values (any `h⁰(A)`; each `l` carries at most `h⁰(A)` classes).

## Not proved here

* What remains of Lemma `lem:gonal`: the algebraic-geometric passage to a `g¹_k` (the dimension
  of `Z`, its projections as morphisms, Lüroth), not attempted. Everything here is about
  `ℂ`-points, and (F5) takes the infinitude of the dual curve as a hypothesis.
* (F1) with `ncard ≤ h⁰(A) |K(L)|` in higher rank: only finiteness is stated.
* Anything over `l = ∞`: the affine model `X × 𝔸¹` does not see it.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.PencilIncidenceFibres

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- A nonzero map out of `P` gives one out of any `P' ≅ P`. -/
theorem exists_ne_zero_of_iso {C : Type*} [Category C] [Preadditive C] {P P' F : C}
    (e : P ≅ P') (h : ∃ u : P ⟶ F, u ≠ 0) : ∃ u : P' ⟶ F, u ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  refine ⟨e.inv ≫ u, fun h0 => hu ?_⟩
  rw [← Category.id_comp u, ← e.hom_inv_id, Category.assoc, h0, comp_zero]

/-- A set all of whose finite subsets have at most `N` elements is finite with at most `N`
elements. -/
theorem finite_ncard_le_of_finset {α : Type*} (S : Set α) (N : ℕ)
    (h : ∀ T : Finset α, ↑T ⊆ S → T.card ≤ N) : S.Finite ∧ S.ncard ≤ N := by
  have hf : S.Finite := by
    by_contra hS
    obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hS (N + 1)
    have := h T hT
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hf]
  exact h _ (by simp)

section Points

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- `φ_L(0) = 0`. -/
theorem phi_one : KL.phi X L 1 = 0 := by
  have h := KL.phi_mul X L 1 1
  rw [_root_.mul_one] at h
  simpa using h

/-- `φ_L(-x) = -φ_L(x)`. -/
theorem phi_inv (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : KL.phi X L x⁻¹ = -KL.phi X L x := by
  have h := KL.phi_mul X L x x⁻¹
  rw [mul_inv_cancel, phi_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- A fibre of `φ_L` is a coset of `K(L)`. -/
theorem phi_fibre_subset (y₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    {y | KL.phi X L y = KL.phi X L y₀} ⊆ (fun k => y₀ * k) '' KL.kernelSet X L := by
  intro y hy
  refine ⟨y₀⁻¹ * y, ?_, by simp⟩
  rw [KL.mem_kernelSet_iff, KL.phi_mul, phi_inv, show KL.phi X L y = KL.phi X L y₀ from hy,
    neg_add_cancel]

/-- With `K(L)` finite, a fibre of `φ_L` is finite with at most `|K(L)|` points. -/
theorem finite_phi_fibre (hfin : (KL.kernelSet X L).Finite) (c) :
    {y | KL.phi X L y = c}.Finite ∧ {y | KL.phi X L y = c}.ncard ≤ (KL.kernelSet X L).ncard := by
  by_cases h : ∃ y₀, KL.phi X L y₀ = c
  · obtain ⟨y₀, rfl⟩ := h
    have hs := phi_fibre_subset L y₀
    have hf := hfin.image (fun k => y₀ * k)
    exact ⟨hf.subset hs, (Set.ncard_le_ncard hs hf).trans (Set.ncard_image_le hfin)⟩
  · have he : {y | KL.phi X L y = c} = ∅ := by
      ext y
      simpa using fun hy => h ⟨y, hy⟩
    rw [he]
    simp

variable {E Q : X.left.Modules}

/-- **The incidence, on `ℂ`-points**: `(x, l) ∈ Z` iff there is a nonzero map
`P_x → ker(φ - l q)` (the predicate of `PencilIncidence.isClosed_incidence`). -/
def InZ (φ q : E ⟶ Q) (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) : Prop :=
  ∃ u : fibreBundle L x ⟶ kernel (φ - l • q), u ≠ 0

omit [IsAbelianVariety ℂ X] in
/-- **Membership in `Z` depends on `φ_L(x)` alone.** -/
theorem inZ_of_phi_eq (φ q : E ⟶ Q) {x y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l : ℂ}
    (h : KL.phi X L y = KL.phi X L x) (hx : InZ L φ q x l) : InZ L φ q y l := by
  have := isInvertibleModule_fibreBundle L x
  have := isInvertibleModule_fibreBundle L y
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq (A := fibreBundle L x) (B := fibreBundle L y)
    (by rw [cls_fibreBundle, cls_fibreBundle, h])
  exact exists_ne_zero_of_iso e hx

/-- **(F3) `Z` is invariant under translation by `K(L)`.** -/
theorem inZ_mul_of_mem_kernelSet (φ q : E ⟶ Q) {x k : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l : ℂ}
    (hk : k ∈ KL.kernelSet X L) (hx : InZ L φ q x l) : InZ L φ q (x * k) l :=
  inZ_of_phi_eq L φ q (by rw [KL.phi_mul, (KL.mem_kernelSet_iff X L k).1 hk, add_zero]) hx

omit [IsAbelianVariety ℂ X] in
/-- **(F4) Over `φ_L(x) = 0`**: `(x, l) ∈ Z` iff `ker(φ - l q)` has a nonzero section. -/
theorem inZ_iff_of_phi_eq_zero (φ q : E ⟶ Q) {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (l : ℂ)
    (hx : KL.phi X L x = 0) :
    InZ L φ q x l ↔ ∃ u : SheafOfModules.unit X.left.ringCatSheaf ⟶ kernel (φ - l • q), u ≠ 0 := by
  have := isInvertibleModule_fibreBundle L x
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq (A := fibreBundle L x)
    (B := SheafOfModules.unit X.left.ringCatSheaf)
    (by rw [cls_fibreBundle, hx, KernelsDet.cls_unit])
  exact ⟨exists_ne_zero_of_iso e, exists_ne_zero_of_iso e.symm⟩

end Points

section LM

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **`Z` is closed**, in the notation `InZ` (`PencilIncidence.isClosed_incidence_lmE`). -/
theorem isClosed_inZ (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0)
    (hφ : ∀ c : ℂ, φ ≠ c • q) :
    ∃ Z : Set (PencilFamily.fam X), IsClosed Z ∧
      ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ),
        (PencilIncidence.incPt a l).base (IsLocalRing.closedPoint ℂ) ∈ Z ↔ InZ L φ q a l :=
  PencilIncidence.isClosed_incidence_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ

/-- **(F1) The fibre `Z_l` carries at most the two classes `±c`.** For `h⁰(A) = 2` and
`φ ∉ ℂ q`, two points `x, y` of `Z_l` have `φ_L(y) = φ_L(x)` or `φ_L(y) = -φ_L(x)`
(`KernelsSymmetry.eq_or_eq_neg_of_eigen_eq`). -/
theorem phi_eq_or_eq_neg_of_inZ (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    {x y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hx : InZ L φ q x l) (hy : InZ L φ q y l) :
    KL.phi X L y = KL.phi X L x ∨ KL.phi X L y = -KL.phi X L x := by
  have := isInvertibleModule_fibreBundle L x
  have := isInvertibleModule_fibreBundle L y
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  have h := KernelsSymmetry.eq_or_eq_neg_of_eigen_eq hdim hamp n hn hh0 hNS t D K hKc s hD hs h2
    q φ hφ l (fibreBundle L x) (fibreBundle L y)
    (by rw [cls_fibreBundle]; exact phi_mem_picZero L x)
    (by rw [cls_fibreBundle]; exact phi_mem_picZero L y) u v hu hv
  rwa [cls_fibreBundle, cls_fibreBundle] at h

/-- **(F1) `Z_l ⊂ φ_L⁻¹{c, -c}`** for some class `c`. -/
theorem exists_inZ_fibre_subset (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ) :
    ∃ c, {y | InZ L φ q y l} ⊆ {y | KL.phi X L y = c ∨ KL.phi X L y = -c} := by
  by_cases h : ∃ x, InZ L φ q x l
  · obtain ⟨x, hx⟩ := h
    exact ⟨KL.phi X L x, fun y hy =>
      phi_eq_or_eq_neg_of_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l hx hy⟩
  · exact ⟨0, fun y hy => (h ⟨y, hy⟩).elim⟩

/-- **(F1) `Z_l` is finite, with at most `2 |K(L)|` points**, given `K(L)` finite. -/
theorem finite_inZ_fibre_of (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (hfin : (KL.kernelSet X L).Finite) :
    {y | InZ L φ q y l}.Finite ∧
      {y | InZ L φ q y l}.ncard ≤ 2 * (KL.kernelSet X L).ncard := by
  obtain ⟨c, hc⟩ := exists_inZ_fibre_subset hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l
  have hs' : {y | InZ L φ q y l} ⊆ {y | KL.phi X L y = c} ∪ {y | KL.phi X L y = -c} :=
    fun y hy => hc hy
  obtain ⟨f1, n1⟩ := finite_phi_fibre L hfin c
  obtain ⟨f2, n2⟩ := finite_phi_fibre L hfin (-c)
  refine ⟨(f1.union f2).subset hs', ?_⟩
  calc _ ≤ _ := Set.ncard_le_ncard hs' (f1.union f2)
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ _ := by omega

/-- **(F1) `Z_l` is finite, with at most `2 |K(L)|` points** (`K(L)` finite: `openKLFinite`). -/
theorem finite_inZ_fibre (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ) :
    {y | InZ L φ q y l}.Finite ∧
      {y | InZ L φ q y l}.ncard ≤ 2 * (KL.kernelSet X L).ncard :=
  finite_inZ_fibre_of hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l
    (openKLFinite X hdim L hamp n hn hh0 hNS)

/-- **(F2), pointwise.** For the canonical sequence `0 → 𝒪_X^m → E → Q → 0`, any `φ` and `x`
with `φ_L(x) ≠ 0`: `(x, l) ∈ Z` for some `l` iff `Hom(P_x, E) ≠ 0` (`⊆` through `ker ↪ E`,
`⊇` by `KernelsEigen.exists_eigen_of_shortExact`). -/
theorem exists_inZ_iff (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hx : KL.phi X L x ≠ 0) :
    (∃ l, InZ L φ q x l) ↔ ∃ u : fibreBundle L x ⟶ lmE _ s, u ≠ 0 := by
  constructor
  · rintro ⟨l, u, hu⟩
    refine ⟨u ≫ kernel.ι _, fun h => hu ?_⟩
    rw [← cancel_mono (kernel.ι (φ - l • q)), h, zero_comp]
  · rintro ⟨u₀, hu₀⟩
    have := isInvertibleModule_fibreBundle L x
    have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
    obtain ⟨l, u, hu, hl⟩ := KernelsEigen.exists_eigen_of_shortExact hdim hamp hNS
      (fibreBundle L x) (by rw [cls_fibreBundle]; exact phi_mem_picZero L x)
      (by rw [cls_fibreBundle]; exact hx) j q w hS hE φ u₀ hu₀
    obtain ⟨k, hk, -⟩ := KernelsEigen.exists_kernel_hom_ne_zero _ u hu hl
    exact ⟨l, k, hk⟩

/-- **(F2) The projection of `Z ∩ {φ_L ≠ 0}` to `X`** is `{x : φ_L(x) ≠ 0, Hom(P_x, E) ≠ 0}`. -/
theorem fst_image_inZ_eq (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) :
    Prod.fst '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ | KL.phi X L p.1 ≠ 0 ∧ InZ L φ q p.1 p.2} =
      {x | KL.phi X L x ≠ 0 ∧ ∃ u : fibreBundle L x ⟶ lmE _ s, u ≠ 0} := by
  ext x
  constructor
  · rintro ⟨⟨x, l⟩, ⟨hx, hz⟩, rfl⟩
    exact ⟨hx, (exists_inZ_iff hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ hx).1
      ⟨l, hz⟩⟩
  · rintro ⟨hx, hu⟩
    obtain ⟨l, hz⟩ :=
      (exists_inZ_iff hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ hx).2 hu
    exact ⟨(x, l), ⟨hx, hz⟩, rfl⟩

/-- **(F2) on the curve.** The projection of `Z ∩ {φ_L ≠ 0}` to `X` is the preimage under `φ_L`
of the nontrivial part of the dual curve: `{x : φ_L(x) ≠ 0, h⁰(C, B ⊗ (P_x|_C)^∨) ≠ 0}`,
`B = A^∨ ⊗ K_C` (`KernelsPicZero.exists_hom_ne_zero_iff`). -/
theorem fst_image_inZ_eq_curve (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) :
    Prod.fst '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ | KL.phi X L p.1 ≠ 0 ∧ InZ L φ q p.1 p.2} =
      {x | KL.phi X L x ≠ 0 ∧ Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Stacks.Duality.LocallyFreeTwist.twist _
          (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L x)))).obj
            (lineBundle L t (K - D))) 0) ≠ 0} := by
  rw [fst_image_inZ_eq hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ]
  ext x
  refine and_congr_right fun hx => ?_
  have := isInvertibleModule_fibreBundle L x
  exact KernelsPicZero.exists_hom_ne_zero_iff hdim hamp n hn hh0 hNS t D K hKc s hD hs
    (fibreBundle L x) (by rw [cls_fibreBundle]; exact phi_mem_picZero L x)
    (by rw [cls_fibreBundle]; exact hx)

/-- **(F3) `Z` is symmetric under `x ↦ -x`** away from the `2`-torsion of `φ_L`: for `h⁰(A) = 2`,
`φ ∉ ℂ q`, `(x, l) ∈ Z` and `2 φ_L(x) ≠ 0` give `(-x, l) ∈ Z`
(`KernelsSymmetry.symmetric_of_pencil`, `P_{-x} ≅ P_x⁻¹`). -/
theorem inZ_inv (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) {l : ℂ}
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hx : InZ L φ q x l) (h2x : 2 • KL.phi X L x ≠ 0) :
    InZ L φ q x⁻¹ l := by
  have := isInvertibleModule_fibreBundle L x
  have := isInvertibleModule_fibreBundle L x⁻¹
  have := isInvertibleModule_invL (fibreBundle L x)
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv, -⟩ := KernelsSymmetry.symmetric_of_pencil hdim hamp n hn hh0 hNS t D K hKc s hD
    hs h2 q φ hφ l (fibreBundle L x) (by rw [cls_fibreBundle]; exact phi_mem_picZero L x)
    (by rwa [cls_fibreBundle]) u hu
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq (A := invL X (fibreBundle L x))
    (B := fibreBundle L x⁻¹) (by rw [cls_invL, cls_fibreBundle, cls_fibreBundle, phi_inv])
  exact exists_ne_zero_of_iso e ⟨v, hv⟩

/-- **(F1), higher rank: `Z_l` carries at most `h⁰(A)` classes.** For `φ ∉ ℂ q` (any `h⁰(A)`),
the classes `φ_L(y)`, `y ∈ Z_l`, are finitely many, at most `h⁰(A)`
(`KernelsHigherRank.mono_dsumDesc_kernel`). -/
theorem classes_inZ_fibre (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ) :
    (KL.phi X L '' {y | InZ L φ q y l}).Finite ∧
      (KL.phi X L '' {y | InZ L φ q y l}).ncard ≤ h0 (curveOf X L t) D := by
  refine finite_ncard_le_of_finset _ _ fun T hT => ?_
  rcases Nat.eq_zero_or_pos T.card with h0' | hpos
  · rw [h0']
    exact Nat.zero_le _
  obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, by omega⟩
  let e : Fin (k + 1) ≃ T := (finCongr hk.symm).trans T.equivFin.symm
  have hmem : ∀ i, ∃ y, InZ L φ q y l ∧ KL.phi X L y = (e i : _) := fun i => hT (e i).2
  choose y hy hyc using hmem
  choose u hu using hy
  have hinst : ∀ i, Stacks.Ample.IsInvertibleModule X.left (fibreBundle L (y i)) :=
    fun i => isInvertibleModule_fibreBundle L (y i)
  have hcls : ∀ i, cls (fibreBundle L (y i)) = (e i : _) :=
    fun i => (cls_fibreBundle L (y i)).trans (hyc i)
  have hψ : φ - l • q ≠ 0 := fun h => hφ l (sub_eq_zero.1 h)
  have := (KernelsHigherRank.mono_dsumDesc_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs
    (φ - l • q) hψ k (fun i => fibreBundle L (y i))
    (fun i => by rw [cls_fibreBundle]; exact phi_mem_picZero L (y i))
    (fun i j hij => e.injective (Subtype.ext ((hcls i).symm.trans (hij.trans (hcls j)))))
    u hu).2
  omega

/-- **Higher rank: `Z_l` is finite** (a finite union of `K(L)`-cosets). -/
theorem finite_inZ_fibre_higherRank (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ) : {y | InZ L φ q y l}.Finite := by
  have hfin : (KL.kernelSet X L).Finite := openKLFinite X hdim L hamp n hn hh0 hNS
  refine ((classes_inZ_fibre hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hφ l).1.biUnion
    fun c _ => (finite_phi_fibre L hfin c).1).subset fun y hy => ?_
  exact Set.mem_biUnion (Set.mem_image_of_mem _ hy) rfl

/-- **(F5) The eigenvalue is not constant.** For the canonical sequence and `φ ∉ ℂ q` (any
`h⁰(A)`): if the classes `φ_L(x) ≠ 0` with `Hom(P_x, E) ≠ 0` are infinitely many, the projection
of `Z ∩ {φ_L ≠ 0}` to `𝔸¹` takes infinitely many values (each `l` carries at most `h⁰(A)`
classes, `classes_inZ_fibre`, and every such class lies over some `l`, `exists_inZ_iff`). -/
theorem infinite_snd_image_inZ (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hinf : (KL.phi X L ''
      {x | KL.phi X L x ≠ 0 ∧ ∃ u : fibreBundle L x ⟶ lmE _ s, u ≠ 0}).Infinite) :
    (Prod.snd '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
      KL.phi X L p.1 ≠ 0 ∧ InZ L φ q p.1 p.2}).Infinite := by
  intro hfin
  refine hinf ((hfin.biUnion fun l _ =>
    (classes_inZ_fibre hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hφ l).1).subset ?_)
  rintro _ ⟨x, ⟨hx, hu⟩, rfl⟩
  obtain ⟨l, hz⟩ :=
    (exists_inZ_iff hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ hx).2 hu
  exact Set.mem_biUnion ⟨(x, l), ⟨hx, hz⟩, rfl⟩ ⟨x, hz, rfl⟩

end LM

end AbelianPetri.PencilIncidenceFibres
