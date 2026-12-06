/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.GonalComponent
import AbelianPetri.Rank.ZeroSumTwo
import AbelianPetri.Rigidity.AssemblyCount
import AbelianPetri.Rigidity.AssemblyForms
import AbelianPetri.Rigidity.SpreadCharts
import AbelianPetri.Rigidity.ZeroCurves

/-!
# Gonal components of degree `1` and `2`

Item W3a of the plan for the case `k = 2` in every rank. `X` is an abelian surface over `ℂ`
with `NS(X) = ℤ[L]`, `h⁰(L) = n ≥ 2`; `IsGonal X L k Z₀` is the predicate of
`Rank/Hypotheses.lean`.

## What is proved

* `not_isGonal_one`: no integral component `Z₀` of the incidence
  `Z = {(a, l) : Hom(P_a, ker(φ - l q)) ≠ 0}` of any `φ` (on `ℂ`-points `Z₀ ⊆ Z` is enough;
  `φ ∉ ℂ q` is not needed, nor `h⁰(D)`) is `IsGonal 1`. `Z₀` is vertical
  (`IsGonal.vertical_of_one`), over a point `a₀`; `Z₀` has points over infinitely many `l`, so
  `a₀` has infinitely many eigenvalues, hence `φ_L(a₀) = 0`
  (`Rank.finite_eigen_of_phi_ne_zero`, the argument of `Rank.mem_kernelSet_of_vertical`); then
  the class `0` lies in a general fibre, against the field `degree`.
* `noGonalOne`: `NoGonalSecondHomAt X L n r 1 t` for every `r` and `t` (no smoothness or genus
  premise on `C_t`: the instances in `NoGonalSecondHomAt` are all that is used).
* `IsGonal.isRationalQuotient_two`: an integral `IsGonal 2` curve `Z₀` is a rational quotient
  by its stabiliser in `K(L) ⋊ {±1}` (`actGroup (pmGroup X (klSubgroup X L)).subtype Z₀`).
  The two classes of a general fibre are `{c, -c}` (`IsGonal.zeroSum_two`), so two points of a
  general fibre differ by an element of `K(L) ⋊ {±1}`, which stabilises `Z₀`
  (`exists_finite_mem_stab_of_finite`); so `[ℂ(Z₀) : ℂ(l)] ≤ |H|` and
  `isRationalQuotient_of_finrank_le` applies (as in `eq_of_classes_eventually_eq`, with
  `pmGroup` in place of `transFam`). No saturation of `Z₀` is needed.
* `exists_countable_genPt_gonalTwo_of` (from (D), (Z), `K(L)` finite) and
  `genPt_mem_countable_of_gonalTwo` (unconditional in the setting of the final theorem, with
  (D), (C), (A), (N), (Z) supplied by `formsDescend_of_formsInvariant` / `formsInvariant`,
  `hasCentres`, `actsThroughX`, `notContracted`, `countableZeroCurves`): there is a countable
  set `C` of non-rational points of `X` containing `genPt Z₀` for **every** integral
  `IsGonal 2` curve `Z₀ ⊂ X × 𝔸¹`, not only for components of the incidence of some `φ`. Two
  different `X`-coordinates are automatic for `k = 2` (`IsGonal.exists_ne_pt`).

## What is not proved

* Nothing about `k ≥ 3`, nor the count over one dual curve for `k = 2` (that is `HypU`,
  W4a).
* The fields `birational` and `infty` of `IsGonal` are used only through
  `IsGonal.zeroSum_two` (`infty`); `birational` is not used.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Rank

open PencilFamily PencilIncidence DegreeGMinusOne IncidenceScheme IncidenceAction
  IncidenceRational PencilIncidenceFibres Stacks.Zeta KLVanish

attribute [local instance] AlgebraicGeometry.modulesLinear

/-! ### Degree `1` never occurs -/

section One

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **No component of the incidence is gonal of degree `1`.** A vertical `IsGonal 1` curve
lies over a point `a₀` with infinitely many eigenvalues, so `φ_L(a₀) = 0`, and the class `0`
lies in a general fibre, against `degree`. -/
theorem not_isGonal_one (hdim : topologicalKrullDim X.left = 2)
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
    (Z : Set (fam X)) (hZ : ∀ a l, PtIn X Z a l → InZ L φ q a l)
    (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)] (hZ₀ : (Z₀ : Set (fam X)) ⊆ Z) :
    ¬ IsGonal X L 1 Z₀ := by
  intro h
  have hK : (KL.kernelSet X L).Finite := openKLFinite X hdim L hamp n hn hh0 hNS
  obtain ⟨l₀, ⟨a₀, ha₀⟩, hl₀⟩ :=
    (h.dominant.sdiff (Filter.eventually_cofinite.1 h.degree)).nonempty
  have hdeg₀ := not_not.1 hl₀
  -- every point of `Z₀` lies over `a₀`, so `a₀` has infinitely many eigenvalues
  have hinf : {l : ℂ | InZ L φ q a₀ l}.Infinite := by
    refine h.dominant.mono ?_
    rintro l ⟨a, ha⟩
    rw [h.vertical_of_one hdim hK ha ha₀] at ha
    exact hZ a₀ l (hZ₀ ha)
  have hphi : KL.phi X L a₀ = 0 := by
    by_contra hne
    have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
    exact hinf (finite_eigen_of_phi_ne_zero hdim hamp hNS hE j q w hS φ hne)
  exact hdeg₀.2 ⟨a₀, ha₀, hphi⟩

variable (X L) in
/-- **`k = 1` never occurs** (W3a): `NoGonalSecondHomAt X L n r 1 t` for every `r` and `t`. -/
theorem noGonalOne (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (r : ℕ) (t : Γ(L, ⊤)) : NoGonalSecondHomAt X L n r 1 t := by
  rintro _ _ _ _ D K - hD - - s hs m j q w hS - φ - Z hZ Z₀ _ hZ₀ ⟨h, -⟩
  exact not_isGonal_one hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ Z
    (fun a l ha => (hZ a l).1 ha) Z₀ hZ₀ h

end One

/-! ### Degree `2`: a rational quotient, and countably many points -/

section Two

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- Two points of `X` whose classes are equal or opposite differ by an element of
`K(L) ⋊ {±1}`. -/
theorem exists_pmGroup_of_phi {a b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (l : ℂ)
    (h : KL.phi X L b = KL.phi X L a ∨ KL.phi X L b = -KL.phi X L a) :
    ∃ σ : pmGroup X (klSubgroup X L),
      ((pmGroup X (klSubgroup X L)).subtype σ).asIso.hom.base (pt a l) = pt b l := by
  rcases h with h1 | h1
  · obtain ⟨σ, hσ⟩ := exists_pmGroup_trans (K := klSubgroup X L) (k := a⁻¹ * b) (by
      rw [mem_klSubgroup, KL.phi_mul, phi_inv, h1, neg_add_cancel])
    exact ⟨σ, by rw [Subgroup.subtype_apply, hσ, mul_inv_cancel_left]⟩
  · obtain ⟨σ, hσ⟩ := exists_pmGroup_refl (K := klSubgroup X L) (k := a * b) (by
      rw [mem_klSubgroup, KL.phi_mul, h1, add_neg_cancel])
    exact ⟨σ, by rw [Subgroup.subtype_apply, hσ, inv_mul_cancel_left]⟩

/-- **An integral gonal curve of degree `2` is a rational quotient** by its stabiliser in
`K(L) ⋊ {±1}`: a general fibre has classes `{c, -c}` (`IsGonal.zeroSum_two`), so it is one
orbit of the stabiliser, and `[ℂ(Z₀) : ℂ(l)] ≤ |H|`. -/
theorem IsGonal.isRationalQuotient_two (hdim : topologicalKrullDim X.left = 2)
    (hK : (KL.kernelSet X L).Finite) {Z₀ : Closeds (fam X)} [IsIntegral (redSub Z₀)]
    (h : IsGonal X L 2 Z₀) :
    IsRationalQuotient (redA Z₀) (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀) := by
  have : Finite (klSubgroup X L) := hK.to_subtype
  have := isDominant_redA Z₀ h.dominant
  obtain ⟨B, hB, hstab⟩ :=
    exists_finite_mem_stab_of_finite (pmGroup X (klSubgroup X L)).subtype Z₀ h.fibre_finite
  have hB₀ := Filter.eventually_cofinite.1 (h.zeroSum_two hdim hK)
  have hcard : ∀ l, l ∈ (B ∪ {l | ¬∃ c, fibreClasses X L Z₀ l = {c, -c}})ᶜ →
      {a | PtIn X Z₀ a l}.ncard ≤
        Nat.card (actGroup (pmGroup X (klSubgroup X L)).subtype Z₀) := by
    intro l hl
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hl
    obtain ⟨hlB, c, hc⟩ := hl
    rcases Set.eq_empty_or_nonempty {a | PtIn X Z₀ a l} with he | ⟨a₀, ha₀⟩
    · rw [he, Set.ncard_empty]
      exact Nat.zero_le _
    · have hinj : Function.Injective fun a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X => pt a l :=
        fun a a' haa => (incPt_apply_injective haa).1
      have hw : pt a₀ l ∈ Set.range (redι Z₀).base := by
        rw [range_redι]
        exact ha₀
      obtain ⟨w₀, hw₀⟩ := hw
      have hpm : ∀ b, PtIn X Z₀ b l → KL.phi X L b = c ∨ KL.phi X L b = -c := by
        intro b hb
        have : KL.phi X L b ∈ fibreClasses X L Z₀ l := ⟨b, hb, rfl⟩
        rwa [hc, Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rw [← Set.ncard_image_of_injective _ hinj, ← Set.ncard_univ]
      refine (Set.ncard_le_ncard (t := (fun σ : actGroup (pmGroup X (klSubgroup X L)).subtype Z₀ =>
        (redι Z₀).base (σ.1.asIso.hom.base w₀)) '' Set.univ) ?_ (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite _))
      rintro _ ⟨b, hb, rfl⟩
      have hba : KL.phi X L b = KL.phi X L a₀ ∨ KL.phi X L b = -KL.phi X L a₀ := by
        rcases hpm a₀ ha₀ with h1 | h1 <;> rcases hpm b hb with h2 | h2
        · exact Or.inl (h2.trans h1.symm)
        · exact Or.inr (by rw [h2, h1])
        · exact Or.inr (by rw [h2, h1, neg_neg])
        · exact Or.inl (h2.trans h1.symm)
      obtain ⟨σ, hσ⟩ := exists_pmGroup_of_phi l hba
      have hg := hstab σ a₀ l hlB ha₀ (hσ ▸ hb)
      refine ⟨⟨resAut _ Z₀ ⟨σ, hg⟩, ⟨σ, hg⟩, rfl⟩, Set.mem_univ _, ?_⟩
      change (redι Z₀).base ((resAut _ Z₀ ⟨σ, hg⟩).asIso.hom.base w₀) = pt b l
      rw [resAut_apply, hw₀]
      exact hσ
  have hA := actGroup_redA (pmGroup X (klSubgroup X L)).subtype Z₀ (pmGroup_famA X _)
  have hfd := finiteDimensional_adjoin_coordOf (redA Z₀) (finite_functionField Z₀ h.fibre_finite)
  exact isRationalQuotient_of_finrank_le (redA Z₀) _ hA hfd
    (IncidenceDegree.finrank_adjoin_coordOf_le Z₀ _ _ (hB.union hB₀).infinite_compl
      fun l hl => by
        rw [← (h.fibre_finite l).cast_ncard_eq]
        exact_mod_cast hcard l hl)

/-- **Countably many points under gonal curves of degree `2`**, from (D), (Z) and `K(L)`
finite: a countable set of non-rational points of `X` contains `genPt Z₀` for every integral
`IsGonal 2` curve `Z₀ ⊂ X × 𝔸¹`. -/
theorem exists_countable_genPt_gonalTwo_of (hdim : topologicalKrullDim X.left = 2)
    (hK : (KL.kernelSet X L).Finite) (hD : Rigidity.FormsDescend X L)
    (hZ : Rigidity.CountableZeroCurves X) :
    ∃ C : Set X.left, C.Countable ∧ (∀ x ∈ C, Rigidity.IsNonRationalPoint X x) ∧
      ∀ (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)], IsGonal X L 2 Z₀ →
        Rigidity.genPt X Z₀ ∈ C := by
  obtain ⟨C, hCc, hCmem⟩ := Rigidity.exists_countable_genPt hD (Rigidity.hasCentres X)
    (Rigidity.actsThroughX X L) (Rigidity.notContracted X) hZ
  refine ⟨{x ∈ C | Rigidity.IsNonRationalPoint X x}, hCc.mono (Set.sep_subset _ _),
    fun x hx => hx.2, fun Z₀ _ h => ?_⟩
  have := isDominant_redA Z₀ h.dominant
  have hpt := h.exists_ne_pt le_rfl
  exact ⟨hCmem Z₀ h.fibre_finite (h.isRationalQuotient_two hdim hK) hpt,
    Rigidity.isNonRationalPoint_genPt X Z₀ hpt⟩

variable (X L) in
/-- **Countably many points under gonal curves of degree `2`** (W3a), in the setting of the
final theorem: a countable set `C` of non-rational points of `X` contains `genPt Z₀` for every
integral `IsGonal 2` curve `Z₀ ⊂ X × 𝔸¹`, in particular for every gonal component of degree `2`
of the incidence of a second homomorphism, whatever the curve `C_t`, the divisor and `φ`. -/
theorem genPt_mem_countable_of_gonalTwo (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    ∃ C : Set X.left, C.Countable ∧ (∀ x ∈ C, Rigidity.IsNonRationalPoint X x) ∧
      ∀ (Z₀ : Closeds (fam X)) [IsIntegral (redSub Z₀)], IsGonal X L 2 Z₀ →
        Rigidity.genPt X Z₀ ∈ C :=
  exists_countable_genPt_gonalTwo_of hdim (openKLFinite X hdim L hamp n hn hh0 hNS)
    (Rigidity.formsDescend_of_formsInvariant hdim hamp hn hh0 hNS
      (Rigidity.formsInvariant X L hdim))
    (Rigidity.countableZeroCurves X hdim)

end Two

end AbelianPetri.Rank
