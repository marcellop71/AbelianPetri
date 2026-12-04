/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PareschiSplit
import AbelianPetri.CanonicalMapProof

/-!
# `BaseLengthBound` from four named statements

Two members `C₁ = Z(s₁)`, `C₂ = Z(s₂)` of `|L|` meeting in finitely many points, `Z = C₁ ∩ C₂`
(the ideal `I_{C₁} + I_{C₂}`), `μ(x) = length 𝒪_{Z,x}`:

1. `KoszulIdentity`: `χ(𝒪_Z) = L·L`;
2. `ZeroDimLength`: on a `0`-dimensional `Z`, lengths are `≥ 1` and sum to at most `χ(𝒪_Z)`;
3. `LengthOneSimple`: `length 𝒪_{Z,x} = 1` makes `x` a simple base point (from `LocalLengthOne`,
   `𝒪_{Z,x} = A_P/(f₁, f₂)`, by Nakayama: `lengthOneSimple_of`);
4. `TwoMembers`: two members with no common curve component (proved, `twoMembers_of`).
-/

open AlgebraicGeometry CategoryTheory Opposite Stacks.Bertini Topology

namespace AbelianPetri.LengthBoundProof

open BasePointsClosedProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- The scheme-theoretic intersection `Z(s₁) ∩ Z(s₂)`. -/
noncomputable def meet (s₁ s₂ : Γ(L, ⊤)) : X.left.IdealSheafData :=
  zeroScheme X.left L s₁ ⊔ zeroScheme X.left L s₂

omit [GrpObj X] [IsAbelianVariety ℂ X] in
theorem coe_support_meet (s₁ s₂ : Γ(L, ⊤)) :
    ((meet L s₁ s₂).support : Set X.left) =
      ((zeroScheme X.left L s₁).support : Set X.left) ∩ (zeroScheme X.left L s₂).support := by
  rw [meet, Scheme.IdealSheafData.support_sup]
  rfl

/-- `length_{𝒪_{X,x}} 𝒪_{Z,x}`. -/
noncomputable def len (Z : X.left.IdealSheafData) (x : X.left) : ℤ :=
  Stacks.Chow.sheafMultiplicity (structSheaf Z) x

variable (X) in
/-- **(2)** On a closed subscheme with only closed points, lengths are `≥ 1` on the support
and add up to `χ(𝒪_Z) = h⁰(𝒪_Z)`. -/
def ZeroDimLength : Prop :=
  ∀ Z : X.left.IdealSheafData, (∀ x ∈ (Z.support : Set X.left), IsClosed ({x} : Set X.left)) →
    (∀ x ∈ (Z.support : Set X.left), 1 ≤ len Z x) ∧
    ∀ s : Finset X.left, (↑s : Set X.left) ⊆ Z.support → ∑ x ∈ s, len Z x ≤ chi X (structSheaf Z)

/-- **(1) Koszul**: two members meeting in finitely many points have `χ(𝒪_{C₁ ∩ C₂}) = L·L`
(`0 → L⁻² → L⁻¹ ⊕ L⁻¹ → 𝒪 → 𝒪_Z → 0`). -/
def KoszulIdentity (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞)) : Prop :=
  ∀ s₁ s₂ : Γ(L, ⊤), s₁ ≠ 0 → s₂ ≠ 0 →
    (∀ x ∈ ((meet L s₁ s₂).support : Set X.left), IsClosed ({x} : Set X.left)) →
    chi X (structSheaf (meet L s₁ s₂)) = intersectionNumber ℂ X.hom (𝟙 X.left) 2 hd ![L, L]

/-- **(3) Length one is simple**: at a point where two members meet with length one, they are
transversal, so some member is smooth there. -/
def LengthOneSimple : Prop :=
  ∀ [FiniteDimensional ℂ (globalSections ℂ X.hom L)] (w₁ w₂ : (GenericAlg.sectionsFamily X L).V),
    w₁ ≠ 0 → w₂ ≠ 0 →
    (∀ x ∈ ((meet L w₁ w₂).support : Set X.left), IsClosed ({x} : Set X.left)) →
    ∀ x ∈ ((meet L w₁ w₂).support : Set X.left), len (meet L w₁ w₂) x = 1 →
      BaseLocusCount.SimpleAt (GenericAlg.sectionsFamily X L) x

/-- **(4)** Two members of `|L|` with no common curve component. -/
def TwoMembers : Prop :=
  ∀ [FiniteDimensional ℂ (globalSections ℂ X.hom L)],
    ∃ w₁ w₂ : (GenericAlg.sectionsFamily X L).V, w₁ ≠ 0 ∧ w₂ ≠ 0 ∧
      ∀ x ∈ ((meet L w₁ w₂).support : Set X.left), IsClosed ({x} : Set X.left)

/-- **`BaseLengthBound` from (1)–(4)**, `μ(x) = length 𝒪_{C₁ ∩ C₂, x}`. -/
theorem baseLengthBound_of (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) (hn : 2 ≤ n)
    (h1 : KoszulIdentity L hdim.le) (h2 : ZeroDimLength X) (h3 : LengthOneSimple L)
    (h4 : TwoMembers L) : BaseLengthBound X L n := by
  intro _
  obtain ⟨w₁, w₂, hw₁, hw₂, hcl⟩ := h4
  have hBZ : (GenericAlg.sectionsFamily X L).commonZeroSet ⊆
      ((meet L w₁ w₂).support : Set X.left) := by
    intro x hx
    exact (Set.ext_iff.1 (coe_support_meet L _ _) x).2
      ⟨Set.mem_iInter.1 hx w₁, Set.mem_iInter.1 hx w₂⟩
  obtain ⟨hpos, hsum⟩ := h2 (meet L w₁ w₂) hcl
  obtain ⟨t, ht⟩ := DegDiv.exists_section_ne_zero X L n hn hh0
  have hLL : intersectionNumber ℂ X.hom (𝟙 X.left) 2 hdim.le ![L, L] = 2 * (n : ℤ) := by
    rw [← DegDiv.β_cls hdim.le L L, DegDiv.β_cls_self hdim.le hdim L hamp t ht,
      chi_eq_h0 X hdim L hamp, hh0]
  have hχ := h1 w₁ w₂ hw₁ hw₂ hcl
  refine ⟨fun x => (len (meet L w₁ w₂) x).toNat, fun x hx => ⟨?_, fun h => ?_⟩, fun s hs => ?_⟩
  · have := hpos x (hBZ hx); simp only; omega
  · have := hpos x (hBZ hx)
    simp only at h
    exact h3 w₁ w₂ hw₁ hw₂ hcl x (hBZ hx) (by omega)
  · have hsZ : (↑s : Set X.left) ⊆ (meet L w₁ w₂).support := hs.trans hBZ
    have h := hsum s hsZ
    have hc : ((∑ x ∈ s, (len (meet L w₁ w₂) x).toNat : ℕ) : ℤ) = ∑ x ∈ s, len (meet L w₁ w₂)
        x := by
      push_cast
      exact Finset.sum_congr rfl fun x hx => Int.toNat_of_nonneg (by
        have := hpos x (hsZ hx); omega)
    have : ((∑ x ∈ s, (len (meet L w₁ w₂) x).toNat : ℕ) : ℤ) ≤ ((2 * n : ℕ) : ℤ) := by
      rw [hc]; push_cast; linarith
    exact_mod_cast this

/-- **(4) proved**: a member `C₁` through a closed point and a member `C₂` through a closed point
off `C₁` share no curve component. A common non-closed point `q` would make `{q}⁻` the curve
component of `C₂` (`topDim_eq`), while the closed point `y ∈ C₂ \ C₁` lies, by purity, on a curve
component of `C₂`, i.e. on `{q}⁻ ⊆ C₁`. -/
theorem twoMembers_of (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) : TwoMembers L := by
  intro _
  have hr : 2 ≤ Module.finrank ℂ (Stacks.Bertini.globalSections ℂ X.hom L) := by
    rw [GenericAlg.finrank_globalSections hh0]; exact hn
  have hsm : Smooth X.hom := smooth_hom X
  have hne : ∀ (w : Γ(L, ⊤)) (z : X.left), z ∈ ((zeroScheme X.left L w).support : Set X.left) →
      Nonempty (zeroScheme X.left L w).subscheme := fun w z hw => by
    rw [← Scheme.IdealSheafData.range_subschemeι] at hw
    obtain ⟨a, -⟩ := hw
    exact ⟨a⟩
  obtain ⟨z0, -, hz0⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X.left))
  obtain ⟨w₁, hw₁, hz0w⟩ := exists_vanishing_section L hsm hr hz0
  have := hne w₁ z0 hz0w
  have hC₁ : ((zeroScheme X.left L w₁).support : Set X.left) ≠ Set.univ :=
    support_ne_univ_of_dim _ (dim_zeroScheme hdim L w₁ hw₁) (by norm_num) hdim
  obtain ⟨y, hyC, hycl⟩ := nonempty_inter_closedPoints
    (Z := ((zeroScheme X.left L w₁).support : Set X.left)ᶜ)
    (Set.nonempty_compl.2 hC₁) (zeroScheme X.left L
        w₁).support.isClosed.isOpen_compl.isLocallyClosed
  have hycl' : IsClosed ({y} : Set X.left) := hycl
  obtain ⟨w₂, hw₂, hyw⟩ := exists_vanishing_section L hsm hr hycl'
  have := hne w₂ y hyw
  refine ⟨w₁, w₂, hw₁, hw₂, fun q hq => ?_⟩
  replace hq := (Set.ext_iff.1 (coe_support_meet L _ _) q).1 hq
  by_contra hqc
  obtain ⟨ξ, hξE, hξy, hξco⟩ := exists_generalization hdim L w₂ hw₂ hyw
  have hξc : ¬ IsClosed ({ξ} : Set X.left) := by
    intro h
    have hyξ : y = ξ := by
      have := specializes_iff_mem_closure.1 hξy
      rw [h.closure_eq] at this
      exact this
    have h2 := coheight_eq_two_of_isClosed hdim hycl'
    rw [hyξ] at h2
    rw [h2] at hξco
    exact absurd hξco (by decide)
  obtain ⟨Wξ, hWξ⟩ := exists_topDim_of_not_isClosed hdim L w₂ hw₂ hξE hξc
  obtain ⟨Wq, hWq⟩ := exists_topDim_of_not_isClosed hdim L w₂ hw₂ hq.2 hqc
  have heq := topDim_eq hdim L hamp hNS w₂ hw₂ Wξ Wq
  have hy : y ∈ closure ({ξ} : Set X.left) := specializes_iff_mem_closure.1 hξy
  rw [← hWξ, heq, hWq] at hy
  exact hyC ((zeroScheme X.left L w₁).support.isClosed.closure_subset_iff.2
    (Set.singleton_subset_iff.2 hq.1) hy)

/-- **Local algebra of (3)**: if `s P ⊆ P²` for some `s ∉ P` in a Noetherian domain, then
`P = 0` (Nakayama in `A_P`). -/
theorem eq_bot_of_smul_le_sq {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] (s : A) (hs : s ∉ P) (h : ∀ p ∈ P, s * p ∈ P ^ 2) : P = ⊥ := by
  let R := Localization.AtPrime P
  have hm : IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R • IsLocalRing.maximalIdeal
      R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.smul_eq_mul, ← Ideal.map_mul,
      ← pow_two, Ideal.map_le_iff_le_comap]
    intro p hp
    have hu : IsUnit (algebraMap A R s) :=
      IsLocalization.map_units R (⟨s, hs⟩ : P.primeCompl)
    have h1 : algebraMap A R (s * p) ∈ Ideal.map (algebraMap A R) (P ^ 2) :=
      Ideal.mem_map_of_mem _ (h p hp)
    rw [map_mul] at h1
    obtain ⟨u, hu'⟩ := hu
    have : algebraMap A R p = ((u⁻¹ : Rˣ) : R) * (algebraMap A R s * algebraMap A R p) := by
      rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
    rw [Ideal.mem_comap, this]
    exact Ideal.mul_mem_left _ _ h1
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal R) (IsNoetherian.noetherian _) hm
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  rw [← Localization.AtPrime.under_maximalIdeal (I := P), hbot]
  exact Ideal.comap_bot_of_injective _ (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors)

/-- **(3a) The local length.** At a point `x` of a trivializing chart where two members meet with
length one, the chart equations `f₁, f₂` generate the maximal ideal `P_x` after localization:
some `s ∉ P_x` has `s P_x ⊆ (f₁, f₂)`. (`𝒪_{Z,x} = A_P/(f₁,f₂)` of length one is the residue
field.) -/
def LocalLengthOne : Prop :=
  ∀ [FiniteDimensional ℂ (globalSections ℂ X.hom L)] (w₁ w₂ : (GenericAlg.sectionsFamily X L).V)
    (c : (GenericAlg.sectionsFamily X L).Chart) (x : c.U.toScheme), w₁ ≠ 0 → w₂ ≠ 0 →
    (∀ x ∈ ((meet L w₁ w₂).support : Set X.left), IsClosed ({x} : Set X.left)) →
    c.U.ι x ∈ ((meet L w₁ w₂).support : Set X.left) → len (meet L w₁ w₂) (c.U.ι x) = 1 →
    ∃ s ∉ (c.U.toScheme.toSpecΓ x).asIdeal, ∀ p ∈ (c.U.toScheme.toSpecΓ x).asIdeal,
      s * p ∈ Ideal.span {FamilyDivisors.chartFunction c.triv w₁,
        FamilyDivisors.chartFunction c.triv w₂}

/-- **(3) from (3a)**: if every chart equation lay in `P_x²`, then `s P_x ⊆ (f₁, f₂) ⊆ P_x²`, so
`P_x = 0` and `f₁ = 0` on the chart, so the member `Z(w₁)` would contain the generic point. -/
theorem lengthOneSimple_of (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (h : LocalLengthOne L) : LengthOneSimple L := by
  intro _ w₁ w₂ hw₁ hw₂ hcl x hx hlen c hxc
  classical
  let : Algebra ℂ Γ(c.U.toScheme, ⊤) := (FamilyDivisors.chartRingHom c.U).toAlgebra
  have : Smooth (GenericAlg.sectionsFamily X L).toBase := smooth_hom X
  have : Algebra.Smooth ℂ Γ(c.U.toScheme, ⊤) :=
    RingHom.smooth_algebraMap.1 (CharZeroBertini.smooth_chartRingHom (GenericAlg.sectionsFamily X L)
        c.U)
  have : IsNoetherianRing Γ(c.U.toScheme, ⊤) := Algebra.FiniteType.isNoetherianRing ℂ _
  let x' : c.U.toScheme := ⟨x, hxc⟩
  let P := (c.U.toScheme.toSpecΓ x').asIdeal
  obtain ⟨s, hs, hsP⟩ := h w₁ w₂ c x' hw₁ hw₂ hcl hx hlen
  by_contra hall
  push Not at hall
  have hsq : ∀ w : (GenericAlg.sectionsFamily X L).V, FamilyDivisors.chartFunction c.triv w ∈ P ^
      2 := by
    intro w
    have h1 := FamilyDivisors.chartFunction_mem_span_chartEquation c.triv w
    rw [← FamilyDivisors.range_chartEquationIndex] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨i, rfl⟩
    exact hall i
  have hP : P = ⊥ := by
    refine eq_bot_of_smul_le_sq P s hs fun p hp => ?_
    refine (Ideal.span_le.2 ?_) (hsP p hp)
    intro f hf
    rcases hf with rfl | hf
    · exact hsq w₁
    · rw [Set.mem_singleton_iff] at hf; rw [hf]; exact hsq w₂
  have hf0 : FamilyDivisors.chartFunction c.triv w₁ = 0 := by
    have : FamilyDivisors.chartFunction c.triv w₁ ∈ P := by
      have := (Set.ext_iff.1 (coe_support_meet L _ _) x).1 hx
      exact (FamilyDivisors.mem_divisorSet_iff c.triv w₁ x').1 this.1 |> fun h' => by
        rw [← Scheme.toSpecΓ_preimage_zeroLocus] at h'
        exact (PrimeSpectrum.mem_zeroLocus _ _).1 h' rfl
    rw [hP] at this
    exact this
  -- the generic point lies in `Z(w₁)`
  have hη : genericPoint X.left ∈ c.U := by
    obtain ⟨a⟩ := c.nonempty
    exact ((genericPoint_spec X.left).mem_open_set_iff c.U.isOpen).2 ⟨a.1, trivial, a.2⟩
  have hηZ : genericPoint X.left ∈ ((zeroScheme X.left L w₁).support : Set X.left) := by
    refine (FamilyDivisors.mem_divisorSet_iff c.triv w₁ ⟨_, hη⟩).2 ?_
    rw [← Scheme.toSpecΓ_preimage_zeroLocus]
    refine (PrimeSpectrum.mem_zeroLocus _ _).2 ?_
    rw [Set.singleton_subset_iff, hf0]
    exact Ideal.zero_mem _
  have : Nonempty (zeroScheme X.left L w₁).subscheme := by
    rw [← Scheme.IdealSheafData.range_subschemeι] at hηZ
    obtain ⟨a, -⟩ := hηZ
    exact ⟨a⟩
  refine support_ne_univ_of_dim _ (dim_zeroScheme hdim L w₁ hw₁) (by norm_num) hdim ?_
  exact Set.eq_univ_of_forall fun z =>
    ((genericPoint_spec X.left).specializes (Set.mem_univ z)).mem_closed
      (zeroScheme X.left L w₁).support.isClosed hηZ

end AbelianPetri.LengthBoundProof
