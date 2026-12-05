/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.KInv.Divisible

/-!
# The reduced section of a curve and of a finite union of translates (plan J v3, §7 flag 1)

`KL.CurveSection` gives, for a curve `C` in the abelian surface `X`, an invertible sheaf with a
section whose zero scheme has SUPPORT `C`. Here the zero scheme is `C`, or a finite union of
curves, with its REDUCED structure, i.e. the ideal sheaf `vanishingIdeal`. Closed sets are
`TopologicalSpace.Closeds X.left`; `translate X a` is `x ↦ x * a`, so
`translateCloseds a C = t_a⁻¹ C = C · a⁻¹`.

## Proved

On a general scheme `Y`:
* `divisorClass I`: `[𝒪(D)]` for an effective Cartier divisor, `0` otherwise;
  `cls_eq_divisorClass`: a sheaf with a nonzero section of zero scheme `I` has that class;
  `divisorClass_prod`: a finite product of effective Cartier divisors is one, of class the sum.
* `vanishingIdeal_sup_eq_mul`: if the reduced `C` is an effective Cartier divisor and `Z` is the
  closure of `Z \ C`, then `I(C ∪ Z) = I(C) · I(Z)` (radical ideals; from `Z = D · (Z : D)`,
  `mul_colon_eq_of_isEffectiveCartierDivisor`, and a density argument on each affine open,
  `mem_vanishingIdeal_of_mul_mem`). No factoriality, no primes, no dimension.
* `vanishingIdeal_finset_sup`: for finitely many irreducible closed sets, none inside another,
  each Cartier with its reduced structure, the reduced ideal of the union is the product.

On the abelian surface (`hdim`; no ampleness, no hypothesis on `NS(X)`), `IsCurveIn C` meaning
closed irreducible, not everything, infinite:
* `isEffectiveCartierDivisor_vanishingIdeal`, `isIntegral_vanishingIdeal`,
  `eq_of_le_of_isCurveIn` (a curve inside a curve is that curve).
* (i) `exists_reduced_section_of_curve`: `N`, `s ≠ 0` with `zeroScheme N s = vanishingIdeal C`,
  integral, `[N] = divisorClass (vanishingIdeal C)`.
* (ii) `exists_reduced_section_of_curves`: for a `Finset` of curves, `N`, `s ≠ 0` with zero
  scheme the reduced union and `[N]` the sum of the classes of the curves.
* `vanishingIdeal_translateCloseds`: `I(t_a⁻¹ C) = (I(C)).comap t_a`;
  `divisorClass_translateCloseds_sub_mem`: `[𝒪(t_a⁻¹ C)] - [𝒪(C)] ∈ Pic⁰`.
* (iii) `exists_invariant_reduced_section`: `H` a finite subgroup of `X(ℂ)`, `C` a curve:
  `N`, `s ≠ 0`, `zeroScheme N s = vanishingIdeal (orbitCloseds H C)` (so reduced, with support
  `H · C`: `mem_orbitCloseds`), `(zeroScheme N s).comap (translate X a).left = zeroScheme N s`
  for `a ∈ H`, and `[N] - m [𝒪(C)] ∈ Pic⁰` with `m = (translates H C).card` the number of
  distinct translates (`card_translates_pos`, `card_translates_le`).
  `exists_invariant_reduced_section_of_cls`: the same with `[N] - (m k₁) [L] ∈ Pic⁰` when
  `[𝒪(C)] - k₁ [L] ∈ Pic⁰`, the hypothesis shape of `KInv.KLInvariantDivisible`;
  `dvd_card_translates_mul`: hence `n ∣ m k₁` for `H = K(L)`.

## Not proved here

* `m = |H| / |Stab_H(C)|` (only `1 ≤ m ≤ |H|`).
* D3 itself (`K(L) · Γ₁ = Γ` for a component `Γ₁` of the incidence curve): it needs the class
  number of `Γ` and the comparison of `degH` under `𝒪_Γ ↠ 𝒪_{K·Γ₁}`; `dvd_card_translates_mul`
  is the input from this file.
* The statement for a reduced closed subscheme of pure dimension one not given as a finite
  union of curves (decomposition into irreducible components is not done here).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.ReducedCurveSection

open ExceptionalCurveContraction

/-! ### Reduced unions on a general scheme -/

section General

open Stacks.Divisors Scheme.IdealSheafData

variable {Y : Scheme.{0}}

/-- The class of an ideal sheaf in the Picard group: `[𝒪(D)]` if it is an effective Cartier
divisor, `0` otherwise. -/
noncomputable def divisorClass (I : Y.IdealSheafData) : Stacks.Picard.ofScheme Y := by
  classical
  exact if h : IsEffectiveCartierDivisor I then @picardClass Y I h else 0

theorem divisorClass_eq (I : Y.IdealSheafData) [h : IsEffectiveCartierDivisor I] :
    divisorClass I = picardClass I := by
  unfold divisorClass
  split
  · rfl
  · contradiction

/-- The class of an invertible sheaf with a nonzero section is the class of its zero scheme. -/
theorem cls_eq_divisorClass [IsIntegral Y] (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N]
    (s : Γ(N, ⊤)) (hs : s ≠ 0) (I : Y.IdealSheafData)
    (hI : Stacks.RegularSectionSequence.zeroScheme Y N s = I)
    [hc : IsEffectiveCartierDivisor (Stacks.RegularSectionSequence.zeroScheme Y N s)] :
    cls N = divisorClass I := by
  subst hI
  rw [divisorClass_eq, KernelsDet.picardClass_zeroScheme N s hs]

/-- A finite product of effective Cartier divisors is one, and its class is the sum. -/
theorem divisorClass_prod {α : Type*} (S : Finset α) (I : α → Y.IdealSheafData)
    (h : ∀ i ∈ S, IsEffectiveCartierDivisor (I i)) :
    IsEffectiveCartierDivisor (∏ i ∈ S, I i) ∧
      divisorClass (∏ i ∈ S, I i) = ∑ i ∈ S, divisorClass (I i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Scheme.IdealSheafData.one_eq_top]
    have := isEffectiveCartierDivisor_top (X := Y)
    exact ⟨this, by rw [divisorClass_eq, picardClass_top]⟩
  | insert i S hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h0 := h i (Finset.mem_insert_self i S)
    have h3 := isEffectiveCartierDivisor_mul _ _ h0 h1
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨h3, by rw [divisorClass_eq, picardClass_mul, ← divisorClass_eq, ← divisorClass_eq, h2]⟩

/-- **Division by a closed set none of whose points is isolated from the rest.** If `Z` is the
closure of `Z \ C`, a function `f` on an affine open `U` with `f · I_C(U) ⊆ I_Z(U)` (radical
ideals) lies in `I_Z(U)`. -/
theorem mem_vanishingIdeal_of_mul_mem (Z C : Closeds Y)
    (hZ : (Z : Set Y) ⊆ closure ((Z : Set Y) \ (C : Set Y))) (U : Y.affineOpens) (f : Γ(Y, U.1))
    (hf : ∀ j ∈ (vanishingIdeal C).ideal U, f * j ∈ (vanishingIdeal Z).ideal U) :
    f ∈ (vanishingIdeal Z).ideal U := by
  have _ := isOpenImmersion_fromSpec U
  have hcl : IsClosed (PrimeSpectrum.zeroLocus ({f} : Set Γ(Y, U.1))) :=
    PrimeSpectrum.isClosed_zeroLocus _
  have hdense : (U.2.fromSpec : _ → Y) ⁻¹' (Z : Set Y) ⊆
      closure ((U.2.fromSpec : _ → Y) ⁻¹' ((Z : Set Y) \ (C : Set Y))) := by
    rw [← IsOpenMap.preimage_closure_eq_closure_preimage
      U.2.fromSpec.isOpenEmbedding.isOpenMap U.2.fromSpec.continuous]
    exact Set.preimage_mono hZ
  have hsub : (U.2.fromSpec : _ → Y) ⁻¹' ((Z : Set Y) \ (C : Set Y)) ⊆
      PrimeSpectrum.zeroLocus ({f} : Set Γ(Y, U.1)) := by
    intro (p : PrimeSpectrum Γ(Y, U.1)) hp
    refine (PrimeSpectrum.mem_zeroLocus p _).2 (Set.singleton_subset_iff.2 ?_)
    have hpC : p ∉ PrimeSpectrum.zeroLocus (↑((vanishingIdeal C).ideal U) : Set Γ(Y, U.1)) := by
      rw [zeroLocus_ideal_vanishingIdeal]
      exact hp.2
    rw [PrimeSpectrum.mem_zeroLocus] at hpC
    obtain ⟨j, hj, hjp⟩ := Set.not_subset.1 hpC
    have h1 := hf j hj
    rw [vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal] at h1
    exact (p.isPrime.mem_or_mem (h1 p hp.1)).resolve_right hjp
  rw [vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro p hp
  have h2 := closure_minimal hsub hcl (hdense hp)
  exact Set.singleton_subset_iff.1 ((PrimeSpectrum.mem_zeroLocus p _).1 h2)

/-- The vanishing ideal of a union is the intersection. -/
theorem vanishingIdeal_sup (C Z : Closeds Y) :
    vanishingIdeal (C ⊔ Z) = vanishingIdeal C ⊓ vanishingIdeal Z := by
  refine le_antisymm (le_inf (vanishingIdeal_antimono le_sup_left)
    (vanishingIdeal_antimono le_sup_right)) (le_support_iff_le_vanishingIdeal.1 (sup_le ?_ ?_))
  · have h := support_antitone (inf_le_left : vanishingIdeal C ⊓ vanishingIdeal Z ≤ _)
    rwa [Stacks.AffineClosedUnion.support_vanishingIdeal] at h
  · have h := support_antitone (inf_le_right : vanishingIdeal C ⊓ vanishingIdeal Z ≤ _)
    rwa [Stacks.AffineClosedUnion.support_vanishingIdeal] at h

/-- **Adding a Cartier component.** If the reduced `C` is an effective Cartier divisor and `Z`
is the closure of `Z \ C`, the reduced ideal of `C ∪ Z` is the product of the reduced ideals. -/
theorem vanishingIdeal_sup_eq_mul (C Z : Closeds Y)
    (hZ : (Z : Set Y) ⊆ closure ((Z : Set Y) \ (C : Set Y)))
    (hC : IsEffectiveCartierDivisor (vanishingIdeal C)) :
    vanishingIdeal (C ⊔ Z) = vanishingIdeal C * vanishingIdeal Z := by
  rw [vanishingIdeal_sup]
  have h := mul_colon_eq_of_isEffectiveCartierDivisor (vanishingIdeal C)
    (vanishingIdeal C ⊓ vanishingIdeal Z) hC inf_le_left
  rw [← h]
  congr 1
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [ideal_colon]
  refine le_antisymm (fun f hf => ?_) fun f hf => ?_
  · refine mem_vanishingIdeal_of_mul_mem Z C hZ U f fun j hj => ?_
    have h1 := Submodule.mem_colon.1 hf j hj
    exact h1.2
  · rw [Submodule.mem_colon]
    intro j hj
    exact ⟨Ideal.mul_mem_left _ f hj, Ideal.mul_mem_right j _ hf⟩

theorem mem_finset_sup {x : Y} (S : Finset (Closeds Y)) :
    x ∈ S.sup id ↔ ∃ C ∈ S, x ∈ C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨fun h => (h : x ∈ (∅ : Set Y)).elim, fun ⟨C, hC, _⟩ => (Finset.notMem_empty C hC).elim⟩
  | insert C S _ ih =>
    rw [Finset.sup_insert, id, ← SetLike.mem_coe, Closeds.coe_sup, Set.mem_union, SetLike.mem_coe,
      SetLike.mem_coe, ih]
    simp

/-- **The reduced union of finitely many irreducible Cartier closed sets, none inside another,
is cut out by the product of their reduced ideals.** -/
theorem vanishingIdeal_finset_sup (S : Finset (Closeds Y))
    (hirr : ∀ C ∈ S, IsIrreducible (C : Set Y))
    (hanti : ∀ C ∈ S, ∀ C' ∈ S, C ≤ C' → C = C')
    (hcar : ∀ C ∈ S, IsEffectiveCartierDivisor (vanishingIdeal C)) :
    vanishingIdeal (S.sup id) = ∏ C ∈ S, vanishingIdeal C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
    exact (Scheme.IdealSheafData.support_eq_bot_iff _).1
      (Stacks.AffineClosedUnion.support_vanishingIdeal ⊥)
  | insert C S hCS ih =>
    rw [Finset.sup_insert, Finset.prod_insert hCS, id,
      ← ih (fun D hD => hirr D (Finset.mem_insert_of_mem hD))
        (fun D hD D' hD' => hanti D (Finset.mem_insert_of_mem hD) D' (Finset.mem_insert_of_mem hD'))
        (fun D hD => hcar D (Finset.mem_insert_of_mem hD))]
    refine vanishingIdeal_sup_eq_mul C (S.sup id) (fun x hx => ?_)
      (hcar C (Finset.mem_insert_self C S))
    obtain ⟨D, hD, hxD⟩ := (mem_finset_sup S).1 hx
    have hne : ((D : Set Y) ∩ (C : Set Y)ᶜ).Nonempty := by
      by_contra hemp
      have hDC : D ≤ C := by
        intro y hy
        by_contra hyC
        exact hemp ⟨y, hy, hyC⟩
      have := hanti D (Finset.mem_insert_of_mem hD) C (Finset.mem_insert_self C S) hDC
      exact hCS (this ▸ hD)
    have h1 := subset_closure_inter_of_isIrreducible (hirr D (Finset.mem_insert_of_mem hD))
      C.isClosed.isOpen_compl hne hxD
    refine closure_mono ?_ h1
    rintro y ⟨hyD, hyC⟩
    exact ⟨(mem_finset_sup S).2 ⟨D, hD, hyD⟩, hyC⟩

end General

/-! ### Curves on the abelian surface -/

section Surface

open LengthBoundProof BasePointsClosedProof KLVanish DegDiv
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta TranslateUnique IncidenceAction KInv

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- A **curve in `X`**: a closed irreducible subset, not everything, with infinitely many
points (the hypotheses of `KL.CurvePrimeDivisor`). -/
def IsCurveIn (C : Closeds X.left) : Prop :=
  IsIrreducible (C : Set X.left) ∧ (C : Set X.left) ≠ Set.univ ∧ (C : Set X.left).Infinite

/-- An effective Cartier divisor on `X` is the zero scheme of a nonzero section of an invertible
sheaf of class `divisorClass`. -/
theorem exists_section_of_isEffectiveCartierDivisor' (J : X.left.IdealSheafData)
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    ∃ (M : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left M) (t : Γ(M, ⊤)),
      t ≠ 0 ∧ zeroScheme X.left M t = J ∧ cls M = divisorClass J := by
  obtain ⟨M, hM, t, ht, hz, hc⟩ := exists_section_of_isEffectiveCartierDivisor J
  exact ⟨M, hM, t, ht, hz, by rw [hc, divisorClass_eq]⟩

variable (hdim : topologicalKrullDim X.left = 2)

include hdim in
/-- The reduced ideal of a curve is the ideal of a prime divisor. -/
theorem exists_primeDivisor (C : Closeds X.left) (hC : IsCurveIn C) :
    ∃ Z : PrimeDivisor X.left, Z.idealSheaf = Scheme.IdealSheafData.vanishingIdeal C := by
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := hdim
  obtain ⟨Z, hZ⟩ := KL.curvePrimeDivisor X hdim' (C : Set X.left) C.isClosed hC.1 hC.2.1 hC.2.2
  refine ⟨Z, ?_⟩
  have := Z.integral
  have hs : Z.idealSheaf.support = C := SetLike.coe_injective hZ
  rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support, radical_eq_of_isReduced]

include hdim in
/-- **A curve with its reduced structure is an effective Cartier divisor** (the local rings of
`X` are factorial). -/
theorem isEffectiveCartierDivisor_vanishingIdeal (C : Closeds X.left) (hC : IsCurveIn C) :
    Stacks.Divisors.IsEffectiveCartierDivisor (Scheme.IdealSheafData.vanishingIdeal C) := by
  obtain ⟨Z, hZ⟩ := exists_primeDivisor hdim C hC
  have hufd : ∀ x : X.left, UniqueFactorizationMonoid (X.left.presheaf.stalk x) := fun x => by
    have := smooth_hom X
    have := isRegularLocalRing_stalk_of_smooth_over_field X.hom x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  rw [← hZ]
  exact PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hufd Z

include hdim in
/-- A curve with its reduced structure is an integral scheme. -/
theorem isIntegral_vanishingIdeal (C : Closeds X.left) (hC : IsCurveIn C) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal C).subscheme := by
  obtain ⟨Z, hZ⟩ := exists_primeDivisor hdim C hC
  rw [← hZ]
  exact Z.integral

include hdim in
/-- A curve contained in a curve is that curve. -/
theorem eq_of_le_of_isCurveIn {C C' : Closeds X.left} (hC : IsCurveIn C) (hC' : IsCurveIn C')
    (h : C ≤ C') : C = C' := by
  obtain ⟨x, hx⟩ := QuasiSober.sober hC.1 C.isClosed
  have hxC : x ∈ (C : Set X.left) := hx.mem
  have hncl : ¬ IsClosed ({x} : Set X.left) := fun hcl =>
    hC.2.2 (by rw [← hx.def, hcl.closure_eq]; exact Set.finite_singleton x)
  have h1 := closure_singleton_eq hdim C'.isClosed hC'.1 hC'.2.1 (h hxC) hncl
  exact SetLike.coe_injective (hx.def.symm.trans h1)

include hdim in
/-- **(i) The reduced section of a curve.** For a curve `C ⊂ X` there are an invertible `N` and
a nonzero section `s` whose zero scheme is `C` with its reduced structure (the ideal sheaf
`vanishingIdeal C`), an integral scheme. -/
theorem exists_reduced_section_of_curve (C : Closeds X.left) (hC : IsCurveIn C) :
    ∃ (N : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left N) (s : Γ(N, ⊤)),
      s ≠ 0 ∧ zeroScheme X.left N s = Scheme.IdealSheafData.vanishingIdeal C ∧
        IsIntegral (zeroScheme X.left N s).subscheme ∧
        cls N = divisorClass (Scheme.IdealSheafData.vanishingIdeal C) := by
  obtain ⟨N, hN, s, hs, hz, hc⟩ := exists_section_of_isEffectiveCartierDivisor' _
    (isEffectiveCartierDivisor_vanishingIdeal hdim C hC)
  refine ⟨N, hN, s, hs, hz, ?_, hc⟩
  rw [hz]
  exact isIntegral_vanishingIdeal hdim C hC

include hdim in
/-- **(ii) The reduced section of a finite union of curves.** For finitely many (distinct)
curves there are an invertible `N` and a nonzero section whose zero scheme is their union with
its reduced structure; `[N]` is the sum of the classes of the curves. -/
theorem exists_reduced_section_of_curves (S : Finset (Closeds X.left))
    (hS : ∀ C ∈ S, IsCurveIn C) :
    ∃ (N : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left N) (s : Γ(N, ⊤)),
      s ≠ 0 ∧ zeroScheme X.left N s = Scheme.IdealSheafData.vanishingIdeal (S.sup id) ∧
        cls N = ∑ C ∈ S, divisorClass (Scheme.IdealSheafData.vanishingIdeal C) := by
  have hcar : ∀ C ∈ S, Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.vanishingIdeal C) := fun C hC =>
    isEffectiveCartierDivisor_vanishingIdeal hdim C (hS C hC)
  have hprod := vanishingIdeal_finset_sup S (fun C hC => (hS C hC).1)
    (fun C hC C' hC' h => eq_of_le_of_isCurveIn hdim (hS C hC) (hS C' hC') h) hcar
  obtain ⟨h1, h2⟩ := divisorClass_prod S (fun C => Scheme.IdealSheafData.vanishingIdeal C) hcar
  obtain ⟨N, hN, s, hs, hz, hc⟩ := exists_section_of_isEffectiveCartierDivisor' _ h1
  exact ⟨N, hN, s, hs, hz.trans hprod.symm, hc.trans h2⟩

/-! ### Translates of a curve -/

/-- The translate `t_a⁻¹ C = C · a⁻¹` of a closed set (`translate X a` is `x ↦ x * a`). -/
noncomputable def translateCloseds (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (C : Closeds X.left) :
    Closeds X.left :=
  C.preimage (translate X a).left.continuous

omit [IsAbelianVariety ℂ X] in
theorem mem_translateCloseds {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {C : Closeds X.left}
    {x : X.left} : x ∈ translateCloseds a C ↔ (translate X a).left x ∈ C := Iff.rfl

omit [IsAbelianVariety ℂ X] in
/-- `t_{b a} = t_a ∘ t_b` on points. -/
theorem translate_mul_apply (b a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (x : X.left) :
    (translate X (b * a)).left x = (translate X a).left ((translate X b).left x) := by
  rw [← KL.translate_comp_translate, Over.comp_left]
  rfl

omit [IsAbelianVariety ℂ X] in
/-- A translate of a curve is a curve. -/
theorem isCurveIn_translateCloseds (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) {C : Closeds X.left}
    (hC : IsCurveIn C) : IsCurveIn (translateCloseds a C) := by
  let e := (translate X a).left.homeomorph
  have he : ∀ x, e x = (translate X a).left x := fun _ => rfl
  have hpre : ((translateCloseds a C : Closeds X.left) : Set X.left) = e ⁻¹' (C : Set X.left) :=
    rfl
  rw [IsCurveIn, hpre]
  obtain ⟨y, hy⟩ := hC.1.nonempty
  refine ⟨⟨⟨e.symm y, by simpa using hy⟩, hC.1.2.preimage e.isOpenEmbedding⟩, fun h => ?_, ?_⟩
  · exact hC.2.1 (Set.eq_univ_of_forall fun y => by
      have : e.symm y ∈ e ⁻¹' (C : Set X.left) := h ▸ Set.mem_univ _
      simpa using this)
  · exact hC.2.2.preimage fun y _ => e.surjective y

omit [IsAbelianVariety ℂ X] in
/-- The reduced ideal of a translate is the inverse image of the reduced ideal. -/
theorem vanishingIdeal_translateCloseds (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (C : Closeds X.left) :
    Scheme.IdealSheafData.vanishingIdeal (translateCloseds a C) =
      (Scheme.IdealSheafData.vanishingIdeal C).comap (translate X a).left := by
  have := isReduced_comap_translate (Scheme.IdealSheafData.vanishingIdeal C) a
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal C).comap (translate X a).left).support =
      (Scheme.IdealSheafData.vanishingIdeal (translateCloseds a C)).support := by
    rw [Scheme.IdealSheafData.support_comap, Stacks.AffineClosedUnion.support_vanishingIdeal,
      Stacks.AffineClosedUnion.support_vanishingIdeal]
    rfl
  exact le_antisymm (le_of_support_le _ _ hsupp.le) (le_of_support_le _ _ hsupp.ge)

include hdim in
/-- **Translates are algebraically equivalent**: the class of a translate of a curve differs
from the class of the curve by an element of `Pic⁰` (`KLVanish.phi_mem_picZero`). -/
theorem divisorClass_translateCloseds_sub_mem (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (C : Closeds X.left) (hC : IsCurveIn C) :
    divisorClass (Scheme.IdealSheafData.vanishingIdeal (translateCloseds a C)) -
      divisorClass (Scheme.IdealSheafData.vanishingIdeal C) ∈ Faltings.picZero ℂ X := by
  have : IsIntegral X.left := inferInstance
  obtain ⟨N, hN, s, hs, hz, -, hc⟩ := exists_reduced_section_of_curve hdim C hC
  have hM : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X a).left).obj N) := isInvertible_pullbackObj _ N
  have hZ : zeroScheme X.left ((Scheme.Modules.pullback (translate X a).left).obj N)
      (pullbackGlobalSections (translate X a).left N s) =
      Scheme.IdealSheafData.vanishingIdeal (translateCloseds a C) := by
    rw [vanishingIdeal_translateCloseds, ← hz]
    exact Stacks.Divisors.zeroScheme_pullback (translate X a).left N s
  have hne : pullbackGlobalSections (translate X a).left N s ≠ 0 :=
    Stacks.ChernCap42.pullbackGlobalSections_ne_zero_of_isIso N s hs (translate X a).left
  have hcar : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme X.left
        ((Scheme.Modules.pullback (translate X a).left).obj N)
        (pullbackGlobalSections (translate X a).left N s)) :=
    Koszul.isEffectiveCartierDivisor_zeroScheme
      ((Scheme.Modules.pullback (translate X a).left).obj N) _ hne
  have hcM := cls_eq_divisorClass ((Scheme.Modules.pullback (translate X a).left).obj N) _ hne _ hZ
  have hphi := phi_mem_picZero N a
  rw [phi_eq] at hphi
  rw [← hcM, ← hc, ← schemePullbackClass_cls (translate X a).left N]
  exact hphi

/-- The finitely many translates of `C` by the points of a finite subgroup `H`. -/
noncomputable def translates (H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) [Finite H]
    (C : Closeds X.left) : Finset (Closeds X.left) :=
  (Set.finite_range fun a : H => translateCloseds (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) C).toFinset

omit [IsAbelianVariety ℂ X] in
theorem mem_translates {H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)} [Finite H]
    {C D : Closeds X.left} : D ∈ translates H C ↔ ∃ a ∈ H, translateCloseds a C = D := by
  rw [translates, Set.Finite.mem_toFinset, Set.mem_range]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, a.2, ha⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

omit [IsAbelianVariety ℂ X] in
/-- There is at least one translate. -/
theorem card_translates_pos (H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) [Finite H]
    (C : Closeds X.left) : 0 < (translates H C).card :=
  Finset.card_pos.2 ⟨_, mem_translates.2 ⟨1, H.one_mem, rfl⟩⟩

omit [IsAbelianVariety ℂ X] in
/-- There are at most `|H|` translates. -/
theorem card_translates_le (H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) [Finite H]
    (C : Closeds X.left) : (translates H C).card ≤ Nat.card H := by
  rw [translates, ← Set.ncard_eq_toFinset_card _ (Set.finite_range _), ← Set.image_univ,
    ← Set.ncard_univ]
  exact Set.ncard_image_le Set.finite_univ

/-- The union `H · C` of the translates of `C` by a finite subgroup `H`, a closed set. -/
noncomputable def orbitCloseds (H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) [Finite H]
    (C : Closeds X.left) : Closeds X.left :=
  (translates H C).sup id

omit [IsAbelianVariety ℂ X] in
theorem mem_orbitCloseds {H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)} [Finite H]
    {C : Closeds X.left} {x : X.left} :
    x ∈ orbitCloseds H C ↔ ∃ a ∈ H, (translate X a).left x ∈ C := by
  rw [orbitCloseds, mem_finset_sup]
  constructor
  · rintro ⟨D, hD, hx⟩
    obtain ⟨a, ha, rfl⟩ := mem_translates.1 hD
    exact ⟨a, ha, hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨_, mem_translates.2 ⟨a, ha, rfl⟩, hx⟩

omit [IsAbelianVariety ℂ X] in
/-- `H · C` is invariant under the translations by `H`. -/
theorem translateCloseds_orbitCloseds {H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)} [Finite H]
    (C : Closeds X.left) {b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hb : b ∈ H) :
    translateCloseds b (orbitCloseds H C) = orbitCloseds H C := by
  ext x
  change (translate X b).left x ∈ orbitCloseds H C ↔ x ∈ orbitCloseds H C
  rw [mem_orbitCloseds, mem_orbitCloseds]
  constructor
  · rintro ⟨a, ha, hx⟩
    exact ⟨b * a, H.mul_mem hb ha, by rw [translate_mul_apply]; exact hx⟩
  · rintro ⟨a, ha, hx⟩
    refine ⟨b⁻¹ * a, H.mul_mem (H.inv_mem hb) ha, ?_⟩
    rw [← translate_mul_apply, mul_inv_cancel_left]
    exact hx

omit [IsAbelianVariety ℂ X] in
/-- The reduced ideal of `H · C` is invariant, as an ideal sheaf, under the translations by
`H`. -/
theorem comap_vanishingIdeal_orbitCloseds {H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)}
    [Finite H] (C : Closeds X.left) {b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hb : b ∈ H) :
    (Scheme.IdealSheafData.vanishingIdeal (orbitCloseds H C)).comap (translate X b).left =
      Scheme.IdealSheafData.vanishingIdeal (orbitCloseds H C) := by
  rw [← vanishingIdeal_translateCloseds, translateCloseds_orbitCloseds C hb]

include hdim in
/-- **(iii) The invariant reduced section of `H · C`.** `H` a finite subgroup of `X(ℂ)`, `C` a
curve. There are an invertible `N` and a nonzero section `s` whose zero scheme is `H · C` with
its reduced structure; it is invariant, as an ideal sheaf, under translation by every element of
`H`; and `[N] ≡ m [𝒪(C)]` modulo `Pic⁰`, `m` the number of distinct translates of `C` by `H`. -/
theorem exists_invariant_reduced_section (H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
    [Finite H] (C : Closeds X.left) (hC : IsCurveIn C) :
    ∃ (N : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left N) (s : Γ(N, ⊤)),
      s ≠ 0 ∧
      zeroScheme X.left N s = Scheme.IdealSheafData.vanishingIdeal (orbitCloseds H C) ∧
      (∀ a ∈ H, (zeroScheme X.left N s).comap (translate X a).left = zeroScheme X.left N s) ∧
      cls N - ((translates H C).card : ℤ) •
        divisorClass (Scheme.IdealSheafData.vanishingIdeal C) ∈ Faltings.picZero ℂ X := by
  have hS : ∀ D ∈ translates H C, IsCurveIn D := by
    intro D hD
    obtain ⟨a, -, rfl⟩ := mem_translates.1 hD
    exact isCurveIn_translateCloseds a hC
  obtain ⟨N, hN, s, hs, hz, hc⟩ := exists_reduced_section_of_curves hdim (translates H C) hS
  refine ⟨N, hN, s, hs, hz, fun a ha => ?_, ?_⟩
  · rw [hz]
    exact comap_vanishingIdeal_orbitCloseds C ha
  · have hsum : ∑ D ∈ translates H C,
        (divisorClass (Scheme.IdealSheafData.vanishingIdeal D) -
          divisorClass (Scheme.IdealSheafData.vanishingIdeal C)) ∈ Faltings.picZero ℂ X := by
      refine sum_mem fun D hD => ?_
      obtain ⟨a, -, rfl⟩ := mem_translates.1 hD
      exact divisorClass_translateCloseds_sub_mem hdim a C hC
    rwa [Finset.sum_sub_distrib, Finset.sum_const, ← hc, ← natCast_zsmul] at hsum

include hdim in
/-- **(iii), class number.** If `[𝒪(C)] ≡ k₁ [L]` modulo `Pic⁰`, the section of
`exists_invariant_reduced_section` lives in an `N` with `[N] ≡ m k₁ [L]` modulo `Pic⁰`: the
hypothesis shape of `KInv.KLInvariantDivisible`. -/
theorem exists_invariant_reduced_section_of_cls (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
    [Finite H] (C : Closeds X.left) (hC : IsCurveIn C) (k₁ : ℤ)
    (hk : divisorClass (Scheme.IdealSheafData.vanishingIdeal C) - k₁ • cls L ∈
      Faltings.picZero ℂ X) :
    ∃ (N : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left N) (s : Γ(N, ⊤)),
      s ≠ 0 ∧
      zeroScheme X.left N s = Scheme.IdealSheafData.vanishingIdeal (orbitCloseds H C) ∧
      (∀ a ∈ H, (zeroScheme X.left N s).comap (translate X a).left = zeroScheme X.left N s) ∧
      cls N - (((translates H C).card : ℤ) * k₁) • cls L ∈ Faltings.picZero ℂ X := by
  obtain ⟨N, hN, s, hs, hz, hinv, hc⟩ := exists_invariant_reduced_section hdim H C hC
  refine ⟨N, hN, s, hs, hz, hinv, ?_⟩
  have h2 := add_mem hc (zsmul_mem hk ((translates H C).card : ℤ))
  have e : cls N - ((translates H C).card : ℤ) •
        divisorClass (Scheme.IdealSheafData.vanishingIdeal C) +
      ((translates H C).card : ℤ) •
        (divisorClass (Scheme.IdealSheafData.vanishingIdeal C) - k₁ • cls L) =
      cls N - (((translates H C).card : ℤ) * k₁) • cls L := by
    rw [smul_sub, mul_smul]; abel
  rwa [e] at h2

include hdim in
/-- **The count D3 uses.** If divisors invariant under `K(L)` have class divisible by `n`
(`KInv.klInvariantDivisible'`) and `[𝒪(C)] ≡ k₁ [L]` modulo `Pic⁰`, then `n` divides
`m k₁`, `m` the number of distinct translates of `C` by `K(L)`. -/
theorem dvd_card_translates_mul (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (n : ℕ) (hK : KLInvariantDivisible X L n) [Finite (klSubgroup X L)]
    (C : Closeds X.left) (hC : IsCurveIn C) (k₁ : ℤ)
    (hk : divisorClass (Scheme.IdealSheafData.vanishingIdeal C) - k₁ • cls L ∈
      Faltings.picZero ℂ X) :
    (n : ℤ) ∣ ((translates (klSubgroup X L) C).card : ℤ) * k₁ := by
  obtain ⟨N, hN, s, hs, -, hinv, hc⟩ :=
    exists_invariant_reduced_section_of_cls hdim L (klSubgroup X L) C hC k₁ hk
  exact hK N _ hc s hs hinv

end Surface

end AbelianPetri.Spectral.ReducedCurveSection
