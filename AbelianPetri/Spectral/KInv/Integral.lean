/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.KInv.Multiplication
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Difference

/-!
# Under `NS(X) = ℤ[L]`, every member of `|L|` is an integral curve

`X` an abelian surface over `ℂ`, `L` ample with `Pic X = ℤ [L] + Pic⁰ X` (`hdim`, `hamp`, `hNS`).

## Proved here

* `infinite_of_isIrreducible`: in a Jacobson space, a closed irreducible set with two distinct
  points is infinite.
* `exists_section_of_isEffectiveCartierDivisor`: an effective Cartier divisor `J` on `X` is the
  zero scheme of a nonzero section of an invertible sheaf with class `[𝒪(J)]`.
* `pos_of_section`: an invertible sheaf with a nonzero section vanishing somewhere has class
  `j [L]` modulo `Pic⁰` with `j ≥ 1`.
* `isIntegral_zeroScheme` (**`MembersIntegral` of `Assembly.lean`**): the zero scheme `D` of every
  nonzero section of `L` is integral. `D` is a curve (`dim D = 1`), so its support contains an
  infinite closed irreducible `C`; `C` with its reduced structure is a prime divisor, an
  effective Cartier divisor because the local rings of `X` are factorial; `C ⊂ D` gives
  `D = C + E` with `E` an effective Cartier divisor (Stacks 02ON); the class numbers satisfy
  `k_C + k_E = 1`, `k_C ≥ 1`, `k_E ≥ 0`, so `k_E = 0`, `E` is empty and `D = C`.

## Not proved here

* Nothing about members of `|L ⊗ P|` for `P ∈ Pic⁰` other than through the same statement applied
  to `L ⊗ P` (which is again ample with the same `hNS`); smoothness of `D` is not claimed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.KInv

/-- In a Jacobson space, a closed irreducible set with two distinct points is infinite. -/
theorem infinite_of_isIrreducible {T : Type*} [TopologicalSpace T] [JacobsonSpace T] {C : Set T}
    (hc : IsClosed C) (hi : IsIrreducible C) {x y : T} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) : C.Infinite := by
  intro hfin
  have hSfin : (C ∩ closedPoints T).Finite := hfin.subset Set.inter_subset_left
  have hScl : IsClosed (C ∩ closedPoints T) := by
    rw [← Set.biUnion_of_singleton (C ∩ closedPoints T)]
    exact hSfin.isClosed_biUnion fun z hz => hz.2
  have hS : C ∩ closedPoints T = C := by
    have h := JacobsonSpace.closure_inter_closedPoints hc
    rwa [hScl.closure_eq] at h
  have hpt : ∀ z ∈ C, IsClosed ({z} : Set T) := fun z hz =>
    ((Set.ext_iff.1 hS z).2 hz).2
  have hrest : IsClosed (C \ {x}) := by
    rw [← Set.biUnion_of_singleton (C \ {x})]
    exact (hfin.subset Set.sdiff_subset).isClosed_biUnion fun z hz => hpt z hz.1
  have hcov : C ⊆ {x} ∪ C \ {x} := fun z hz => by
    by_cases h : z = x
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hi.isPreirreducible) {x} (C \ {x})
    (hpt x hx) hrest hcov with h | h
  · exact hxy (h hy).symm
  · exact (h hx).2 rfl

section

open LengthBoundProof BasePointsClosedProof KLVanish DegDiv ExceptionalCurveContraction
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta TranslateUnique

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- An effective Cartier divisor on `X` is the zero scheme of a nonzero section of an invertible
sheaf, of class `[𝒪(J)]`. -/
theorem exists_section_of_isEffectiveCartierDivisor (J : X.left.IdealSheafData)
    [hJ : Stacks.Divisors.IsEffectiveCartierDivisor J] :
    ∃ (M : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left M) (t : Γ(M, ⊤)),
      t ≠ 0 ∧ zeroScheme X.left M t = J ∧ cls M = Stacks.Divisors.picardClass J := by
  have : IsIntegral X.left := inferInstance
  obtain ⟨M, hM, t, hz, hc⟩ : ∃ (M : X.left.Modules)
      (_ : Stacks.Ample.IsInvertibleModule X.left M) (t : Γ(M, ⊤)),
      Stacks.RegularSectionSequence.zeroScheme X.left M t = J ∧
        cls M = Stacks.Divisors.picardClass J :=
    ⟨Stacks.Divisors.invertibleSheaf' J, inferInstance,
      (Stacks.Divisors.canonicalSection' J).eval (Opposite.op ⊤),
      Stacks.Divisors.zeroScheme_canonicalSection J, rfl⟩
  refine ⟨M, hM, t, fun h0 => ?_, hz, hc⟩
  rw [h0, zeroScheme_zero] at hz
  exact AlgebraicGeometry.ne_bot_of_isEffectiveCartierDivisor hJ hz.symm

variable (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- An invertible sheaf with a nonzero section that vanishes somewhere has class `j [L]` modulo
`Pic⁰` with `j ≥ 1`. -/
theorem pos_of_section (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]
    (t : Γ(N, ⊤)) (ht : t ≠ 0) (j : ℤ) (h : cls N - j • cls L ∈ Faltings.picZero ℂ X)
    (hne : ((zeroScheme X.left N t).support : Set X.left).Nonempty) : 0 < j := by
  have hχ := PicZeroFamily.chi_pos hdim L hamp
  have hpos := KL.β_cls_pos_of_section hdim L hamp N t ht hne
  have hL : cls L - (1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [one_zsmul, sub_self]; exact zero_mem _
  rw [β_cls_of_cls hdim L hamp hNS L N 1 j hL h] at hpos
  nlinarith

variable (hdim2 : topologicalKrullDim X.left = 2)

include hdim2 hamp hNS in
/-- **Every member of `|L|` is integral** when `Pic X = ℤ [L] + Pic⁰ X`. -/
theorem isIntegral_zeroScheme (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    IsIntegral (zeroScheme X.left L s).subscheme := by
  have hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := hdim2
  have hint : IsIntegral X.left := inferInstance
  have hDc : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme X.left L s) :=
    Koszul.isEffectiveCartierDivisor_zeroScheme L s hs
  have hL1 : cls L - (1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [one_zsmul, sub_self]; exact zero_mem _
  -- the zero scheme is not empty
  have hne : ((zeroScheme X.left L s).support : Set X.left).Nonempty := by
    by_contra hemp
    have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top L s
    obtain ⟨e⟩ := nonempty_unit_iso_of_supportSet_zeroScheme_eq_empty L
      (Stacks.SheafOfModules.sectionsOfTop L s) (by rw [hev]; exact hs)
      (by rw [hev]; exact Set.not_nonempty_iff_eq_empty.1 hemp)
    have hχ := PicZeroFamily.chi_pos hdim L hamp
    rw [← chi_congr X e, chiStructureZero X hdim2 L hamp] at hχ
    exact lt_irrefl _ hχ
  have hDne : Nonempty (zeroScheme X.left L s).subscheme := by
    obtain ⟨x, hx⟩ := hne
    rw [← Scheme.IdealSheafData.range_subschemeι] at hx
    obtain ⟨y, -⟩ := hx
    exact ⟨y⟩
  -- an infinite closed irreducible subset of the support
  have hdimD := dim_zeroScheme hdim2 L s hs
  obtain ⟨A0, A1, hA⟩ := Order.one_le_krullDim_iff.1 (le_of_eq hdimD.symm)
  obtain ⟨x0, hx0⟩ := A0.isIrreducible.nonempty
  obtain ⟨x1, hx1, hx10⟩ : ∃ x1 ∈ (A1 : Set (zeroScheme X.left L s).subscheme),
      x1 ∉ (A0 : Set (zeroScheme X.left L s).subscheme) := by
    by_contra hall
    push Not at hall
    exact hA.not_ge (SetLike.coe_subset_coe.1 hall)
  have hx01 : x0 ≠ x1 := fun h => hx10 (h ▸ hx0)
  have hx0' : x0 ∈ (A1 : Set (zeroScheme X.left L s).subscheme) :=
    (SetLike.coe_subset_coe.2 hA.le) hx0
  have hemb := (zeroScheme X.left L s).subschemeι.isClosedEmbedding
  have hCc : IsClosed ((zeroScheme X.left L s).subschemeι ''
      (A1 : Set (zeroScheme X.left L s).subscheme)) :=
    hemb.isClosedMap _ A1.isClosed
  have hCi : IsIrreducible ((zeroScheme X.left L s).subschemeι ''
      (A1 : Set (zeroScheme X.left L s).subscheme)) :=
    A1.isIrreducible.image _ (zeroScheme X.left L s).subschemeι.continuous.continuousOn
  have hCsub : (zeroScheme X.left L s).subschemeι ''
      (A1 : Set (zeroScheme X.left L s).subscheme) ⊆
      ((zeroScheme X.left L s).support : Set X.left) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.image_subset_range _ _
  have hCne : (zeroScheme X.left L s).subschemeι ''
      (A1 : Set (zeroScheme X.left L s).subscheme) ≠ Set.univ := fun h =>
    support_zeroScheme_ne_univ L s hs (Set.eq_univ_of_univ_subset (h ▸ hCsub))
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hCinf := infinite_of_isIrreducible hCc hCi (Set.mem_image_of_mem _ hx0')
    (Set.mem_image_of_mem _ hx1) (fun h => hx01 (hemb.injective h))
  -- the prime divisor
  obtain ⟨Z, hZ⟩ := KL.curvePrimeDivisor X hdim _ hCc hCi hCne hCinf
  have hufd : ∀ x : X.left, UniqueFactorizationMonoid (X.left.presheaf.stalk x) := fun x => by
    have := smooth_hom X
    have := isRegularLocalRing_stalk_of_smooth_over_field X.hom x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  have hZc : Stacks.Divisors.IsEffectiveCartierDivisor Z.idealSheaf :=
    PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hufd Z
  have hZint : IsIntegral Z.idealSheaf.subscheme := Z.integral
  have hle : zeroScheme X.left L s ≤ Z.idealSheaf := by
    refine le_of_support_le _ _ (SetLike.coe_subset_coe.1 ?_)
    have hZ' : (Z.idealSheaf.support : Set X.left) = _ := hZ
    rw [hZ']
    exact hCsub
  obtain ⟨E, hE, hDE⟩ := exists_isEffectiveCartierDivisor_mul_eq_of_le Z.idealSheaf
    (zeroScheme X.left L s) hZc hDc hle
  -- classes
  obtain ⟨M₁, hM₁, t₁, ht₁, hz₁, hc₁⟩ := exists_section_of_isEffectiveCartierDivisor Z.idealSheaf
  obtain ⟨M₂, hM₂, t₂, ht₂, hz₂, hc₂⟩ := exists_section_of_isEffectiveCartierDivisor E
  have key : ∀ (I J : X.left.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor I]
      [Stacks.Divisors.IsEffectiveCartierDivisor J], I = J →
      Stacks.Divisors.picardClass I = Stacks.Divisors.picardClass J := by
    intro I J _ _ hIJ
    subst hIJ
    rfl
  have hcls : cls L = cls M₁ + cls M₂ := by
    rw [← KernelsDet.picardClass_zeroScheme L s hs,
      key (Stacks.RegularSectionSequence.zeroScheme X.left L s) (Z.idealSheaf * E) hDE,
      Stacks.Divisors.picardClass_mul, hc₁, hc₂]
  obtain ⟨k₁, hk₁⟩ := hNS (cls M₁)
  obtain ⟨k₂, hk₂⟩ := hNS (cls M₂)
  have hsum : k₁ + k₂ = 1 := by
    have hmem : (k₁ + k₂ - 1) • cls L ∈ Faltings.picZero ℂ X := by
      have h := sub_mem hL1 (add_mem hk₁ hk₂)
      have e : cls L - (1 : ℤ) • cls L - (cls M₁ - k₁ • cls L + (cls M₂ - k₂ • cls L)) =
          (k₁ + k₂ - 1) • cls L := by
        rw [sub_smul, add_smul, hcls]; abel
      rwa [e] at h
    have := eq_zero_of_zsmul_cls_mem hdim L hamp hNS _ hmem
    omega
  have hZne : ((zeroScheme X.left M₁ t₁).support : Set X.left).Nonempty := by
    rw [hz₁]
    change Z.support.Nonempty
    rw [hZ]
    exact ⟨_, Set.mem_image_of_mem _ hx1⟩
  have hk₁pos := pos_of_section hdim L hamp hNS M₁ t₁ ht₁ k₁ hk₁ hZne
  have hk₂nn := nonneg_of_section hdim L hamp hNS M₂ t₂ ht₂ k₂ hk₂
  have hEtop : E = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    by_contra hEs
    have hEne : ((zeroScheme X.left M₂ t₂).support : Set X.left).Nonempty := by
      rw [hz₂]
      by_contra hemp
      exact hEs (SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.1 hemp))
    have := pos_of_section hdim L hamp hNS M₂ t₂ ht₂ k₂ hk₂ hEne
    omega
  rw [hEtop, Scheme.IdealSheafData.mul_top] at hDE
  rw [hDE]
  exact hZint

end

end AbelianPetri.Spectral.KInv
