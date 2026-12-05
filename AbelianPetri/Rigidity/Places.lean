/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import AbelianPetri.Rigidity.Local

/-!
# Places of a function field of one variable

`k' ⊆ k` fields of characteristic `0`, `k` algebraically closed, `Ω[k⁄k']` a finite `k`-module;
`M` a field over `k`.

## What is proved

* `IsPlace k' k M R` — the predicate "the domain `R`, a `k`-algebra with a map to `M`, is a
  discrete valuation ring with fraction field `M`, residue field `k`, and `Ω[R⁄k']` is a finite
  `R`-module".
* `exists_place` (F4) — if `t : M` is transcendental over `k` and `M` is finite over `k⟮t⟯`, there
  is a place `R` of `M` (in the universe of `M`) and a non-unit `r : R` with image `t` in `M`.
  It is the localization of the integral closure of `k[t]` in `M` at a maximal ideal over `(t)`.

## What is not proved

That every discrete valuation ring of `M` containing `k` is a place in this sense (it is true:
such a ring is a localization of the integral closure of `k[l]` or `k[1/l]`). It is not needed:
the theorem of `NoForm.lean` only uses the places produced by `exists_place`.
-/

open KaehlerDifferential Polynomial IntermediateField

namespace AbelianPetri.Rigidity

universe u

/-- `R` is a place of the field `M` over `k`, relative to the subfield `k'`: a discrete valuation
ring with fraction field `M`, with residue field `k` (every element is congruent to a constant
modulo the non-units), whose module of differentials over `k'` is finite. -/
structure IsPlace (k' k M R : Type*) [Field k'] [Field k] [Field M] [CommRing R] [IsDomain R]
    [Algebra k' R] [Algebra k R] [Algebra R M] : Prop where
  isDiscreteValuationRing : IsDiscreteValuationRing R
  isFractionRing : IsFractionRing R M
  residue : ∀ x : R, ∃ c : k, ¬ IsUnit (x - algebraMap k R c)
  finite : Module.Finite R Ω[R⁄k']

section

variable (k' : Type*) {k : Type*} {M : Type u} [Field k'] [Field k] [Field M] [Algebra k' k]
  [Algebra k' M] [Algebra k M] [IsScalarTower k' k M] [CharZero k] [IsAlgClosed k]

/-- **F4.** A place of `M` at which a given transcendental element `t` vanishes. -/
theorem exists_place [Module.Finite k Ω[k⁄k']] (t : M) (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ M] :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k' R) (_ : Algebra k R)
      (_ : Algebra R M) (_ : IsScalarTower k' k R) (_ : IsScalarTower k' R M)
      (_ : IsScalarTower k R M), IsPlace k' k M R ∧ ∃ r : R, algebraMap R M r = t ∧ ¬ IsUnit r := by
  classical
  let : Algebra k[X] M := (Polynomial.aeval t).toRingHom.toAlgebra
  have halg : ∀ p : k[X], algebraMap k[X] M p = Polynomial.aeval t p := fun _ ↦ rfl
  have hinj : Function.Injective (algebraMap k[X] M) := transcendental_iff_injective.mp ht
  have : IsScalarTower k k[X] M := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [halg, Polynomial.algebraMap_eq, Polynomial.aeval_C]
  have : IsScalarTower k' k[X] M := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k' k M, IsScalarTower.algebraMap_apply k' k k[X],
      ← IsScalarTower.algebraMap_apply k k[X] M]
  have : FaithfulSMul k[X] M := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let : Algebra (FractionRing k[X]) M := FractionRing.liftAlgebra _ _
  have : FiniteDimensional (FractionRing k[X]) M := by
    obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite k⟮t⟯ M)
    have key : ∀ x ∈ Submodule.span k⟮t⟯ (s : Set M),
        x ∈ Submodule.span (FractionRing k[X]) (s : Set M) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul a y _ hy =>
        obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff k (a : M)).mp a.2
        have : a • y = (algebraMap k[X] (FractionRing k[X]) r /
            algebraMap k[X] (FractionRing k[X]) q) • y := by
          rw [Algebra.smul_def, Algebra.smul_def, map_div₀,
            ← IsScalarTower.algebraMap_apply k[X] (FractionRing k[X]) M,
            ← IsScalarTower.algebraMap_apply k[X] (FractionRing k[X]) M, halg, halg, ← hrq]
          rfl
        rw [this]
        exact Submodule.smul_mem _ _ hy
    exact ⟨⟨s, top_unique fun x _ ↦ key x (hs ▸ Submodule.mem_top)⟩⟩
  have : CharZero (FractionRing k[X]) :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k (FractionRing k[X]))
  let B := integralClosure k[X] M
  have : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] (FractionRing k[X]) M
  have hBM : IsFractionRing B M :=
    integralClosure.isFractionRing_of_finite_extension (FractionRing k[X]) M
  have : Module.Finite k[X] B := IsIntegralClosure.finite k[X] (FractionRing k[X]) M B
  have hBinj : Function.Injective (algebraMap k[X] B) := fun p q h ↦ hinj (congrArg Subtype.val h)
  have hmax : (Ideal.span {(Polynomial.X : k[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B)
    (Ideal.span {(Polynomial.X : k[X])})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hBinj]; exact bot_le)
  have hXQ : algebraMap k[X] B Polynomial.X ∈ Q := by
    have : (Polynomial.X : k[X]) ∈ Q.under k[X] := hQP ▸ Ideal.mem_span_singleton_self _
    exact this
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    exact Polynomial.X_ne_zero (hBinj (by rw [map_zero]; exact hXQ))
  -- the residue field of `B` at `Q` is `k`
  have hresB : ∀ b : B, ∃ c : k, b - algebraMap k B c ∈ Q := by
    let : Field (B ⧸ Q) := Ideal.Quotient.field Q
    have hcomp : (algebraMap k (B ⧸ Q)).comp (Polynomial.evalRingHom 0) =
        (Ideal.Quotient.mk Q).comp (algebraMap k[X] B) := by
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] B]
        rfl
      · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hXQ).symm
    have : Algebra.IsIntegral k (B ⧸ Q) := ⟨fun z ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨p, hp, hpb⟩ := integralClosure.isIntegral b
      refine ⟨p.map (Polynomial.evalRingHom 0), hp.map _, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpb, map_zero]⟩
    intro b
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
      (K := B ⧸ Q)).2 (Ideal.Quotient.mk Q b)
    refine ⟨c, Ideal.Quotient.eq.mp ?_⟩
    rw [← hc]; rfl
  have hQprime : Q.IsPrime := hQ.isPrime
  let R := Localization.AtPrime Q
  let : Algebra R M := (IsLocalization.lift (M := Q.primeCompl) (S := R) (g := algebraMap B M)
    (fun y ↦ IsUnit.mk0 _ fun h ↦ y.2 (by
      have : (y : B) = 0 := (FaithfulSMul.algebraMap_injective B M) (by rw [h, map_zero])
      rw [this]; exact zero_mem Q))).toAlgebra
  have : IsScalarTower B R M := IsScalarTower.of_algebraMap_eq fun b ↦
    (IsLocalization.lift_eq _ b).symm
  have : IsScalarTower k R M := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k B R, ← IsScalarTower.algebraMap_apply B R M,
      ← IsScalarTower.algebraMap_apply k B M]
  have : IsScalarTower k' R M := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k' B R, ← IsScalarTower.algebraMap_apply B R M,
      ← IsScalarTower.algebraMap_apply k' B M]
  have : IsFractionRing R M :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl R M
  have hRinj : Function.Injective (algebraMap R M) := IsFractionRing.injective R M
  have : IsScalarTower k' k R := IsScalarTower.of_algebraMap_eq fun c ↦ hRinj (by
    rw [← IsScalarTower.algebraMap_apply k R M, ← IsScalarTower.algebraMap_apply k' R M,
      ← IsScalarTower.algebraMap_apply k' k M])
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨?_, inferInstance, ?_, ?_⟩,
    algebraMap B R (algebraMap k[X] B Polynomial.X), ?_, ?_⟩
  · exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hQ0 R
  · intro x
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
    obtain ⟨c₁, hc₁⟩ := hresB b
    obtain ⟨c₂, hc₂⟩ := hresB s
    have hc₂0 : c₂ ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero] at hc₂
      exact s.2 hc₂
    refine ⟨c₁ / c₂, ?_⟩
    have hmem : b - algebraMap k B (c₁ / c₂) * s ∈ Q := by
      have : b - algebraMap k B (c₁ / c₂) * s = (b - algebraMap k B c₁) -
          algebraMap k B (c₁ / c₂) * (s - algebraMap k B c₂) := by
        rw [mul_sub, ← map_mul, div_mul_cancel₀ _ hc₂0]; ring
      rw [this]
      exact Q.sub_mem hc₁ (Q.mul_mem_left _ hc₂)
    have heq : IsLocalization.mk' R b s - algebraMap k R (c₁ / c₂) =
        IsLocalization.mk' R (b - algebraMap k B (c₁ / c₂) * s) s := by
      rw [IsLocalization.eq_mk'_iff_mul_eq, sub_mul, IsLocalization.mk'_spec, map_sub, map_mul,
        ← IsScalarTower.algebraMap_apply k B R]
    rw [heq, IsLocalization.AtPrime.isUnit_mk'_iff R Q]
    exact fun h ↦ h hmem
  · have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance
      inferInstance
    have : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k B R
    exact Module.Finite.of_exact (KaehlerDifferential.exact_mapBaseChange_map k' k R)
      (KaehlerDifferential.map_surjective k' k R)
  · rw [← IsScalarTower.algebraMap_apply B R M, ← IsScalarTower.algebraMap_apply k[X] B M, halg,
      Polynomial.aeval_X]
  · rw [IsLocalization.AtPrime.isUnit_to_map_iff R Q]
    exact fun h ↦ h hXQ

end

end AbelianPetri.Rigidity
