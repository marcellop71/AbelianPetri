/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Differentials of a field extension in characteristic zero: a transcendence basis gives a basis

## What is proved

* `exists_basis_of_isTranscendenceBasis` (F1) — `L/K` fields of characteristic `0`, `v : ι → L` a
  transcendence basis: there is an `L`-basis `b` of `Ω[L⁄K]` with `b i = d (v i)`. (Polynomial
  ring, then `L` is formally étale over it: localization followed by a separable algebraic
  extension; Kähler differentials base-change along formally étale maps.)
* `exists_eq_smul_D_of_isTranscendenceBasis` — if `![τ]` is a transcendence basis of `k/k'`, every
  `d c` is a multiple of `d τ` in `Ω[k⁄k']`.
* `exists_basis_D_D` — if moreover `l : M` is transcendental over `k` and `M` is algebraic over
  `k⟮l⟯`, then `Ω[M⁄k']` has a basis `(d l, d τ)` indexed by `Fin 2`.
-/

open KaehlerDifferential IntermediateField

namespace AbelianPetri.Rigidity

section F1

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]

/-- **F1.** In characteristic `0`, the differentials of a transcendence basis of `L/K` form a
basis of `Ω[L⁄K]`. -/
theorem exists_basis_of_isTranscendenceBasis {v : ι → L} (hv : IsTranscendenceBasis K v) :
    ∃ b : Module.Basis ι L Ω[L⁄K], ∀ i, b i = D K L (v i) := by
  classical
  let A := MvPolynomial ι K
  let : Algebra A L := (MvPolynomial.aeval v).toRingHom.toAlgebra
  have halg : ∀ p : A, algebraMap A L p = MvPolynomial.aeval v p := fun _ ↦ rfl
  have : IsScalarTower K A L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [halg, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have hinj : Function.Injective (algebraMap A L) :=
    algebraicIndependent_iff_injective_aeval.mp hv.1
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let : Algebra (FractionRing A) L := FractionRing.liftAlgebra _ _
  have : Algebra.IsAlgebraic A L := by
    have := hv.isAlgebraic
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq
      (hv.1.aevalEquiv : A →+* Algebra.adjoin K (Set.range v)) (RingHom.id L)
      hv.1.aevalEquiv.surjective Function.injective_id
      (RingHom.ext fun p ↦ (hv.1.algebraMap_aevalEquiv p).trans (halg p).symm)
  have : Algebra.IsAlgebraic (FractionRing A) L :=
    Algebra.IsAlgebraic.extendScalars (R := A)
      (FaithfulSMul.algebraMap_injective A (FractionRing A))
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K (FractionRing A))
  have : Algebra.FormallyEtale A (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale (FractionRing A) L := Algebra.FormallyEtale.of_isSeparable _ L
  have : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A (FractionRing A) L
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale K A L
  refine ⟨((KaehlerDifferential.mvPolynomialBasis K ι).baseChange L).map hbc.equiv, fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul,
    mvPolynomialBasis_apply, map_D, halg, MvPolynomial.aeval_X]

end F1

section TwoForms

variable {k' k M : Type*} [Field k'] [Field k] [Field M] [Algebra k' k] [Algebra k' M]
  [Algebra k M] [IsScalarTower k' k M] [CharZero k']

omit [Field M] [Algebra k' M] [Algebra k M] [IsScalarTower k' k M] in
/-- If `τ` is a transcendence basis of `k/k'`, then `Ω[k⁄k']` is spanned by `d τ`. -/
theorem exists_eq_smul_D_of_isTranscendenceBasis {τ : k} (hτ : IsTranscendenceBasis k' ![τ])
    (c : k) : ∃ a : k, D k' k c = a • D k' k τ := by
  obtain ⟨b, hb⟩ := exists_basis_of_isTranscendenceBasis hτ
  refine ⟨b.repr (D k' k c) 0, ?_⟩
  have h := (b.sum_repr (D k' k c)).symm
  rwa [Fin.sum_univ_one, hb 0] at h

/-- The basis `(d l, d τ)` of `Ω[M⁄k']`, for `τ` a transcendence basis of `k/k'` and `l`
transcendental over `k` with `M` algebraic over `k⟮l⟯`. -/
theorem exists_basis_D_D {τ : k} (hτ : IsTranscendenceBasis k' ![τ]) {l : M}
    (hl : Transcendental k l) [Algebra.IsAlgebraic k⟮l⟯ M] :
    ∃ b : Module.Basis (Fin 2) M Ω[M⁄k'],
      b 0 = D k' M l ∧ b 1 = D k' M (algebraMap k M τ) := by
  have hl' : IsTranscendenceBasis k ![l] := by
    have hind : AlgebraicIndependent k ![l] := algebraicIndependent_unique_type_iff.mpr hl
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    have hr : Set.range ![l] = {l} := by simp
    rw [hr]
    open scoped IntermediateField.algebraAdjoinAdjoin in
    exact (IsFractionRing.comap_isAlgebraic_iff (K := k⟮l⟯)).mpr inferInstance
  obtain ⟨b, hb⟩ := exists_basis_of_isTranscendenceBasis (hτ.sumElim_comp hl')
  refine ⟨b.reindex finSumFinEquiv, ?_, ?_⟩
  · rw [Module.Basis.reindex_apply]
    exact hb (Sum.inl 0)
  · rw [Module.Basis.reindex_apply]
    exact hb (Sum.inr 0)

end TwoForms

end AbelianPetri.Rigidity
