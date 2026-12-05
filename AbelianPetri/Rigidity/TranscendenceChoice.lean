/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Transcendence bases and the choice of an intermediate field

Two self-contained, fully proved field-theory lemmas.

* `exists_kaehlerBasis` (Lemma 1, characteristic `0`): if `x : ι → M` is a transcendence basis of
  the field `M` over `k'`, the differentials `D k' M (x i)` form an `M`-basis of `Ω[M⁄k']`
  (also `linearIndependent_D_of_isTranscendenceBasis`, `span_D_of_isTranscendenceBasis`,
  `finrank_kaehler_of_isTranscendenceBasis`).  No finiteness over `k'(x)` is assumed:
  `M` is separable algebraic over `k'(x)` (characteristic `0`), hence formally etale
  (`Algebra.FormallyEtale.of_isSeparable`), and `k'(x)` is the fraction field of
  `MvPolynomial ι k'`.
* `exists_choice` (Lemma 2): `F ⊆ k ⊆ M` fields with `k` algebraically closed (`k` an
  `IntermediateField F M`), `trdeg_k M = 1`, `y 0, y 1` algebraically independent over `F`,
  `y 0 ∉ k`.  Then there is `k' : IntermediateField F M` with `k' ≤ k` such that
  (a) `(y 0, y 1)` is a transcendence basis of `M` over `k'`; (c) `k'` is algebraically closed in
  `M` (hence in `k`); (b) `Algebra.trdeg k' k = 1`, with a `τ : k` transcendental over `k'` and
  `k` algebraic over `k'[τ]` (for any algebra structure `k' → k` compatible with `M`, stated
  as a binder in the conclusion).  `exists_choice_of_adjoin` takes `l` transcendental over `k`
  with `M` algebraic over `k⟮l⟯` instead of `trdeg_k M = 1`.
  Lemma 2 does not use characteristic `0`.

Not proved: nothing from the request is missing.
-/

open KaehlerDifferential Module Cardinal

namespace AbelianPetri.Rigidity

section Lemma1

variable {k' M ι : Type*} [Field k'] [Field M] [Algebra k' M] {x : ι → M}

/-- **Lemma 1.** In characteristic `0`, if `x` is a transcendence basis of the field `M` over
`k'`, then the differentials `D x i` form a basis of `Ω[M⁄k']` over `M`. -/
theorem exists_kaehlerBasis [CharZero k'] (hx : IsTranscendenceBasis k' x) :
    ∃ b : Module.Basis ι M Ω[M⁄k'], ∀ i, b i = D k' M (x i) := by
  classical
  let F := FractionRing (MvPolynomial ι k')
  let e : F ≃ₐ[k'] IntermediateField.adjoin k' (Set.range x) := hx.1.aevalEquivField
  let : Algebra F M :=
    ((IntermediateField.adjoin k' (Set.range x)).val.toRingHom.comp e.toRingHom).toAlgebra
  have hAM : ∀ f : F, algebraMap F M f = (e f : M) := fun _ => rfl
  have : IsScalarTower k' F M := IsScalarTower.of_algebraMap_eq fun r => by
    change _ = (e (algebraMap k' F r) : M)
    rw [e.commutes]; rfl
  have : Algebra.IsAlgebraic F M := ⟨fun m => by
    obtain ⟨p, hp0, hp⟩ := hx.isAlgebraic_field.isAlgebraic m
    refine ⟨p.map (e.symm : _ →+* F), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have : (algebraMap F M).comp (e.symm : _ →+* F) =
          algebraMap (IntermediateField.adjoin k' (Set.range x)) M := by
        ext y
        simp [hAM]
      rw [this]
      simpa [Polynomial.aeval_def] using hp⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k' F).injective
  have : Algebra.IsSeparable F M := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  let : Algebra (MvPolynomial ι k') M := ((algebraMap F M).comp (algebraMap _ F)).toAlgebra
  have : IsScalarTower (MvPolynomial ι k') F M := IsScalarTower.of_algebraMap_eq fun r => rfl
  have h1 : IsBaseChange F (map k' k' (MvPolynomial ι k') F) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors (MvPolynomial ι k')) F _).mp inferInstance
  have h2 : IsBaseChange M (map k' k' F M) := isBaseChange_of_formallyEtale k' F M
  have h3 := h1.comp h2
  refine ⟨((mvPolynomialBasis k' ι).baseChange M).map h3.equiv, fun i => ?_⟩
  have hX : algebraMap F M (algebraMap (MvPolynomial ι k') F (MvPolynomial.X i)) = x i := by
    rw [hAM]
    exact (hx.1.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans
      (MvPolynomial.aeval_X x i)
  simp [IsBaseChange.equiv_tmul, KaehlerDifferential.map_D, hX]

variable [CharZero k'] (hx : IsTranscendenceBasis k' x)
include hx

/-- The differentials of a transcendence basis are linearly independent over `M`. -/
theorem linearIndependent_D_of_isTranscendenceBasis :
    LinearIndependent M fun i => D k' M (x i) := by
  obtain ⟨b, hb⟩ := exists_kaehlerBasis hx
  have := b.linearIndependent
  simpa [funext hb] using this

/-- The differentials of a transcendence basis span `Ω[M⁄k']` over `M`. -/
theorem span_D_of_isTranscendenceBasis :
    Submodule.span M (Set.range fun i => D k' M (x i)) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_kaehlerBasis hx
  have := b.span_eq
  simpa [funext hb] using this

/-- `Ω[M⁄k']` has dimension the transcendence degree (finite case). -/
theorem finrank_kaehler_of_isTranscendenceBasis [Fintype ι] :
    Module.finrank M Ω[M⁄k'] = Fintype.card ι := by
  obtain ⟨b, -⟩ := exists_kaehlerBasis hx
  exact Module.finrank_eq_card_basis b

end Lemma1

section Lemma2

universe v

variable {F : Type*} {M : Type v} [Field F] [Field M] [Algebra F M]

/-- An algebraically closed intermediate field is algebraically closed in the ambient field. -/
theorem mem_of_isAlgebraic_of_isAlgClosed (k : IntermediateField F M) [IsAlgClosed k] {a : M}
    (h : IsAlgebraic k a) : a ∈ k := by
  have hi : IsIntegral k a := h.isIntegral
  have hd : (minpoly k a).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := (minpoly.degree_eq_one_iff.1 hd)
  rw [← hc]
  exact c.2

theorem isAlgebraic_of_le {L K : IntermediateField F M} (h : L ≤ K) {a : M}
    (ha : IsAlgebraic L a) : IsAlgebraic K a := by
  let : Algebra L K := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower L K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ha.extendScalars (IntermediateField.inclusion h).injective

/-- Algebraicity over a subalgebra passes to a larger subalgebra (over another base ring). -/
theorem isAlgebraic_of_subalgebra_le {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R M]
    [Algebra R' M] (S : Subalgebra R M) (B : Subalgebra R' M) (hle : ∀ z ∈ S, z ∈ B) {m : M}
    (h : IsAlgebraic S m) : IsAlgebraic B m := by
  obtain ⟨p, hp0, hp⟩ := h
  let φ : S →+* B :=
    { toFun := fun z => ⟨z, hle z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun a b hab =>
    Subtype.ext (by simpa [φ] using congrArg Subtype.val hab)
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap B M).comp φ = algebraMap S M := rfl
  rw [this]
  simpa [Polynomial.aeval_def] using hp

theorem exists_intermediate (k : IntermediateField F M) [IsAlgClosed k]
    (htr : Algebra.trdeg k M = 1) {y : Fin 2 → M} (hy : AlgebraicIndependent F y)
    (hy0 : y 0 ∉ k) :
    ∃ k' : IntermediateField F M, k' ≤ k ∧ IsTranscendenceBasis k' y ∧
      ∀ a : M, IsAlgebraic k' a → a ∈ k' := by
  classical
  have hT : Transcendental k (y 0) := fun h => hy0 (mem_of_isAlgebraic_of_isAlgClosed k h)
  have h1 : IsTranscendenceBasis k (fun _ : PUnit.{v + 1} => y 0) :=
    (algebraicIndependent_unique_type_iff.2 hT).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [htr]; simp)
  have h1' : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : PUnit.{v + 1} => y 0)) M :=
    h1.isAlgebraic
  set t : Set M := Set.range y ∪ (k : Set M) with ht
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F t) M := ⟨fun m => by
    have hle : ∀ z ∈ Algebra.adjoin k (Set.range fun _ : PUnit.{v + 1} => y 0),
        z ∈ Algebra.adjoin F t := by
      let S : Subalgebra k M :=
        { Algebra.adjoin F t with
          algebraMap_mem' := fun c => Algebra.subset_adjoin (Or.inr c.2) }
      have hS : ∀ z, z ∈ S ↔ z ∈ Algebra.adjoin F t := fun z => Iff.rfl
      intro z hz
      have hz' : z ∈ S := by
        refine Algebra.adjoin_le (S := S) ?_ hz
        rintro _ ⟨i, rfl⟩
        exact (hS _).2 (Algebra.subset_adjoin (Or.inl ⟨0, rfl⟩))
      exact (hS z).1 hz'
    exact isAlgebraic_of_subalgebra_le
      (Algebra.adjoin k (Set.range fun _ : PUnit.{v + 1} => y 0))
      (Algebra.adjoin F t) hle (h1'.isAlgebraic m)⟩
  obtain ⟨u, hyu, hut, hu⟩ := exists_isTranscendenceBasis_between (R := F) (Set.range y) t
    Set.subset_union_left hy.coe_range
  set B : Set M := u \ Set.range y with hB
  have hBk : B ⊆ k := fun b hb => (hut hb.1).resolve_left hb.2
  let L : IntermediateField F M := IntermediateField.adjoin F B
  have hLk : L ≤ k := IntermediateField.adjoin_le_iff.2 hBk
  let D : IntermediateField L M := algebraicClosure L M
  let C : IntermediateField F M := D.restrictScalars F
  have hCk : C ≤ k := fun a ha => mem_of_isAlgebraic_of_isAlgClosed k
    (isAlgebraic_of_le hLk (mem_algebraicClosure_iff.1 ha))
  have hBC : ∀ b ∈ B, b ∈ C := fun b hb => by
    have hbL : b ∈ L := IntermediateField.subset_adjoin F B hb
    exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨b, hbL⟩ : L))
  have hCC : ∀ a : M, IsAlgebraic C a → a ∈ C := fun a ha => by
    have h6 : a ∈ algebraicClosure D M :=
      mem_algebraicClosure_iff.2 ha
    rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at h6
    obtain ⟨d, rfl⟩ := h6
    exact d.2
  have hindep : AlgebraicIndependent C y := by
    set s : Set u := {i | (i : M) ∉ Set.range y} with hs
    have h2 := ((AlgebraicIndependent.iff_adjoin_image (x := ((↑) : u → M)) s).1 hu.1).2
    have himg : ((↑) : u → M) '' s = B := by
      ext b
      simp only [hs, hB, Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Subtype.exists,
        exists_and_right, exists_eq_right]
      tauto
    rw [himg] at h2
    let e : Fin 2 → ↥sᶜ := fun j => ⟨⟨y j, hyu ⟨j, rfl⟩⟩, fun h => h ⟨j, rfl⟩⟩
    have he : Function.Injective e := fun a b hab => by
      have := congrArg (fun z : ↥sᶜ => (z : u).1) hab
      exact hy.injective this
    have h3 : AlgebraicIndependent (Algebra.adjoin F B) y := h2.comp e he
    have h4 : AlgebraicIndependent L y := IntermediateField.algebraicIndependent_adjoin_iff.2 h3
    exact h4.algebraicClosure
  have hbasis : IsTranscendenceBasis C y := by
    refine hindep.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun m => ?_⟩
    have h5 := hu.isAlgebraic.isAlgebraic m
    refine isAlgebraic_of_subalgebra_le (Algebra.adjoin F (Set.range ((↑) : u → M)))
      (Algebra.adjoin C (Set.range y)) ?_ h5
    let S : Subalgebra F M := (Algebra.adjoin C (Set.range y)).restrictScalars F
    have hS : ∀ z, z ∈ S ↔ z ∈ Algebra.adjoin C (Set.range y) := fun z => Iff.rfl
    intro z hz
    have hz' : z ∈ S := by
      refine Algebra.adjoin_le (S := S) ?_ hz
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      by_cases hby : b ∈ Set.range y
      · exact (hS _).2 (Algebra.subset_adjoin hby)
      · exact (hS _).2 (Subalgebra.algebraMap_mem _ (⟨b, hBC b ⟨hb, hby⟩⟩ : C))
    exact (hS z).1 hz'
  exact ⟨C, hCk, hbasis, hCC⟩

/-- Transcendence degree one, from a transcendental `l` with `M` algebraic over `k⟮l⟯`. -/
theorem trdeg_eq_one_of_adjoin_simple (k : IntermediateField F M) {l : M}
    (hl : Transcendental k l)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {l}) M) : Algebra.trdeg k M = 1 := by
  have hind : AlgebraicIndependent k (fun _ : PUnit.{v + 1} => l) :=
    algebraicIndependent_unique_type_iff.2 hl
  have hb : IsTranscendenceBasis k (fun _ : PUnit.{v + 1} => l) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    have := IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
    rw [Set.range_const]
    exact this
  simpa using hb.cardinalMk_eq_trdeg.symm

/-- **Lemma 2.** `k ⊆ M` algebraically closed, `trdeg_k M = 1`, `y 0, y 1` algebraically
independent over `F`, `y 0 ∉ k`. Then there is an intermediate field `F ⊆ k' ⊆ k`,
algebraically closed in `M`, with `(y 0, y 1)` a transcendence basis of `M` over `k'`, and `k`
of transcendence degree one over `k'` (for any `k'`-algebra structure on `k` compatible
with `M`). -/
theorem exists_choice (k : IntermediateField F M) [IsAlgClosed k]
    (htr : Algebra.trdeg k M = 1) {y : Fin 2 → M} (hy : AlgebraicIndependent F y)
    (hy0 : y 0 ∉ k) :
    ∃ k' : IntermediateField F M, k' ≤ k ∧ IsTranscendenceBasis k' y ∧
      (∀ a : M, IsAlgebraic k' a → a ∈ k') ∧
      ∀ [Algebra k' k] [IsScalarTower k' k M], Algebra.trdeg k' k = 1 ∧
        ∃ τ : k, Transcendental k' τ ∧ Algebra.IsAlgebraic (Algebra.adjoin k' {τ}) k := by
  obtain ⟨k', hk', hb, hc⟩ := exists_intermediate k htr hy hy0
  refine ⟨k', hk', hb, hc, fun {_ _} => ?_⟩
  have h2 : Algebra.trdeg k' M = 2 := by
    have := hb.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  have h3 := trdeg_add_eq k' k (A := M)
  rw [htr, h2] at h3
  have h4 : Algebra.trdeg k' k = 1 := by
    have hlt : Algebra.trdeg k' k < Cardinal.aleph0 :=
      lt_of_le_of_lt (h3 ▸ le_self_add) (by norm_num)
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hn] at h3 ⊢
    have : n + 1 = 2 := by exact_mod_cast h3
    have : n = 1 := by omega
    simp [this]
  refine ⟨h4, ?_⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k' k
  have hcard := hs.cardinalMk_eq_trdeg
  rw [h4, Cardinal.eq_one_iff_unique] at hcard
  obtain ⟨hsub, ⟨τ0⟩⟩ := hcard
  refine ⟨τ0.1, hs.1.transcendental τ0, ⟨fun a => ?_⟩⟩
  refine isAlgebraic_of_subalgebra_le (Algebra.adjoin k' (Set.range ((↑) : s → k)))
    (Algebra.adjoin k' {τ0.1}) ?_ (hs.isAlgebraic.isAlgebraic a)
  intro z hz
  refine Algebra.adjoin_le ?_ hz
  rintro _ ⟨i, rfl⟩
  rw [Subsingleton.elim i τ0]
  exact Algebra.subset_adjoin rfl

/-- Lemma 2 with the hypothesis in the form: some `l` is transcendental over `k` and `M` is
algebraic over `k⟮l⟯`. -/
theorem exists_choice_of_adjoin (k : IntermediateField F M) [IsAlgClosed k] {l : M}
    (hl : Transcendental k l)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {l}) M)
    {y : Fin 2 → M} (hy : AlgebraicIndependent F y) (hy0 : y 0 ∉ k) :
    ∃ k' : IntermediateField F M, k' ≤ k ∧ IsTranscendenceBasis k' y ∧
      (∀ a : M, IsAlgebraic k' a → a ∈ k') ∧
      ∀ [Algebra k' k] [IsScalarTower k' k M], Algebra.trdeg k' k = 1 ∧
        ∃ τ : k, Transcendental k' τ ∧ Algebra.IsAlgebraic (Algebra.adjoin k' {τ}) k :=
  exists_choice k (trdeg_eq_one_of_adjoin_simple k hl halg) hy hy0

end Lemma2

end AbelianPetri.Rigidity
