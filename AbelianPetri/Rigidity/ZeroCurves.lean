/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.AssemblyRigidity

/-!
# (Z) A rational function vanishes along finitely many curves

`countableZeroCurves`: on an abelian surface `X` over `ℂ` (more generally an integral
quasi-compact scheme locally of finite type over `ℂ`, of dimension at most `2`), a nonzero
rational function `f` vanishes at finitely many non-rational points: the statement
`CountableZeroCurves X` of `AssemblyRigidity.lean`.

## The proof

`X` is covered by finitely many affine opens `U`; put `A = Γ(X, U)`, a `ℂ`-algebra of finite
type, a domain with field of fractions the function field, of Krull dimension at most `2`.
Write `f = a / b` with `a, b ∈ A`, `a ≠ 0`. Let `x ∈ U` with prime `𝔭 ⊂ A`.

* `mem_primeIdealOf_of_vanishesAt`: if `f` vanishes at `x` then `a ∈ 𝔭`.
* `not_isNonRationalPoint_of_isMaximal`: if `𝔭` is maximal, `x` is not a non-rational point
  (`A ⧸ 𝔭 = ℂ` by Zariski's lemma, so every element of `𝒪_{X,x} = A_𝔭` is congruent to a
  constant).
* `mem_minimalPrimes_span_of_not_isMaximal`: a non-maximal prime containing `a ≠ 0` in a domain
  of dimension at most `2` is minimal over `(a)`: a minimal prime `𝔮 ⊆ 𝔭` over `(a)` is not
  zero, and `0 ⊊ 𝔮 ⊊ 𝔭 ⊊ 𝔪` would be a chain of length `3`.

The primes minimal over `(a)` are finitely many, `A` being noetherian.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AbelianPetri.Rigidity

section Algebra

variable {A : Type*} [CommRing A] [IsDomain A]

/-- In a domain of Krull dimension at most `2`, a non-maximal prime containing `a ≠ 0` is minimal
over `(a)`. -/
theorem mem_minimalPrimes_span_of_not_isMaximal (hA : ringKrullDim A ≤ 2) {a : A} (ha : a ≠ 0)
    {p : Ideal A} [hp : p.IsPrime] (hap : a ∈ p) (hmax : ¬ p.IsMaximal) :
    p ∈ (Ideal.span {a}).minimalPrimes := by
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {a} ≤ p from (Ideal.span_singleton_le_iff_mem p).2 hap)
  rcases hqp.eq_or_lt with rfl | hlt
  · exact hq
  exfalso
  have hqprime : q.IsPrime := hq.1.1
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hpm' : p < m := lt_of_le_of_ne hpm (by rintro rfl; exact hmax hm)
  have hq0 : (⊥ : Ideal A) < q := bot_lt_iff_ne_bot.2 (by
    rintro rfl
    exact ha (by simpa using hq.1.2 (Ideal.mem_span_singleton_self a)))
  let P1 : PrimeSpectrum A := ⟨q, hqprime⟩
  let P2 : PrimeSpectrum A := ⟨p, hp⟩
  let P3 : PrimeSpectrum A := ⟨m, hm.isPrime⟩
  have h1 : 1 ≤ Order.height P1 :=
    le_of_eq_of_le (zero_add 1).symm ((add_le_add_left zero_le 1).trans
      (Order.height_add_one_le (show (⊥ : PrimeSpectrum A) < P1 from hq0)))
  have h2 : 2 ≤ Order.height P2 :=
    (add_le_add_left h1 1).trans (Order.height_add_one_le (show P1 < P2 from hlt))
  have h3' : 3 ≤ Order.height P3 :=
    (add_le_add_left h2 1).trans (Order.height_add_one_le (show P2 < P3 from hpm'))
  have h3 : ((3 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A :=
    (WithBot.coe_le_coe.2 h3').trans (Order.height_le_krullDim P3)
  exact absurd (h3.trans hA) (by decide)

end Algebra

section Dimension

/-- The sections of an affine open of a scheme of dimension at most `2` form a ring of Krull
dimension at most `2`. -/
theorem ringKrullDim_le_two {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    (hdim : topologicalKrullDim Y ≤ 2) : ringKrullDim Γ(Y, U) ≤ 2 := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hdim

end Dimension

section Scheme

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left]

/-- If the rational function `a / b`, `a, b ∈ Γ(X, U)`, vanishes at `x ∈ U`, then `a` lies in
the prime ideal of `x`. -/
theorem mem_primeIdealOf_of_vanishesAt {U : X.left.Opens} (hU : IsAffineOpen U) {x : X.left}
    (hx : x ∈ U) [Nonempty U] {f : X.left.functionField} {a b : Γ(X.left, U)}
    (hab : f * algebraMap Γ(X.left, U) X.left.functionField b =
      algebraMap Γ(X.left, U) X.left.functionField a)
    (hf : VanishesAt X x f) : a ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  obtain ⟨s, rfl, hs⟩ := hf
  let := TopCat.Presheaf.algebra_section_stalk X.left.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have := functionField_isScalarTower X.left U ⟨x, hx⟩
  have h1 : s * algebraMap Γ(X.left, U) (X.left.presheaf.stalk x) b =
      algebraMap Γ(X.left, U) (X.left.presheaf.stalk x) a := by
    apply IsFractionRing.injective (X.left.presheaf.stalk x) X.left.functionField
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact hab
  by_contra hna
  have hu : IsUnit (algebraMap Γ(X.left, U) (X.left.presheaf.stalk x) a) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal a).2 hna
  rw [← h1] at hu
  exact hs (isUnit_of_mul_isUnit_left hu)

omit [IsIntegral X.left] in
/-- A point of an affine open whose prime ideal is maximal is not a non-rational point. -/
theorem not_isNonRationalPoint_of_isMaximal [LocallyOfFiniteType X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) {x : X.left} (hx : x ∈ U)
    (hmax : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.IsMaximal) : ¬ IsNonRationalPoint X x := by
  rintro ⟨s, hs⟩
  let φ : ℂ →+* Γ(X.left, U) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ U le_top).hom
  have hφ : φ.FiniteType := by
    have h1 : (X.hom.appLE ⊤ U le_top).hom.FiniteType :=
      X.hom.finiteType_appLE (isAffineOpen_top _) hU _
    have h2 : ((Scheme.ΓSpecIso (.of ℂ)).inv).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2
    exact h1.comp h2
  let := φ.toAlgebra
  have : Algebra.FiniteType ℂ Γ(X.left, U) := hφ
  let := Ideal.Quotient.field (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have := finite_of_finite_type_of_isJacobsonRing ℂ
    (Γ(X.left, U) ⧸ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
  have : Algebra.IsIntegral ℂ (Γ(X.left, U) ⧸ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :=
    Algebra.IsIntegral.of_finite ℂ _
  have hbij : Function.Bijective
      (algebraMap ℂ (Γ(X.left, U) ⧸ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let := TopCat.Presheaf.algebra_section_stalk X.left.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl s
  obtain ⟨cu, hcu⟩ := hbij.2 (Ideal.Quotient.mk _ u)
  obtain ⟨cv, hcv⟩ := hbij.2 (Ideal.Quotient.mk _ (v : Γ(X.left, U)))
  have hcv0 : cv ≠ 0 := by
    rintro rfl
    rw [map_zero] at hcv
    exact v.2 (Ideal.Quotient.eq_zero_iff_mem.1 hcv.symm)
  have hmem : u - φ (cu / cv) * v ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hcu, ← hcv]
    change _ - algebraMap ℂ _ (cu / cv) * _ = 0
    rw [← map_mul, div_mul_cancel₀ _ hcv0, sub_self]
  have hgerm : algebraMap Γ(X.left, U) (X.left.presheaf.stalk x) (φ (cu / cv)) =
      (stalkAlgebra X x).algebraMap (cu / cv) := by
    change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ U le_top ≫
      X.left.presheaf.germ U x hx).hom (cu / cv) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      X.hom.appTop ≫ X.left.presheaf.germ ⊤ x trivial).hom (cu / cv)
    have h : X.hom.appLE ⊤ U le_top =
        X.hom.appTop ≫ X.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := rfl
    rw [h, Category.assoc, TopCat.Presheaf.germ_res]
  have key : algebraMap Γ(X.left, U) (X.left.presheaf.stalk x) (u - φ (cu / cv) * v) =
      (s - (stalkAlgebra X x).algebraMap (cu / cv)) *
        algebraMap Γ(X.left, U) (X.left.presheaf.stalk x) v := by
    rw [map_sub, map_mul, hgerm, ← huv]
    ring
  have hunit : IsUnit (algebraMap Γ(X.left, U) (X.left.presheaf.stalk x)
      (u - φ (cu / cv) * v)) :=
    key ▸ (hs _).mul (IsLocalization.map_units _ v)
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal _).1
    hunit hmem

variable [LocallyOfFiniteType X.hom]

omit [IsIntegral X.left] in
/-- The sections of an affine open form a noetherian ring. -/
theorem isNoetherianRing_sections {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsNoetherianRing Γ(X.left, U) := by
  let φ : ℂ →+* Γ(X.left, U) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ U le_top).hom
  have hφ : φ.FiniteType := by
    have h1 : (X.hom.appLE ⊤ U le_top).hom.FiniteType :=
      X.hom.finiteType_appLE (isAffineOpen_top _) hU _
    have h2 : ((Scheme.ΓSpecIso (.of ℂ)).inv).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2
    exact h1.comp h2
  let := φ.toAlgebra
  have : Algebra.FiniteType ℂ Γ(X.left, U) := hφ
  exact Algebra.FiniteType.isNoetherianRing ℂ _

/-- A nonzero rational function vanishes at finitely many non-rational points of an affine
open. -/
theorem finite_zeroCurves_inter (hdim : topologicalKrullDim X.left ≤ 2) {U : X.left.Opens}
    (hU : IsAffineOpen U) {f : X.left.functionField} (hf : f ≠ 0) :
    ({x : X.left | IsNonRationalPoint X x ∧ VanishesAt X x f} ∩ U).Finite := by
  rcases isEmpty_or_nonempty U with hemp | hne
  · refine Set.finite_empty.subset ?_
    rintro x ⟨-, hx⟩
    exact (hemp.false ⟨x, hx⟩).elim
  have := functionField_isFractionRing_of_isAffineOpen X.left U hU
  have := isNoetherianRing_sections X hU
  have : IsDomain Γ(X.left, U) := inferInstance
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(X.left, U)) f
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hab
    exact (mul_ne_zero hf (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)) hab
  have hfin : {y : PrimeSpectrum Γ(X.left, U) |
      y.asIdeal ∈ (Ideal.span {a}).minimalPrimes}.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).preimage
      (fun y _ z _ h ↦ PrimeSpectrum.ext h)
  refine (hfin.image hU.fromSpec).subset ?_
  rintro x ⟨⟨hnr, hv⟩, hx⟩
  refine ⟨hU.primeIdealOf ⟨x, hx⟩, ?_, hU.fromSpec_primeIdealOf ⟨x, hx⟩⟩
  exact mem_minimalPrimes_span_of_not_isMaximal (ringKrullDim_le_two hU hdim) ha
    (mem_primeIdealOf_of_vanishesAt X hU hx hab hv)
    (fun hmax ↦ not_isNonRationalPoint_of_isMaximal X hU hx hmax hnr)

/-- **A nonzero rational function vanishes along finitely many curves**: on an integral
quasi-compact scheme locally of finite type over `ℂ`, of dimension at most `2`, the non-rational
points at which `f ≠ 0` is regular and vanishes are finitely many. -/
theorem finite_zeroCurves [CompactSpace X.left] (hdim : topologicalKrullDim X.left ≤ 2)
    {f : X.left.functionField} (hf : f ≠ 0) :
    {x : X.left | IsNonRationalPoint X x ∧ VanishesAt X x f}.Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.left.affineOpens ↦ ((U : X.left.Opens) : Set X.left)) (fun U ↦ U.1.isOpen)
    (fun x _ ↦ by
      have h := (iSup_affineOpens_eq_top X.left).ge (Set.mem_univ x)
      simpa using h)
  refine (t.finite_toSet.biUnion fun U _ ↦ finite_zeroCurves_inter X hdim U.2 hf).subset ?_
  intro x hx
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Set.mem_iUnion₂.2 ⟨U, hU, hx, hxU⟩

end Scheme

section Main

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **(Z)** On an abelian surface over `ℂ`, a nonzero rational function vanishes at countably
(in fact finitely) many non-rational points. -/
theorem countableZeroCurves (hdim : topologicalKrullDim X.left = 2) : CountableZeroCurves X :=
  fun _ hf ↦ (finite_zeroCurves X hdim.le hf).countable

end Main

end AbelianPetri.Rigidity
