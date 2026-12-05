/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.LineCharts
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The relative `H¹` of a two-chart module is finite, and commutes with base change

`LineGluing R M₀ M₁ M₀₁` of `LineCharts.lean` is already defined over any commutative ring `R`:
it is a quasi-coherent sheaf on `ℙ¹_R` by the two charts `Spec R[l]`, `Spec R[l']`, and
`LineGluing.cech : M₀ × M₁ →ₗ[R] M₀₁`, `LineGluing.H1 = M₀₁ ⧸ range cech` are the relative Čech
complex and the relative `H¹`, an `R`-module. This file is the leaf of plan J v3, §4 (ii)-(iii)
(with the correction of the referee: the locus is defined by a **cokernel** form, so that the
formation of the chart modules, and then of `H¹`, commutes with base change in the parameter).
In the application `R` is the coordinate ring of (a chart of `X`) `× 𝔸^M`, `M₀`, `M₁`, `M₀₁` are
the universal cokernels `coker(N ⊗ 1 - 1 ⊗ y')` on `𝒪² ⊗ G'^j` on the two charts and the overlap,
twisted by `𝒪(-1)`, and `C_j(N)`, `W_j` are the loci where the fibre of `H¹` is not zero.

## Proved here

* `LineGluing.finite_H1_of_span`, `LineGluing.finite_H1`, `LineGluing.finite_H1_twist`:
  **`H¹` is a finite `R`-module** when `M₀` is finite over `R[l]` and the two restrictions are
  localisations (`G.IsLocalizing`). Only this is used: every element of the overlap is
  `T ^ (-n) • res₀ a`, and each of finitely many generators `a` of `M₀` has
  `T ^ (-n) • res₀ a ∈ res₁ M₁` for `n ≥ m a`; so `H¹` is generated over `R` by the classes of
  `T ^ (-e) • res₀ a`, `e < max m`. No hypothesis on `M₁` beyond `exists_res₁`, none of
  Noetherianity or flatness. This generalises `LineCharts.finrank_H1_O`.
* `quotientMap`, `isBaseChange_quotientMap`: **cokernels commute with base change**, in the form
  "if `f : M → N` is a base change along `R → S` and `C'` is generated over `S` by `f C`, then
  `M ⧸ C → N ⧸ C'` is a base change".
* `LineGluing.BaseChange G G'`: a sheaf `G'` on `ℙ¹_S` that is the base change of `G` along
  `R → S`: maps `φ₀`, `φ₁`, `φ₀₁` on the three modules commuting with the restrictions, with
  `φ₀₁` a base change and `φ₀`, `φ₁` generating (which is weaker than base change, and enough:
  `H¹` is right exact). `BaseChange.twist`: the twists are again a base change.
* `LineGluing.BaseChange.H1Map`, `isBaseChange_H1Map`, `H1Equiv : S ⊗[R] G.H1 ≃ₗ[S] G'.H1`:
  **`H¹(G ⊗_R S) ≅ H¹(G) ⊗_R S`**, with no flatness. `BaseChange.finite_H1`.
* `nontrivial_field_tensor_iff`: for a finite `R`-module `H` and a field `K` over `R`,
  `K ⊗_R H ≠ 0` iff the kernel of `R → K` is in `Module.support R H`.
* `LineGluing.BaseChange.nontrivial_H1_iff`: **for a field `K` over `R` (a `K`-point `x` of
  `Spec R`) and the fibre `G'` of `G` at it: `H¹(G') ≠ 0 ↔ x ∈ Module.support R G.H1`**.
* `LineGluing.isClosed_support_H1`, `LineGluing.isClosed_setOf_nontrivial_fibre_H1`: that set of
  points is closed in `Spec R`.

## How `SpecLocus.lean` (H3) and `GaloisModelLocus.lean` use it

With `G` the universal twisted cokernel over `R`: `W := Module.support R G.H1` is closed
(`isClosed_support_H1`, given `finite_H1_twist`); for a `ℂ`-point `(x, N) : R →ₐ[ℂ] ℂ` and the
two-chart module `G_{x,N}` over `ℂ` built from the same cokernel formula, a `BaseChange G G_{x,N}`
(the three maps are `1 ⊗ -` followed by "cokernels commute with tensor", for which
`isBaseChange_quotientMap` is the tool) gives
`C_j(N) ∋ x ↔ H¹(G_{x,N}) ≠ 0 ↔ ker(x, N) ∈ W` (`BaseChange.nontrivial_H1_iff`).

## Not proved here

* The base change `S ⊗_R G` is not constructed as a `LineGluing S` (it needs the
  `S[X]`-module structure on `S ⊗[R] M₀`, i.e. `S[X] = S ⊗[R] R[X]`): `BaseChange` is a
  predicate on a pair, to be instantiated where the fibre modules are defined.
* Nothing on `sections` (`H⁰`): it does not commute with base change without flatness.
* No comparison with a sheaf on a scheme `X × 𝔸^M × ℙ¹`, and no gluing of the supports over the
  charts of `X`: the statements are for one affine base `Spec R`.
-/

noncomputable section

namespace AbelianPetri.Spectral

open Polynomial LaurentPolynomial Module TensorProduct

/-! ### Cokernels and base change -/

section Quotient

universe u₁ u₂ u₃

variable {R : Type*} {S : Type u₃} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type u₁} {N : Type u₂} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module S N] [IsScalarTower R S N]

/-- The map induced on quotients by `f : M → N`, for an `R`-submodule `C` of `M` and an
`S`-submodule `C'` of `N` containing `f C`. -/
def quotientMap (f : M →ₗ[R] N) (C : Submodule R M) (C' : Submodule S N)
    (h : ∀ x ∈ C, f x ∈ C') : (M ⧸ C) →ₗ[R] (N ⧸ C') :=
  C.liftQ ((C'.mkQ.restrictScalars R).comp f) fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h x hx

@[simp] theorem quotientMap_mk (f : M →ₗ[R] N) (C : Submodule R M) (C' : Submodule S N)
    (h : ∀ x ∈ C, f x ∈ C') (x : M) :
    quotientMap f C C' h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

/-- **Cokernels commute with base change.** If `f : M → N` is a base change along `R → S` and
the `S`-submodule `C'` is generated by `f C`, then `M ⧸ C → N ⧸ C'` is a base change. -/
theorem isBaseChange_quotientMap {f : M →ₗ[R] N} (hf : IsBaseChange S f) (C : Submodule R M)
    (C' : Submodule S N) (h : ∀ x ∈ C, f x ∈ C') (hC : C' ≤ Submodule.span S (f '' C)) :
    IsBaseChange S (quotientMap f C C' h) := by
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g => ?_
  let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup S
  have hker : C' ≤ LinearMap.ker (hf.lift (g.comp C.mkQ)) := by
    refine hC.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf.lift_eq, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero C).2 hx, map_zero]
  let g₁ : (N ⧸ C') →ₗ[S] Q := C'.liftQ (hf.lift (g.comp C.mkQ)) hker
  have h1 : ∀ x : M, g₁ (quotientMap f C C' h (Submodule.Quotient.mk x)) =
      g (Submodule.Quotient.mk x) := fun x => by
    change hf.lift (g.comp C.mkQ) (f x) = _
    rw [hf.lift_eq]
    rfl
  refine ExistsUnique.intro g₁ ?_ fun g' hg' => ?_
  · exact Submodule.linearMap_qext _ (LinearMap.ext h1)
  · refine Submodule.linearMap_qext _ (hf.algHom_ext' _ _ (LinearMap.ext fun x => ?_))
    have h2 := LinearMap.congr_fun hg' (Submodule.Quotient.mk x)
    exact h2.trans (h1 x).symm

end Quotient

/-- For a finite module `H` over `R` and a field `K` over `R`: `K ⊗ H ≠ 0` exactly when the
kernel of `R → K` is in the support of `H`. -/
theorem nontrivial_field_tensor_iff {R K H : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup H] [Module R H] [Module.Finite R H] :
    Nontrivial (K ⊗[R] H) ↔
      (⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Module.support R H := by
  let p : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have hu : p.asIdeal.primeCompl ≤ (IsUnit.submonoid K).comap (algebraMap R K) :=
    fun r hr => IsUnit.mk0 _ fun h => hr h
  let φ : p.asIdeal.ResidueField →+* K :=
    Ideal.ResidueField.lift p.asIdeal (algebraMap R K) le_rfl hu
  let _ : Algebra p.asIdeal.ResidueField K := φ.toAlgebra
  have : IsScalarTower R p.asIdeal.ResidueField K := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (Ideal.ResidueField.lift_algebraMap p.asIdeal (algebraMap R K) le_rfl hu r).symm)
  let e := AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField K K H
  change _ ↔ p ∈ _
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, ← e.nontrivial_congr]
  exact Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right _ _

namespace LineGluing

/-! ### Finiteness of the relative `H¹` -/

section Finite

variable {R : Type*} [CommRing R]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module R[X] M₀]
  [AddCommGroup M₁] [Module R[X] M₁] [AddCommGroup M₀₁] [Module R[T;T⁻¹] M₀₁]

theorem res₀_X_pow_smul (G : LineGluing R M₀ M₁ M₀₁) (n : ℕ) (a : M₀) :
    G.res₀ ((Polynomial.X ^ n : R[X]) • a) = (T (n : ℤ) : R[T;T⁻¹]) • G.res₀ a := by
  rw [map_smulₛₗ, chartZero_apply, toLaurent_X_pow]

theorem res₁_X_pow_smul (G : LineGluing R M₀ M₁ M₀₁) (n : ℕ) (b : M₁) :
    G.res₁ ((Polynomial.X ^ n : R[X]) • b) = (T (-(n : ℤ)) : R[T;T⁻¹]) • G.res₁ b := by
  rw [map_smulₛₗ, chartInf_apply, toLaurent_X_pow, invert_T]

variable [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [Module R M₀₁] [IsScalarTower R R[T;T⁻¹] M₀₁]

/-- **The relative `H¹` is finite**, with the hypotheses that are used: the overlap is generated
by `res₀ M₀` up to powers of `T`, and `M₀` is generated over `R[l]` by a finite set `s` each of
whose elements becomes a section over the chart at `∞` after multiplication by a power of
`T⁻¹`. -/
theorem finite_H1_of_span (G : LineGluing R M₀ M₁ M₀₁)
    (h₀ : ∀ z : M₀₁, ∃ (n : ℕ) (a : M₀), G.res₀ a = (T (n : ℤ) : R[T;T⁻¹]) • z)
    (s : Finset M₀) (hs : Submodule.span R[X] (s : Set M₀) = ⊤)
    (h₁ : ∀ a ∈ s, ∃ (n : ℕ) (b : M₁), G.res₁ b = (T (-(n : ℤ)) : R[T;T⁻¹]) • G.res₀ a) :
    Module.Finite R G.H1 := by
  classical
  choose! m b hb using h₁
  let E : ℕ := s.sup m
  let F : Set M₀₁ := (fun p : M₀ × ℕ => (T (-(p.2 : ℤ)) : R[T;T⁻¹]) • G.res₀ p.1) ''
    ((s ×ˢ Finset.range E : Finset (M₀ × ℕ)) : Set (M₀ × ℕ))
  have hF : F.Finite := (Finset.finite_toSet _).image _
  let W : Submodule R M₀₁ := Submodule.span R F ⊔ LinearMap.range G.cech
  have hr₀ : ∀ x : M₀, G.res₀ x ∈ W := fun x => Submodule.mem_sup_right ⟨(x, 0), by simp⟩
  have hr₁ : ∀ y : M₁, G.res₁ y ∈ W := fun y => Submodule.mem_sup_right ⟨(0, -y), by simp⟩
  have step1 : ∀ a ∈ s, ∀ j : ℤ, (T j : R[T;T⁻¹]) • G.res₀ a ∈ W := by
    intro a ha j
    rcases le_or_gt 0 j with hj | hj
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [← res₀_X_pow_smul]
      exact hr₀ _
    · obtain ⟨e, rfl⟩ : ∃ e : ℕ, j = -(e : ℤ) := ⟨j.natAbs, by omega⟩
      rcases lt_or_ge e E with he | he
      · refine Submodule.mem_sup_left (Submodule.subset_span ⟨(a, e), ?_, rfl⟩)
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨ha, he⟩
      · have hme : m a ≤ e := (Finset.le_sup ha).trans he
        have hz : -(((e - m a : ℕ)) : ℤ) + -(m a : ℤ) = -(e : ℤ) := by omega
        have : (T (-(e : ℤ)) : R[T;T⁻¹]) • G.res₀ a =
            G.res₁ ((Polynomial.X ^ (e - m a) : R[X]) • b a) := by
          rw [res₁_X_pow_smul, hb a ha, smul_smul, ← T_add, hz]
        rw [this]
        exact hr₁ _
  have step2 : ∀ a ∈ s, ∀ f : R[T;T⁻¹], f • G.res₀ a ∈ W := by
    intro a ha f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul]
      exact W.add_mem hp hq
    | C_mul_T n r =>
      rw [mul_smul, LaurentPolynomial.C_eq_algebraMap, algebraMap_smul]
      exact W.smul_mem _ (step1 a ha n)
  have step3 : ∀ x : M₀, ∀ f : R[T;T⁻¹], f • G.res₀ x ∈ W := by
    intro x
    have hx : x ∈ Submodule.span R[X] (s : Set M₀) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem a ha => exact step2 a ha
    | zero =>
      intro f
      rw [map_zero, smul_zero]
      exact W.zero_mem
    | add x y _ _ hx hy =>
      intro f
      rw [map_add, smul_add]
      exact W.add_mem (hx f) (hy f)
    | smul p x _ hx =>
      intro f
      rw [map_smulₛₗ, smul_smul]
      exact hx _
  have hW : ∀ z : M₀₁, z ∈ W := by
    intro z
    obtain ⟨n, a, ha⟩ := h₀ z
    have : z = (T (-(n : ℤ)) : R[T;T⁻¹]) • G.res₀ a := by
      rw [ha, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
    rw [this]
    exact step3 a _
  have : Module.Finite R (Submodule.span R F) := Module.Finite.span_of_finite R hF
  refine Module.Finite.of_surjective
    ((LinearMap.range G.cech).mkQ ∘ₗ (Submodule.span R F).subtype) fun y => ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 (hW z)
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply, map_add, Submodule.mkQ_apply,
    Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hc, add_zero]

/-- **The relative `H¹` of a quasi-coherent sheaf on `ℙ¹_R` whose module on the chart at `0` is
finite over `R[l]` is a finite `R`-module.** -/
theorem finite_H1 (G : LineGluing R M₀ M₁ M₀₁) (hG : G.IsLocalizing) [Module.Finite R[X] M₀] :
    Module.Finite R G.H1 := by
  obtain ⟨s, hs⟩ := (Module.finite_def (R := R[X]) (M := M₀)).1 inferInstance
  exact G.finite_H1_of_span hG.exists_res₀ s hs fun a _ => hG.exists_res₁ _

/-- The same for every twist. -/
theorem finite_H1_twist (G : LineGluing R M₀ M₁ M₀₁) (hG : G.IsLocalizing)
    [Module.Finite R[X] M₀] (d : ℤ) : Module.Finite R (G.twist d).H1 :=
  (G.twist d).finite_H1 (hG.twist d)

/-- The set of points of `Spec R` in the support of the relative `H¹` is closed. -/
theorem isClosed_support_H1 (G : LineGluing R M₀ M₁ M₀₁) [Module.Finite R G.H1] :
    IsClosed (Module.support R G.H1) :=
  Module.isClosed_support

/-- **The points of `Spec R` at which the fibre of the relative `H¹` is not zero form a closed
set**: it is the support of a finite module. -/
theorem isClosed_setOf_nontrivial_fibre_H1 (G : LineGluing R M₀ M₁ M₀₁) [Module.Finite R G.H1] :
    IsClosed {p : PrimeSpectrum R | Nontrivial (p.asIdeal.ResidueField ⊗[R] G.H1)} := by
  have : {p : PrimeSpectrum R | Nontrivial (p.asIdeal.ResidueField ⊗[R] G.H1)} =
      Module.support R G.H1 :=
    Set.ext fun p => (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).symm
  rw [this]
  exact G.isClosed_support_H1

end Finite

/-! ### Base change of the relative `H¹` -/

section BaseChange

universe v₀₁ w₀₁ w

variable {R : Type*} {S : Type w} [CommRing R] [CommRing S] [Algebra R S]
variable {M₀ M₁ : Type*} {M₀₁ : Type v₀₁} [AddCommGroup M₀] [Module R[X] M₀]
  [AddCommGroup M₁] [Module R[X] M₁] [AddCommGroup M₀₁] [Module R[T;T⁻¹] M₀₁]
  [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [Module R M₀₁] [IsScalarTower R R[T;T⁻¹] M₀₁]
variable {N₀ N₁ : Type*} {N₀₁ : Type w₀₁} [AddCommGroup N₀] [Module S[X] N₀]
  [AddCommGroup N₁] [Module S[X] N₁] [AddCommGroup N₀₁] [Module S[T;T⁻¹] N₀₁]
  [Module S N₀] [IsScalarTower S S[X] N₀] [Module S N₁] [IsScalarTower S S[X] N₁]
  [Module S N₀₁] [IsScalarTower S S[T;T⁻¹] N₀₁]
  [Module R N₀₁] [IsScalarTower R S N₀₁]

/-- `G'`, a sheaf on `ℙ¹_S` by charts, is the base change of `G`, a sheaf on `ℙ¹_R`, along
`R → S`: maps on the three modules, compatible with the restrictions and with `T`, such that
the map on the overlap is a base change and the maps on the charts generate. (For the base
change proper the maps on the charts are base changes too; generation is what `H¹` needs.) -/
structure BaseChange (G : LineGluing R M₀ M₁ M₀₁) (G' : LineGluing S N₀ N₁ N₀₁) where
  /-- The map on the chart at `0`. -/
  φ₀ : M₀ →+ N₀
  /-- The map on the chart at `∞`. -/
  φ₁ : M₁ →+ N₁
  /-- The map on the overlap. -/
  φ₀₁ : M₀₁ →ₗ[R] N₀₁
  res₀_comm : ∀ a, G'.res₀ (φ₀ a) = φ₀₁ (G.res₀ a)
  res₁_comm : ∀ b, G'.res₁ (φ₁ b) = φ₀₁ (G.res₁ b)
  map_T_smul : ∀ (d : ℤ) (z : M₀₁),
    φ₀₁ ((T d : R[T;T⁻¹]) • z) = (T d : S[T;T⁻¹]) • φ₀₁ z
  span₀ : Submodule.span S (Set.range φ₀) = ⊤
  span₁ : Submodule.span S (Set.range φ₁) = ⊤
  isBaseChange : IsBaseChange S φ₀₁

namespace BaseChange

variable {G : LineGluing R M₀ M₁ M₀₁} {G' : LineGluing S N₀ N₁ N₀₁}

/-- The twists of a base change are a base change. -/
def twist (bc : G.BaseChange G') (d : ℤ) : (G.twist d).BaseChange (G'.twist d) where
  φ₀ := bc.φ₀
  φ₁ := bc.φ₁
  φ₀₁ := bc.φ₀₁
  res₀_comm := bc.res₀_comm
  res₁_comm b := by
    rw [twist_res₁_apply, twist_res₁_apply, bc.map_T_smul, bc.res₁_comm]
  map_T_smul := bc.map_T_smul
  span₀ := bc.span₀
  span₁ := bc.span₁
  isBaseChange := bc.isBaseChange

theorem map_range_cech (bc : G.BaseChange G') :
    ∀ x ∈ LinearMap.range G.cech, bc.φ₀₁ x ∈ LinearMap.range G'.cech := by
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine ⟨(bc.φ₀ a, bc.φ₁ b), ?_⟩
  rw [cech_apply, cech_apply, map_sub, bc.res₀_comm, bc.res₁_comm]

theorem range_cech_le (bc : G.BaseChange G') :
    LinearMap.range G'.cech ≤ Submodule.span S (bc.φ₀₁ '' LinearMap.range G.cech) := by
  have h₀ : ∀ x : N₀, G'.res₀ x ∈ Submodule.span S (bc.φ₀₁ '' LinearMap.range G.cech) := by
    intro x
    have hx : x ∈ Submodule.span S (Set.range bc.φ₀) := bc.span₀ ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [bc.res₀_comm]
      exact Submodule.subset_span ⟨_, ⟨(a, 0), by simp⟩, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [res₀_smul]
      exact Submodule.smul_mem _ c hx
  have h₁ : ∀ y : N₁, G'.res₁ y ∈ Submodule.span S (bc.φ₀₁ '' LinearMap.range G.cech) := by
    intro y
    have hy : y ∈ Submodule.span S (Set.range bc.φ₁) := bc.span₁ ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [bc.res₁_comm]
      exact Submodule.subset_span ⟨_, ⟨(0, -b), by simp⟩, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [res₁_smul]
      exact Submodule.smul_mem _ c hx
  rintro _ ⟨⟨x, y⟩, rfl⟩
  rw [cech_apply]
  exact Submodule.sub_mem _ (h₀ x) (h₁ y)

/-- The map `H¹(G) → H¹(G')` of a base change. -/
def H1Map (bc : G.BaseChange G') : G.H1 →ₗ[R] G'.H1 :=
  quotientMap bc.φ₀₁ (LinearMap.range G.cech) (LinearMap.range G'.cech) bc.map_range_cech

@[simp] theorem H1Map_mk (bc : G.BaseChange G') (z : M₀₁) :
    bc.H1Map (Submodule.Quotient.mk z) = Submodule.Quotient.mk (bc.φ₀₁ z) := rfl

/-- **The relative `H¹` commutes with base change**: `H¹(G) → H¹(G')` is a base change along
`R → S`. No flatness: `H¹` of a two-chart cover is a cokernel. -/
theorem isBaseChange_H1Map (bc : G.BaseChange G') : IsBaseChange S bc.H1Map :=
  isBaseChange_quotientMap bc.isBaseChange _ _ bc.map_range_cech bc.range_cech_le

/-- `S ⊗_R H¹(G) ≅ H¹(G')`. -/
def H1Equiv (bc : G.BaseChange G') : S ⊗[R] G.H1 ≃ₗ[S] G'.H1 :=
  bc.isBaseChange_H1Map.equiv

@[simp] theorem H1Equiv_tmul (bc : G.BaseChange G') (c : S) (x : G.H1) :
    bc.H1Equiv (c ⊗ₜ x) = c • bc.H1Map x :=
  bc.isBaseChange_H1Map.equiv_tmul c x

/-- Finiteness of `H¹` passes to a base change. -/
theorem finite_H1 (bc : G.BaseChange G') [Module.Finite R G.H1] : Module.Finite S G'.H1 :=
  Module.Finite.equiv bc.H1Equiv

end BaseChange

end BaseChange

section Fibre

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module R[X] M₀]
  [AddCommGroup M₁] [Module R[X] M₁] [AddCommGroup M₀₁] [Module R[T;T⁻¹] M₀₁]
  [Module R M₀] [IsScalarTower R R[X] M₀] [Module R M₁] [IsScalarTower R R[X] M₁]
  [Module R M₀₁] [IsScalarTower R R[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module K[X] N₀]
  [AddCommGroup N₁] [Module K[X] N₁] [AddCommGroup N₀₁] [Module K[T;T⁻¹] N₀₁]
  [Module K N₀] [IsScalarTower K K[X] N₀] [Module K N₁] [IsScalarTower K K[X] N₁]
  [Module K N₀₁] [IsScalarTower K K[T;T⁻¹] N₀₁]
  [Module R N₀₁] [IsScalarTower R K N₀₁]

/-- **The locus where the fibre `H¹` is not zero is the support of the relative `H¹`.** For a
field `K` over `R` (a `K`-point of `Spec R`) and a sheaf `G'` on `ℙ¹_K` that is the base change
of `G`: `H¹(G') ≠ 0` iff the point (the kernel of `R → K`) is in the support of the finite
`R`-module `H¹(G)`, a closed subset of `Spec R` (`isClosed_support_H1`). -/
theorem BaseChange.nontrivial_H1_iff {G : LineGluing R M₀ M₁ M₀₁} {G' : LineGluing K N₀ N₁ N₀₁}
    (bc : G.BaseChange G') [Module.Finite R G.H1] :
    Nontrivial G'.H1 ↔
      (⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Module.support R G.H1 := by
  rw [← nontrivial_field_tensor_iff (K := K)]
  exact bc.H1Equiv.nontrivial_congr.symm

end Fibre

end LineGluing

end AbelianPetri.Spectral
