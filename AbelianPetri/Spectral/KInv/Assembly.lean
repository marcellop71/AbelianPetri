/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PicZeroFamily
import AbelianPetri.Spectral.KInv.EigenDivisor
import AbelianPetri.Spectral.KInv.Stabiliser

/-!
# Invariant divisors have class divisible by `n` (route 1E, steps T4, T6, T7, T8)

`X` an abelian surface over `ℂ`, `L` ample with `h⁰(L) = n ≥ 2` and `NS(X) = ℤ[L]` (the standing
hypotheses `hdim`, `hamp`, `hn`, `hh0`, `hNS`), `K(L) = klSubgroup X L`,
`e_L = klPairing X L` the commutator pairing of `Pairing.lean`.

## Hypotheses named here (not proved here)

* `MembersIntegral X L`: every nonzero section of `L` has an integral zero scheme (true under
  `hNS`; the form `Stabiliser.lean` consumes).
* `PTorsionInvariantDivisible X L` (the consequence of Lemma A, T5): for a prime `p`, an
  invertible `N` with `[N] ≡ j [L]` modulo `Pic⁰` and a nonzero section of `N` whose zero scheme
  is invariant under the translations by all of `X[p]`: `p² ∣ j`. The zero scheme is NOT assumed
  reduced. Only the following consequence is used (`PTorsionInvariantDivisible.powerNotInvariant`):
  `PTorsionPowerNotInvariant X L`, no nonzero section of `L^{⊗ p}` has an `X[p]`-invariant zero
  scheme.
* `KL.OrderChiLower X L` (`|K(L)| ≥ χ(L)²`, `KLGroup.lean`): the project has it from further
  open points only (`OpenPoints.openKLOrderChiLower_of_…`), so it is a hypothesis here. The
  upper bound `|K(L)| ≤ n²` is proved here (`card_klSubgroup`).

## Proved here

* `torsionSubgroup X p` (`X[p]`, the `ℂ`-points `a` with `a ^ p = 1`) and
  `card_torsionSubgroup`: **`|X[p]| = p⁴`** on an abelian surface, for `p ≠ 0` (Stacks: `[p]` is
  finite locally free of rank `p ^ (2 dim X)` and étale).
* `finiteDimensional_H0_of_isInvertible`: `H⁰(X, M)` is finite-dimensional for every invertible
  `M`.
* `card_isotropic_dvd` (T3′ with T1): an isotropic subgroup of `K(L)` has order dividing `n`.
* `card_klSubgroup`: `|K(L)| = n²`, from `|K(L)| ≥ n²` and a maximal isotropic subgroup.
* `nondegenerate_klPairing` (**T4**): `e_L` is non-degenerate.
* `not_torsionSubgroup_le_klSubgroup` (**T6, Lemma B**): `X[p] ⊄ K(L)` for every prime `p`.
* `card_torsion_klSubgroup_le`: `|K(L)[p]| ≤ p³`; `exponent_klSubgroup`,
  `exists_orderOf_klPairing_eq` (**T7**): the exponent of `K(L)` is `n` and `e_L` takes a value
  of order exactly `n`.
* `klPairing_zpow_eq_one_of_invariant` (**T2**, all integers `k′`): if `[N] ≡ k′ [L]` modulo
  `Pic⁰` and a nonzero section of `N` has a `K(L)`-invariant zero scheme, then `e_L ^ k′ = 1`.
  For `k′ ≥ 2` this is `commPairing_pow_eq_one_of_invariant`, for `k′ = 1`
  `commPairing_eq_one_of_invariant_pullback`, and for `k′ ≤ 0`: `N ⊗ L^{⊗ (1 - k′)} ≅ t_w^* L`
  and `e_N = 1`.
* `KLInvariantDivisible X L n` and `klInvariantDivisible` (**T8**): under the three hypotheses
  above, for every invertible `N` with `[N] ≡ k′ [L]` modulo `Pic⁰` and every nonzero section of
  `N` whose zero scheme is invariant under the translations by all of `K(L)`: `n ∣ k′`.

## Not proved here

* The three hypotheses above.
* Nothing is said about divisors that are not given as the zero scheme of a section of an
  invertible module (on `X`, locally factorial, every effective Cartier divisor is one).
* `K(L) ≅ (ℤ/n)²` is not stated, only the exponent and the order.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.KInv

/-! ### Group theory -/

section GroupTheory

variable {G : Type*} [Group G]

/-- A subgroup `A` of order `p⁴` not contained in `K` meets `K` in at most `p³` elements. -/
theorem card_inf_le_of_not_le (A K : Subgroup G) {p : ℕ} (hp : p.Prime)
    (hA : Nat.card A = p ^ 4) (h : ¬ A ≤ K) : Nat.card (A ⊓ K : Subgroup G) ≤ p ^ 3 := by
  have hfin : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact (pow_pos hp.pos 4).ne')
  have hd : Nat.card (A ⊓ K : Subgroup G) ∣ p ^ 4 := hA ▸ Subgroup.card_dvd_of_le inf_le_left
  obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow hp).1 hd
  rcases Nat.lt_or_ge i 4 with h4 | h4
  · rw [hc]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · exfalso
    have hi4 : i = 4 := le_antisymm hi h4
    have heq : A ⊓ K = A :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hc, hi4, hA])
    exact h (heq ▸ inf_le_right)

/-- The `p`-torsion of `Additive K` injects into `A ⊓ K`, `A` a subgroup containing every
element of `G` killed by `p`. -/
theorem card_torsion_additive_le (A K : Subgroup G) [Finite A] {p : ℕ}
    (hA : ∀ a : G, a ^ p = 1 → a ∈ A) :
    Nat.card {x : Additive K // p • x = 0} ≤ Nat.card (A ⊓ K : Subgroup G) := by
  have hfin : Finite (A ⊓ K : Subgroup G) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : A ⊓ K ≤ A))
  have hpow : ∀ x : {x : Additive K // p • x = 0}, ((x.1.toMul : K) : G) ^ p = 1 := fun x => by
    have h : (x.1.toMul : K) ^ p = 1 := x.2
    rw [← Subgroup.coe_pow, h, Subgroup.coe_one]
  refine Nat.card_le_card_of_injective
    (fun x => (⟨((x.1.toMul : K) : G), hA _ (hpow x), (x.1.toMul : K).2⟩ : (A ⊓ K : Subgroup G)))
    fun x y hxy => ?_
  have h : ((x.1.toMul : K) : G) = ((y.1.toMul : K) : G) :=
    congrArg (fun z : (A ⊓ K : Subgroup G) => (z : G)) hxy
  exact Subtype.ext (Additive.toMul.injective (Subtype.ext h))

end GroupTheory

/-! ### The `p`-torsion points of an abelian surface -/

section Torsion

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`X[p]`**: the `ℂ`-points killed by `p`. -/
def torsionSubgroup (p : ℕ) : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) where
  carrier := {a | a ^ p = 1}
  one_mem' := one_pow p
  mul_mem' := by
    intro a b ha hb
    change (a * b) ^ p = 1
    have ha' : a ^ p = 1 := ha
    have hb' : b ^ p = 1 := hb
    rw [(show Commute a b from point_mul_comm X a b).mul_pow, ha', hb', mul_one]
  inv_mem' := by
    intro a ha
    change a⁻¹ ^ p = 1
    have ha' : a ^ p = 1 := ha
    rw [inv_pow, ha', inv_one]

variable {X} in
theorem mem_torsionSubgroup {p : ℕ} {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} :
    a ∈ torsionSubgroup X p ↔ a ^ p = 1 := Iff.rfl

/-- **`|X[p]| = p⁴`** on an abelian surface: multiplication by `p` is finite étale of degree
`p⁴`, so its fibre over the origin has `p⁴` points. -/
theorem card_torsionSubgroup (hdim : topologicalKrullDim X.left = 2) {p : ℕ} (hp : p ≠ 0) :
    Nat.card (torsionSubgroup X p) = p ^ 4 := by
  have hg : Stacks.Groupoids.abelianVarietyDimension X = 2 := by
    have h := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension X
    rw [hdim] at h
    exact_mod_cast h.symm
  have hp' : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp
  have hu : IsUnit (((p : ℤ) : ℂ)) := by
    rw [isUnit_iff_ne_zero]
    exact_mod_cast hp
  let β : X ⟶ X := (𝟙 X : X ⟶ X) ^ (p : ℤ)
  have hrank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank β.left (p ^ 4) := by
    have := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id_left_of_hasTheoremOfTheCube X
      Stacks.Cube.hasTheoremOfTheCube (p : ℤ) hp'
    rw [hg, Int.natAbs_natCast] at this
    exact this
  have het : Etale β.left := Stacks.Groupoids.etale_zpow_id_left_of_isUnit X (p : ℤ) hu
  have hpb := IsPullback.of_hasPullback β.left (η[X]).left
  have hrank' : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (pullback.snd β.left (η[X]).left) (p ^ 4) :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback hpb
  have hetK : Etale (pullback.snd β.left (η[X]).left) := inferInstance
  have hcard := (Nat.card_congr (Stacks.Groupoids.pullbackKernelPointsEquiv β (η[X]))).trans
    (Stacks.Morphisms.card_sections_of_etale_of_isAlgClosed _ _ hrank' hetK)
  have hone : (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) = η[X] := by
    rw [CategoryTheory.Hom.one_def]
    change (𝟙 (Over.mk (𝟙 (Spec (.of ℂ)))) ≫ η[X]) = η[X]
    exact Category.id_comp _
  have hβ : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ≫ β = a ^ p := fun a => by
    change a ≫ (𝟙 X : X ⟶ X) ^ (p : ℤ) = _
    rw [GrpObj.comp_zpow, Category.comp_id, zpow_natCast]
  rw [← hcard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  change a ^ p = 1 ↔ a ≫ β = η[X]
  rw [hβ, hone]

end Torsion

/-! ### The named hypotheses and the statement -/

section Statements

open LengthBoundProof BasePointsClosedProof KLVanish DegDiv ExceptionalCurveContraction
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta TranslateUnique IncidenceAction

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **Every member of `|L|` is integral**: the zero scheme of every nonzero section of `L` is an
integral scheme. True when `NS(X) = ℤ[L]`; a hypothesis here. -/
def MembersIntegral : Prop :=
  ∀ s : Γ(L, ⊤), s ≠ 0 → IsIntegral (zeroScheme X.left L s).subscheme

/-- **The consequence of Lemma A (T5)**: for a prime `p`, if `[N] ≡ j [L]` modulo `Pic⁰` and a
nonzero section of `N` has a zero scheme (reduced or not) invariant under the translations by all
of `X[p]`, then `p² ∣ j`. A hypothesis here. -/
def PTorsionInvariantDivisible : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N] (j : ℤ),
    cls N - j • cls L ∈ Faltings.picZero ℂ X → ∀ s : Γ(N, ⊤), s ≠ 0 →
    (∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ p = 1 →
      (zeroScheme X.left N s).comap (translate X a).left = zeroScheme X.left N s) →
    (p : ℤ) ^ 2 ∣ j

/-- **What T6 uses of Lemma A**: for a prime `p`, no nonzero section of `L^{⊗ p}` has a zero
scheme invariant under the translations by all of `X[p]`. -/
def PTorsionPowerNotInvariant : Prop :=
  ∀ p : ℕ, p.Prime → ∀ s : Γ(tensNat L (p - 1), ⊤), s ≠ 0 →
    ¬ ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ p = 1 →
      (zeroScheme X.left (tensNat L (p - 1)) s).comap (translate X a).left =
        zeroScheme X.left (tensNat L (p - 1)) s

/-- **(K-inv).** For every invertible `N` with `[N] ≡ k′ [L]` modulo `Pic⁰` and every nonzero
section of `N` whose zero scheme is invariant under the translations by all of `K(L)`:
`n ∣ k′`. -/
def KLInvariantDivisible (n : ℕ) : Prop :=
  ∀ (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N] (k' : ℤ),
    cls N - k' • cls L ∈ Faltings.picZero ℂ X → ∀ s : Γ(N, ⊤), s ≠ 0 →
    (∀ a ∈ klSubgroup X L,
      (zeroScheme X.left N s).comap (translate X a).left = zeroScheme X.left N s) →
    (n : ℤ) ∣ k'

variable {X L}

/-- The form of Lemma A used in T6 follows from its general form: `[L^{⊗ p}] = p [L]` and
`p² ∤ p`. -/
theorem PTorsionInvariantDivisible.powerNotInvariant (h : PTorsionInvariantDivisible X L) :
    PTorsionPowerNotInvariant X L := by
  intro p hp s hs hinv
  have hcls : cls (tensNat L (p - 1)) - (p : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
    rw [cls_tensNat, Nat.sub_add_cancel hp.one_le, natCast_zsmul, sub_self]
    exact zero_mem _
  have hd : (p : ℤ) ^ 2 ∣ (p : ℤ) := h p hp (tensNat L (p - 1)) p hcls s hs hinv
  have hd' : p ^ 2 ∣ p := by exact_mod_cast hd
  have hle := Nat.le_of_dvd hp.pos hd'
  have h2 := hp.two_le
  nlinarith

end Statements

/-! ### T4, T6, T7, T8 -/

section Main

open LengthBoundProof BasePointsClosedProof KLVanish DegDiv ExceptionalCurveContraction
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta TranslateUnique IncidenceAction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- `H⁰(X, M)` is finite-dimensional for every invertible `M` (`X` is proper). -/
theorem finiteDimensional_H0_of_isInvertible (M : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left M] : FiniteDimensional ℂ (H0 X M) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hc : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left M
  have := finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom M 0
  exact (GenericAlg.h0EquivGlobalSections X M).finiteDimensional

/-- **T6 (Lemma B): `X[p] ⊄ K(L)`** for a prime `p`. Otherwise `e_{L^p} = e_L^p` would be trivial
on `X[p]`, and some nonzero section of `L^{⊗ p}` would have an `X[p]`-invariant zero scheme. -/
theorem not_torsionSubgroup_le_klSubgroup [Nontrivial (H0 X L)]
    (hA : PTorsionPowerNotInvariant X L) {p : ℕ} (hp : p.Prime) :
    ¬ torsionSubgroup X p ≤ klSubgroup X L := by
  intro hle
  have hfd := finiteDimensional_H0_of_isInvertible (X := X) (tensNat L (p - 1))
  have htriv : ∀ a b : Additive (torsionSubgroup X p),
      commPairing (tensNat L (p - 1)) (le_klSubgroup_tensNat hle (p - 1)) a b = 1 := by
    intro a b
    have ha : p • a = 0 := by
      refine Additive.toMul.injective (Subtype.ext ?_)
      change ((a.toMul : torsionSubgroup X p) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) ^ p = 1
      exact a.toMul.2
    rw [commPairing_tensNat hle (p - 1) a b, Nat.sub_add_cancel hp.one_le,
      ← AltPairing.nsmul_left, ha, AltPairing.zero_left]
  obtain ⟨s, hs, hinv⟩ :=
    (exists_invariant_section_iff (le_klSubgroup_tensNat hle (p - 1))).1 htriv
  exact hA p hp s hs fun a ha => hinv ⟨a, ha⟩

/-- **T2, all integers.** If `[N] ≡ k′ [L]` modulo `Pic⁰` and a nonzero section of `N` has a zero
scheme invariant under `K(L)`, then `e_L ^ k′ = 1`. -/
theorem klPairing_zpow_eq_one_of_invariant [Nontrivial (H0 X L)]
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N] (k' : ℤ)
    (hcls : cls N - k' • cls L ∈ Faltings.picZero ℂ X) (s : Γ(N, ⊤)) (hs : s ≠ 0)
    (hinv : ∀ a ∈ klSubgroup X L,
      (zeroScheme X.left N s).comap (translate X a).left = zeroScheme X.left N s)
    (a b : Additive (klSubgroup X L)) : klPairing X L a b ^ k' = 1 := by
  obtain ⟨w, hw⟩ := PicZeroFamily.exists_phi_eq_of_mem hdim L hamp hNS _ hcls
  have hPB : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X w).left).obj L) := isInvertible_pullbackObj _ L
  have hpb : cls ((Scheme.Modules.pullback (translate X w).left).obj L) =
      cls N - k' • cls L + cls L := by
    have h := hw
    rw [phi_eq] at h
    rw [← schemePullbackClass_cls (translate X w).left L]
    exact eq_add_of_sub_eq h
  have hs' : (show H0 X N from s) ≠ 0 := hs
  have hinv' : ∀ x : klSubgroup X L, (zeroIdeal (show H0 X N from s)).comap
      (translate X (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left = zeroIdeal (show H0 X N from s) :=
    fun x => hinv x x.2
  obtain h | h | h : k' ≤ 0 ∨ k' = 1 ∨ 2 ≤ k' := by omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k' = -(m : ℤ) := ⟨k'.natAbs, by omega⟩
    have hNt : Nontrivial (H0 X N) := ⟨⟨_, 0, hs'⟩⟩
    have hKN : klSubgroup X L ≤ klSubgroup X N := fun x hx =>
      stabiliser_le_klSubgroup N s hs (hinv x hx)
    have hPBt : Nontrivial (H0 X ((Scheme.Modules.pullback (translate X w).left).obj L)) :=
      (translates_transOp w (Iso.refl _)).nontrivial
    have hT : Stacks.Ample.IsInvertibleModule X.left (tens X.left N (tensNat L m)) :=
      KernelsDet.isInvertibleModule_tens _ _
    have hc : cls (tens X.left N (tensNat L m)) =
        cls ((Scheme.Modules.pullback (translate X w).left).obj L) := by
      rw [hpb, KernelsDet.cls_tens, cls_tensNat, ← natCast_zsmul]
      push_cast
      module
    obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq hc
    have hL : klSubgroup X L ≤ klSubgroup X L := le_refl _
    have h1 := commPairing_tens hKN (le_klSubgroup_tensNat hL m) a b
    have h2 := commPairing_tensNat hL m a b
    have h3 : commPairing N hKN a b = 1 :=
      commPairing_eq_one_of_invariant hKN hs' (hinv' a.toMul) (hinv' b.toMul)
    have h4 := commPairing_pullback hL w a b
    have h5 := commPairing_congr e (le_klSubgroup_tens hKN (le_klSubgroup_tensNat hL m))
      (le_klSubgroup_pullback hL w) a b
    have h6 : klPairing X L a b ^ m * klPairing X L a b = 1 * klPairing X L a b := by
      rw [one_mul, ← pow_succ, ← h2, ← one_mul (commPairing (tensNat L m) _ a b), ← h3, ← h1,
        ← h5, h4]
    rw [zpow_neg, zpow_natCast, mul_right_cancel h6, inv_one]
  · subst h
    have hc : cls ((Scheme.Modules.pullback (translate X w).left).obj L) = cls N := by
      rw [hpb, one_smul, sub_add_cancel]
    obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq hc
    rw [zpow_one]
    exact commPairing_eq_one_of_invariant_pullback (le_refl _) w e hs' hinv' a b
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k' = (m : ℤ) + 2 := ⟨(k' - 2).toNat, by omega⟩
    have hT : Stacks.Ample.IsInvertibleModule X.left (tens X.left (tensNat L m)
        ((Scheme.Modules.pullback (translate X w).left).obj L)) :=
      KernelsDet.isInvertibleModule_tens _ _
    have hc : cls (tens X.left (tensNat L m)
        ((Scheme.Modules.pullback (translate X w).left).obj L)) = cls N := by
      rw [KernelsDet.cls_tens, cls_tensNat, hpb, ← natCast_zsmul]
      push_cast
      module
    obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq hc
    have h := commPairing_pow_eq_one_of_invariant (le_refl (klSubgroup X L)) m w e hs' hinv' a b
    rw [show ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact h

variable (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS in
/-- `K(L)` is finite. -/
theorem finite_klSubgroup : Finite (klSubgroup X L) :=
  (openKLFinite X hdim L hamp n hn hh0 hNS : (KL.kernelSet X L).Finite).to_subtype

include hdim hamp hn hh0 hNS in
/-- **Isotropic subgroups of `K(L)` have order dividing `n`** (T1 and T3′). -/
theorem card_isotropic_dvd [Nontrivial (H0 X L)] (hInt : MembersIntegral X L)
    (T : AddSubgroup (Additive (klSubgroup X L))) (hT : (klPairing X L).IsIsotropic T) :
    Nat.card T ∣ n := by
  have hfd : FiniteDimensional ℂ (H0 X L) := finiteDimensional_H0 (by omega) hh0
  obtain ⟨s, hs, hinv⟩ := exists_invariant_section (le_refl (klSubgroup X L)) T hT
  have := hInt s hs
  have hH' : ∀ h ∈ (AddSubgroup.toSubgroup' T).map (klSubgroup X L).subtype,
      (zeroScheme X.left L s).comap (translate X h).left = zeroScheme X.left L s := by
    rintro _ ⟨x, hx, rfl⟩
    exact hinv x hx
  have hcard : Nat.card ((AddSubgroup.toSubgroup' T).map (klSubgroup X L).subtype) =
      Nat.card T := by
    rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)]
    exact Nat.card_congr (Additive.ofMul.subtypeEquiv fun _ => Iff.rfl)
  obtain ⟨-, hd, -⟩ := card_dvd_of_preserves L hdim hamp n hn hh0 hNS s hs _ hH'
  rwa [hcard] at hd

include hdim hamp hn hh0 hNS in
/-- **`|K(L)| = n²`**, from `|K(L)| ≥ n²`: a maximal isotropic subgroup `H` is its own
orthogonal, so `|K(L)| ≤ |H|²`, and `|H| ∣ n`. -/
theorem card_klSubgroup [Nontrivial (H0 X L)] (hInt : MembersIntegral X L)
    (hK : KL.OrderChiLower X L) : Nat.card (Additive (klSubgroup X L)) = n ^ 2 := by
  have hfin := finite_klSubgroup L hdim hamp n hn hh0 hNS
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH, -⟩ := (klPairing X L).exists_isMax_ge (S := ⊥) fun x hx y _ => by
      rw [AddSubgroup.mem_bot.1 hx]
      exact AltPairing.zero_left _ y
    have h1 := (klPairing X L).card_le_perp H
    rw [(klPairing X L).perp_eq_of_isMax hH] at h1
    have h2 : Nat.card H ≤ n :=
      Nat.le_of_dvd (by omega) (card_isotropic_dvd L hdim hamp n hn hh0 hNS hInt H hH.1)
    calc Nat.card (Additive (klSubgroup X L)) ≤ Nat.card H * Nat.card H := h1
      _ ≤ n * n := Nat.mul_le_mul h2 h2
      _ = n ^ 2 := (sq n).symm
  · obtain ⟨S, hS, hc⟩ := hK
    have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
    rw [hχ, Int.natAbs_natCast] at hc
    have hfinK : (KL.kernelSet X L).Finite := openKLFinite X hdim L hamp n hn hh0 hNS
    have h3 : S.card ≤ (KL.kernelSet X L).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hS hfinK
    exact hc.trans h3

include hdim hamp hn hh0 hNS in
/-- **T4: the commutator pairing on `K(L)` is non-degenerate.** -/
theorem nondegenerate_klPairing [Nontrivial (H0 X L)] (hInt : MembersIntegral X L)
    (hK : KL.OrderChiLower X L) : (klPairing X L).Nondegenerate := by
  have hfin : Finite (Additive (klSubgroup X L)) := finite_klSubgroup L hdim hamp n hn hh0 hNS
  exact ((klPairing X L).nondegenerate_of_card_isotropic_dvd
    (card_klSubgroup L hdim hamp n hn hh0 hNS hInt hK)
    fun H hH => card_isotropic_dvd L hdim hamp n hn hh0 hNS hInt H hH).1

include hdim in
/-- **`|K(L)[p]| ≤ p³`** for a prime `p`: `|X[p]| = p⁴` and `X[p] ⊄ K(L)`. -/
theorem card_torsion_klSubgroup_le [Nontrivial (H0 X L)] (hA : PTorsionPowerNotInvariant X L)
    {p : ℕ} (hp : p.Prime) :
    Nat.card {x : Additive (klSubgroup X L) // p • x = 0} ≤ p ^ 3 := by
  have hcard := card_torsionSubgroup X hdim hp.ne_zero
  have hfin : Finite (torsionSubgroup X p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hp.pos 4).ne')
  exact (card_torsion_additive_le (torsionSubgroup X p) (klSubgroup X L) fun _ ha => ha).trans
    (card_inf_le_of_not_le _ _ hp hcard (not_torsionSubgroup_le_klSubgroup L hA hp))

include hdim hamp hn hh0 hNS in
/-- **T7: the exponent of `K(L)` is `n`.** -/
theorem exponent_klSubgroup [Nontrivial (H0 X L)] (hInt : MembersIntegral X L)
    (hA : PTorsionPowerNotInvariant X L) (hK : KL.OrderChiLower X L) :
    AddMonoid.exponent (Additive (klSubgroup X L)) = n := by
  have hfin : Finite (Additive (klSubgroup X L)) := finite_klSubgroup L hdim hamp n hn hh0 hNS
  exact (klPairing X L).exponent_eq_of_card_torsion_le
    (nondegenerate_klPairing L hdim hamp n hn hh0 hNS hInt hK)
    (card_klSubgroup L hdim hamp n hn hh0 hNS hInt hK)
    fun p hp => card_torsion_klSubgroup_le L hdim hA hp

include hdim hamp hn hh0 hNS in
/-- **T7: the commutator pairing takes a value of order exactly `n`.** -/
theorem exists_orderOf_klPairing_eq [Nontrivial (H0 X L)] (hInt : MembersIntegral X L)
    (hA : PTorsionPowerNotInvariant X L) (hK : KL.OrderChiLower X L) :
    ∃ x y : Additive (klSubgroup X L), orderOf (klPairing X L x y) = n := by
  have hfin : Finite (Additive (klSubgroup X L)) := finite_klSubgroup L hdim hamp n hn hh0 hNS
  exact (klPairing X L).exists_orderOf_eq_of_card_torsion_le
    (nondegenerate_klPairing L hdim hamp n hn hh0 hNS hInt hK)
    (card_klSubgroup L hdim hamp n hn hh0 hNS hInt hK)
    fun p hp => card_torsion_klSubgroup_le L hdim hA hp

include hdim hamp hn hh0 hNS in
/-- **T8, from the weak form of Lemma A.** -/
theorem klInvariantDivisible_of_powerNotInvariant (hInt : MembersIntegral X L)
    (hA : PTorsionPowerNotInvariant X L) (hK : KL.OrderChiLower X L) :
    KLInvariantDivisible X L n := by
  intro N _ k' hcls s hs hinv
  have hnt : Nontrivial (H0 X L) := nontrivial_H0 (by omega) hh0
  obtain ⟨x, y, hxy⟩ := exists_orderOf_klPairing_eq L hdim hamp n hn hh0 hNS hInt hA hK
  have h := klPairing_zpow_eq_one_of_invariant L hdim hamp hNS N k' hcls s hs hinv x y
  rw [← hxy]
  exact orderOf_dvd_iff_zpow_eq_one.2 h

include hdim hamp hn hh0 hNS in
/-- **T8: (K-inv).** `X` an abelian surface, `L` ample with `h⁰(L) = n ≥ 2` and `NS(X) = ℤ[L]`.
If every member of `|L|` is integral, Lemma A holds and `|K(L)| ≥ n²`, then every effective
divisor invariant under `K(L)` has class `k′ [L]` modulo `Pic⁰` with `n ∣ k′`. -/
theorem klInvariantDivisible (hInt : MembersIntegral X L)
    (hA : PTorsionInvariantDivisible X L) (hK : KL.OrderChiLower X L) :
    KLInvariantDivisible X L n :=
  klInvariantDivisible_of_powerNotInvariant L hdim hamp n hn hh0 hNS hInt hA.powerNotInvariant hK

end Main

end AbelianPetri.Spectral.KInv
