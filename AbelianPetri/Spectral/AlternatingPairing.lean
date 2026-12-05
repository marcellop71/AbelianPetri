/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Index

/-!
# Alternating pairings on finite abelian groups

Let `K` be a finite commutative group, written additively, and `e : K → K → ℂˣ` a bimultiplicative
alternating pairing, packaged as `AltPairing K` (build one from a plain function with
`AltPairing.mk e h₁ h₂ h₃`). A subgroup is *isotropic* if `e` is trivial on it, the *radical* is
`{x | ∀ y, e x y = 1}` and `e` is *non-degenerate* if the radical is trivial.

## Main results

* `AltPairing.nondegenerate_of_card_isotropic_le`: if `|K| = n ^ 2` and every isotropic subgroup
  has at most `n` elements, then `e` is non-degenerate and every maximal isotropic subgroup has
  exactly `n` elements.
* `AltPairing.exists_orderOf_eq_exponent`: a non-degenerate pairing takes a value whose order is the
  exponent of `K`.
* `AltPairing.exponent_eq_of_card_torsion_le`: if `e` is non-degenerate, `|K| = n ^ 2` and every
  `p`-torsion subgroup has at most `p ^ 3` elements, the exponent of `K` is `n`
  (so, by the previous result, some `e x y` has order exactly `n`:
  `AltPairing.exists_orderOf_eq_of_card_torsion_le`). The proof splits off the block
  `S = ⟨x, y⟩` of order `N ^ 2` (`exists_split`, `card_eq_mul_perp`) and counts `p`-torsion in
  `S` and in `S^⊥` (`torsion_card_ge`).
-/

namespace AbelianPetri.Spectral

/-- A bimultiplicative alternating pairing on an additive commutative group. -/
structure AltPairing (K : Type*) [AddCommGroup K] where
  /-- The value `e x y` of the pairing. -/
  toFun : K → K → ℂˣ
  /-- Multiplicativity in the first variable. -/
  map_add_left : ∀ x y z, toFun (x + y) z = toFun x z * toFun y z
  /-- Multiplicativity in the second variable. -/
  map_add_right : ∀ x y z, toFun x (y + z) = toFun x y * toFun x z
  /-- The pairing is alternating. -/
  alt : ∀ x, toFun x x = 1

namespace AltPairing

variable {K : Type*} [AddCommGroup K] (P : AltPairing K)

instance : CoeFun (AltPairing K) (fun _ => K → K → ℂˣ) := ⟨toFun⟩

theorem zero_left (y : K) : P 0 y = 1 := by
  have h := P.map_add_left 0 0 y
  simpa using h

theorem zero_right (x : K) : P x 0 = 1 := by
  have h := P.map_add_right x 0 0
  simpa using h

theorem neg_left (x y : K) : P (-x) y = (P x y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.map_add_left, neg_add_cancel, P.zero_left]

theorem neg_right (x y : K) : P x (-y) = (P x y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.map_add_right, neg_add_cancel, P.zero_right]

/-- The pairing in the first variable, as a homomorphism. -/
def leftHom (y : K) : Multiplicative K →* ℂˣ where
  toFun x := P x.toAdd y
  map_one' := P.zero_left y
  map_mul' _ _ := P.map_add_left _ _ _

/-- The pairing in the second variable, as a homomorphism. -/
def rightHom (x : K) : Multiplicative K →* ℂˣ where
  toFun y := P x y.toAdd
  map_one' := P.zero_right x
  map_mul' _ _ := P.map_add_right _ _ _

theorem zsmul_left (m : ℤ) (x y : K) : P (m • x) y = P x y ^ m := by
  have := map_zpow (P.leftHom y) (Multiplicative.ofAdd x) m
  simpa [leftHom] using this

theorem zsmul_right (m : ℤ) (x y : K) : P x (m • y) = P x y ^ m := by
  have := map_zpow (P.rightHom x) (Multiplicative.ofAdd y) m
  simpa [rightHom] using this

theorem mul_swap (x y : K) : P x y * P y x = 1 := by
  have h := P.alt (x + y)
  rw [P.map_add_left, P.map_add_right, P.map_add_right, P.alt, P.alt] at h
  simpa using h

theorem swap_eq (x y : K) : P y x = (P x y)⁻¹ :=
  eq_inv_of_mul_eq_one_right (P.mul_swap x y)

/-- The orthogonal of a subgroup `S`: the points pairing trivially with all of `S`. -/
def perp (S : AddSubgroup K) : AddSubgroup K where
  carrier := {x | ∀ y ∈ S, P x y = 1}
  zero_mem' := fun y _ => P.zero_left y
  add_mem' := by
    intro a b ha hb y hy
    rw [P.map_add_left, ha y hy, hb y hy, one_mul]
  neg_mem' := by
    intro a ha y hy
    rw [P.neg_left, ha y hy, inv_one]

theorem mem_perp {S : AddSubgroup K} {x : K} : x ∈ P.perp S ↔ ∀ y ∈ S, P x y = 1 := Iff.rfl

theorem mem_perp_swap {S : AddSubgroup K} {x : K} : x ∈ P.perp S ↔ ∀ y ∈ S, P y x = 1 := by
  refine forall₂_congr fun y _ => ?_
  rw [P.swap_eq, inv_eq_one]

/-- The radical: the points pairing trivially with everything. -/
def radical : AddSubgroup K := P.perp ⊤

theorem mem_radical {x : K} : x ∈ P.radical ↔ ∀ y, P x y = 1 := by
  simp [radical, mem_perp]

/-- A subgroup is isotropic if the pairing is trivial on it. -/
def IsIsotropic (S : AddSubgroup K) : Prop := ∀ x ∈ S, ∀ y ∈ S, P x y = 1

/-- A maximal isotropic subgroup. -/
def IsMaxIsotropic (S : AddSubgroup K) : Prop :=
  P.IsIsotropic S ∧ ∀ T, P.IsIsotropic T → S ≤ T → T = S

/-- The pairing is non-degenerate: its radical is trivial. -/
def Nondegenerate : Prop := P.radical = ⊥

theorem nondegenerate_iff : P.Nondegenerate ↔ ∀ x, (∀ y, P x y = 1) → x = 0 := by
  simp only [Nondegenerate, radical, AddSubgroup.eq_bot_iff_forall, mem_perp,
    AddSubgroup.mem_top, true_imp_iff]

theorem isIsotropic_iff_le_perp {S : AddSubgroup K} : P.IsIsotropic S ↔ S ≤ P.perp S :=
  ⟨fun h x hx y hy => h x hx y hy, fun h _ hx y hy => h hx y hy⟩

theorem perp_eq_of_isMax {H : AddSubgroup K} (hH : P.IsMaxIsotropic H) : P.perp H = H := by
  refine le_antisymm ?_ ((P.isIsotropic_iff_le_perp).1 hH.1)
  intro x hx
  have hiso : P.IsIsotropic (H ⊔ AddSubgroup.zmultiples x) := by
    intro a ha b hb
    obtain ⟨h, hh, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 ha
    obtain ⟨h', hh', z', hz', rfl⟩ := AddSubgroup.mem_sup.1 hb
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    obtain ⟨m', rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz'
    have h1 : P h x = 1 := (P.mem_perp_swap.1 hx) h hh
    have h2 : P x h' = 1 := hx h' hh'
    rw [P.map_add_left, P.map_add_right, P.map_add_right, P.zsmul_right, P.zsmul_left,
      P.zsmul_left, P.zsmul_right, P.alt, hH.1 h hh h' hh', h1, h2]
    simp
  have := hH.2 _ hiso le_sup_left
  rw [← this]
  exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x)

theorem radical_le_of_isMax {H : AddSubgroup K} (hH : P.IsMaxIsotropic H) : P.radical ≤ H := by
  rw [← P.perp_eq_of_isMax hH]
  intro x hx y _
  exact (P.mem_radical.1 hx) y

theorem exists_isMax_ge [Finite K] {S : AddSubgroup K} (hS : P.IsIsotropic S) :
    ∃ H, P.IsMaxIsotropic H ∧ S ≤ H := by
  obtain ⟨H, ⟨hH, hSH⟩, hmin⟩ :=
    wellFounded_gt.has_min {T : AddSubgroup K | P.IsIsotropic T ∧ S ≤ T} ⟨S, hS, le_rfl⟩
  refine ⟨H, ⟨hH, fun T hT hHT => ?_⟩, hSH⟩
  by_contra hne
  exact hmin T ⟨hT, hSH.trans hHT⟩ (lt_of_le_of_ne hHT (Ne.symm hne))

/-- The character `y ↦ e x y` of a subgroup `S`, with values in `ℂ`. -/
noncomputable def charOf (S : AddSubgroup K) (x : K) : AddChar S ℂ where
  toFun y := ((P x (y : K) : ℂˣ) : ℂ)
  map_zero_eq_one' := by simp [P.zero_right]
  map_add_eq_mul' a b := by simp [P.map_add_right]

theorem charOf_apply (S : AddSubgroup K) (x : K) (y : S) :
    P.charOf S x y = ((P x (y : K) : ℂˣ) : ℂ) := rfl

/-- `x ↦ (y ↦ e x y)` as a homomorphism to the characters of `S`. -/
noncomputable def charHom (S : AddSubgroup K) : K →+ AddChar S ℂ where
  toFun := P.charOf S
  map_zero' := by
    ext y
    simp [charOf_apply, P.zero_left]
  map_add' x x' := by
    ext y
    simp [charOf_apply, P.map_add_left]

theorem charHom_apply (S : AddSubgroup K) (x : K) (y : S) :
    P.charHom S x y = ((P x (y : K) : ℂˣ) : ℂ) := rfl

theorem ker_charHom (S : AddSubgroup K) : (P.charHom S).ker = P.perp S := by
  ext x
  simp only [AddMonoidHom.mem_ker, mem_perp]
  constructor
  · intro h y hy
    have := DFunLike.congr_fun h ⟨y, hy⟩
    simpa [charHom_apply] using this
  · intro h
    ext y
    simp [charHom_apply, h y y.2]

theorem natCard_addChar (H : Type*) [AddCommGroup H] [Finite H] :
    Nat.card (AddChar H ℂ) = Nat.card H := by
  have := Fintype.ofFinite H
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact AddChar.card_eq

theorem card_eq_perp_mul_range [Finite K] (S : AddSubgroup K) :
    Nat.card (P.perp S) * Nat.card (P.charHom S).range = Nat.card K := by
  have := AddSubgroup.card_ker_mul_card_range (P.charHom S)
  rwa [ker_charHom] at this

theorem card_range_le [Finite K] (S : AddSubgroup K) :
    Nat.card (P.charHom S).range ≤ Nat.card S := by
  rw [← natCard_addChar S]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

theorem card_le_perp [Finite K] (S : AddSubgroup K) :
    Nat.card K ≤ Nat.card (P.perp S) * Nat.card S := by
  rw [← P.card_eq_perp_mul_range S]
  exact Nat.mul_le_mul_left _ (P.card_range_le S)

theorem charHom_surjective_of_card [Finite K] (S : AddSubgroup K)
    (h : Nat.card K = Nat.card (P.perp S) * Nat.card S) : Function.Surjective (P.charHom S) := by
  have h1 := P.card_eq_perp_mul_range S
  have hpos : 0 < Nat.card (P.perp S) := Nat.card_pos
  have h2 : Nat.card (P.charHom S).range = Nat.card S := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [h1, h]
  have h3 : (P.charHom S).range = ⊤ := by
    refine AddSubgroup.eq_top_of_card_eq _ ?_
    rw [h2, ← natCard_addChar S]
  exact AddMonoidHom.range_eq_top.1 h3

/-- **Non-degeneracy from a bound on the isotropic subgroups.** -/
theorem nondegenerate_of_card_isotropic_le [Finite K] {n : ℕ} (hn : Nat.card K = n ^ 2)
    (hbd : ∀ H : AddSubgroup K, P.IsIsotropic H → Nat.card H ≤ n) :
    P.Nondegenerate ∧ ∀ H : AddSubgroup K, P.IsMaxIsotropic H → Nat.card H = n := by
  have key : ∀ H : AddSubgroup K, P.IsMaxIsotropic H →
      Nat.card H = n ∧ Function.Surjective (P.charHom H) := by
    intro H hH
    have hperp := P.perp_eq_of_isMax hH
    have hle := P.card_le_perp H
    rw [hperp, hn, ← pow_two] at hle
    have h1 : n ≤ Nat.card H := (Nat.pow_le_pow_iff_left (by norm_num)).1 hle
    have h2 := hbd H hH.1
    have h3 : Nat.card H = n := le_antisymm h2 h1
    refine ⟨h3, P.charHom_surjective_of_card H ?_⟩
    rw [hperp, hn, h3, pow_two]
  obtain ⟨H, hH, -⟩ := P.exists_isMax_ge (S := ⊥) (fun x hx y hy => by
    rw [AddSubgroup.mem_bot] at hx hy
    rw [hx, hy, P.zero_left])
  refine ⟨?_, fun H hH => (key H hH).1⟩
  rw [nondegenerate_iff]
  intro r hr
  by_contra hr0
  have hrH : r ∈ H := P.radical_le_of_isMax hH ((P.mem_radical).2 hr)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2 (show (⟨r, hrH⟩ : H) ≠ 0 from
    fun h => hr0 (congrArg Subtype.val h))
  obtain ⟨x, rfl⟩ := (key H hH).2 ψ
  apply hψ
  rw [P.charHom_apply]
  change ((P x r : ℂˣ) : ℂ) = 1
  rw [P.swap_eq r x, hr x]
  simp

theorem nsmul_left (m : ℕ) (x y : K) : P (m • x) y = P x y ^ m := by
  have := map_pow (P.leftHom y) (Multiplicative.ofAdd x) m
  simpa [leftHom] using this

theorem nsmul_right (m : ℕ) (x y : K) : P x (m • y) = P x y ^ m := by
  have := map_pow (P.rightHom x) (Multiplicative.ofAdd y) m
  simpa [rightHom] using this

/-- **A value of exact order the exponent.** -/
theorem exists_orderOf_eq_exponent [Finite K] (hP : P.Nondegenerate) :
    ∃ x y : K, orderOf (P x y) = AddMonoid.exponent K := by
  obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent (G := K)
    (AddMonoid.ExponentExists.of_finite)
  set I : Subgroup ℂˣ := (P.rightHom x).range with hI
  have hfin : Finite I := by
    have : Finite (Multiplicative K) := ‹Finite K›
    exact Finite.of_surjective (P.rightHom x).rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := I) (Monoid.ExponentExists.of_finite)
  obtain ⟨y, hy⟩ := g.2
  refine ⟨x, y.toAdd, ?_⟩
  have hgy : (g : ℂˣ) = P x y.toAdd := by rw [← hy]; rfl
  have h1 : orderOf (P x y.toAdd) = Monoid.exponent I := by
    rw [← hgy, ← hg]
    exact Subgroup.orderOf_coe g
  rw [h1]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← h1]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← P.nsmul_right, AddMonoid.exponent_nsmul_eq_zero, P.zero_right]
  · rw [← hx]
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    have : (Monoid.exponent I) • x ∈ P.radical := by
      rw [P.mem_radical]
      intro y'
      rw [P.nsmul_left]
      have h2 := Monoid.pow_exponent_eq_one (⟨P x y', ⟨Multiplicative.ofAdd y', rfl⟩⟩ : I)
      exact congrArg Subtype.val h2
    rw [(nondegenerate_iff P).1 hP _ (P.mem_radical.1 this)]

/-- The restriction of the pairing to a subgroup. -/
def restrict (S : AddSubgroup K) : AltPairing S where
  toFun x y := P x y
  map_add_left x y z := P.map_add_left x y z
  map_add_right x y z := P.map_add_right x y z
  alt x := P.alt x

theorem restrict_apply (S : AddSubgroup K) (x y : S) : P.restrict S x y = P x y := rfl

section Split

variable (S : AddSubgroup K)

theorem eq_of_add_eq (h1 : ∀ s ∈ S, s ∈ P.perp S → s = 0) {s s' q q' : K} (hs : s ∈ S)
    (hs' : s' ∈ S) (hq : q ∈ P.perp S) (hq' : q' ∈ P.perp S) (h : s + q = s' + q') :
    s = s' ∧ q = q' := by
  have h2 : s - s' = q' - q := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm q', ← h, add_comm]
  have h3 : s - s' = 0 := h1 _ (S.sub_mem hs hs') (h2 ▸ (P.perp S).sub_mem hq' hq)
  have h4 : s = s' := sub_eq_zero.1 h3
  refine ⟨h4, ?_⟩
  rw [h4] at h
  exact add_left_cancel h

theorem exists_sub_mem_perp [Finite K] (h1 : ∀ s ∈ S, s ∈ P.perp S → s = 0) (k : K) :
    ∃ s ∈ S, k - s ∈ P.perp S := by
  let ι : S →+ AddChar S ℂ := (P.charHom S).comp S.subtype
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have : (s : K) ∈ (P.charHom S).ker := hs
    rw [ker_charHom] at this
    exact Subtype.ext (h1 s s.2 this)
  have hbij := hinj.bijective_of_nat_card_le (by rw [natCard_addChar])
  obtain ⟨s, hs⟩ := hbij.2 (P.charHom S k)
  refine ⟨s, s.2, ?_⟩
  rw [← ker_charHom, AddMonoidHom.mem_ker, map_sub]
  have : P.charHom S s = P.charHom S k := hs
  rw [this, sub_self]

theorem card_eq_mul_perp [Finite K] (h1 : ∀ s ∈ S, s ∈ P.perp S → s = 0) :
    Nat.card K = Nat.card S * Nat.card (P.perp S) := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p : S × P.perp S => (p.1 : K) + p.2) ⟨?_, ?_⟩)
  · rintro ⟨⟨s, hs⟩, ⟨q, hq⟩⟩ ⟨⟨s', hs'⟩, ⟨q', hq'⟩⟩ h
    obtain ⟨e1, e2⟩ := P.eq_of_add_eq S h1 hs hs' hq hq' h
    subst e1; subst e2
    rfl
  · intro k
    obtain ⟨s, hs, hq⟩ := P.exists_sub_mem_perp S h1 k
    exact ⟨(⟨s, hs⟩, ⟨k - s, hq⟩), by simp⟩

theorem nondegenerate_restrict [Finite K] (h1 : ∀ s ∈ S, s ∈ P.perp S → s = 0) :
    (P.restrict S).Nondegenerate := by
  rw [nondegenerate_iff]
  intro s hs
  apply Subtype.ext
  exact h1 s s.2 (fun y hy => hs ⟨y, hy⟩)

theorem nondegenerate_restrict_perp [Finite K] (hP : P.Nondegenerate)
    (h1 : ∀ s ∈ S, s ∈ P.perp S → s = 0) : (P.restrict (P.perp S)).Nondegenerate := by
  rw [nondegenerate_iff]
  intro q hq
  apply Subtype.ext
  refine (nondegenerate_iff P).1 hP _ (fun k => ?_)
  obtain ⟨s, hs, hq'⟩ := P.exists_sub_mem_perp S h1 k
  have hk : k = s + (k - s) := by abel
  rw [hk, P.map_add_right]
  have e1 : P q s = 1 := q.2 s hs
  have e2 : P q (k - s) = 1 := hq ⟨k - s, hq'⟩
  rw [e1, e2, one_mul]

theorem card_torsion_mul_le [Finite K] (h1 : ∀ s ∈ S, s ∈ P.perp S → s = 0) (p : ℕ) :
    Nat.card {z : S // p • z = 0} * Nat.card {z : P.perp S // p • z = 0} ≤
      Nat.card {z : K // p • z = 0} := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun w => ⟨((w.1.1 : S) : K) + ((w.2.1 : P.perp S) : K), ?_⟩) ?_
  · rw [smul_add, ← AddSubgroup.coe_nsmul, ← AddSubgroup.coe_nsmul, w.1.2, w.2.2]
    simp
  · rintro ⟨⟨s, hs⟩, ⟨q, hq⟩⟩ ⟨⟨s', hs'⟩, ⟨q', hq'⟩⟩ h
    have h' : (s : K) + q = s' + q' := congrArg Subtype.val h
    obtain ⟨e1, e2⟩ := P.eq_of_add_eq S h1 s.2 s'.2 q.2 q'.2 h'
    have e1' : s = s' := Subtype.ext e1
    have e2' : q = q' := Subtype.ext e2
    subst e1'; subst e2'
    rfl

end Split

theorem dvd_of_perp_pair {x y : K} {N : ℕ} (hN : orderOf (P x y) = N) (α β : ℤ)
    (h1 : P (α • x + β • y) x = 1) (h2 : P (α • x + β • y) y = 1) :
    (N : ℤ) ∣ α ∧ (N : ℤ) ∣ β := by
  constructor
  · have h : P x y ^ α = 1 := by
      rw [P.map_add_left, P.zsmul_left, P.zsmul_left, P.alt y, one_zpow, mul_one] at h2
      exact h2
    rw [← hN]
    exact orderOf_dvd_iff_zpow_eq_one.2 h
  · have h : P x y ^ β = 1 := by
      rw [P.map_add_left, P.zsmul_left, P.zsmul_left, P.alt x, one_zpow, one_mul,
        P.swap_eq x y, inv_zpow, inv_eq_one] at h1
      exact h1
    rw [← hN]
    exact orderOf_dvd_iff_zpow_eq_one.2 h

/-- **Torsion lower bound.** A non-degenerate alternating pairing on a finite group whose order
is divisible by `p` forces at least `p ^ 2` elements of order dividing `p`. -/
theorem torsion_card_ge [Finite K] (hP : P.Nondegenerate) {p : ℕ} (hp : p.Prime)
    (hpK : p ∣ Nat.card K) : p ^ 2 ≤ Nat.card {z : K // p • z = 0} := by
  have := Fact.mk hp
  obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' p hpK
  have hpN : p ∣ AddMonoid.exponent K := hz ▸ AddMonoid.addOrder_dvd_exponent z
  obtain ⟨x, y, hxy⟩ := P.exists_orderOf_eq_exponent hP
  obtain ⟨c, hc⟩ := hpN
  have hNpos : 0 < AddMonoid.exponent K := AddMonoid.ExponentExists.exponent_pos
    AddMonoid.ExponentExists.of_finite
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; omega
    · exact h
  have hN0 : ∀ (w : K) (t : ℤ), ((AddMonoid.exponent K : ℤ) * t) • w = 0 := by
    intro w t
    rw [mul_comm, mul_smul, natCast_zsmul, AddMonoid.exponent_nsmul_eq_zero, smul_zero]
  have hpc : ((AddMonoid.exponent K : ℕ) : ℤ) = p * c := by exact_mod_cast hc
  have htor : ∀ (a b : ZMod p), p • (((a.val : ℤ) * c) • x + ((b.val : ℤ) * c) • y) = 0 := by
    intro a b
    rw [smul_add, ← natCast_zsmul, ← natCast_zsmul, ← mul_smul, ← mul_smul]
    have e1 : ((p : ℤ) * ((a.val : ℤ) * c)) = (AddMonoid.exponent K : ℤ) * a.val := by
      rw [hpc]; ring
    have e2 : ((p : ℤ) * ((b.val : ℤ) * c)) = (AddMonoid.exponent K : ℤ) * b.val := by
      rw [hpc]; ring
    rw [e1, e2, hN0, hN0, add_zero]
  let g : ZMod p × ZMod p → {z : K // p • z = 0} := fun ab =>
    ⟨((ab.1.val : ℤ) * c) • x + ((ab.2.val : ℤ) * c) • y, htor ab.1 ab.2⟩
  have hginj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' : ((a.val : ℤ) * c) • x + ((b.val : ℤ) * c) • y =
        ((a'.val : ℤ) * c) • x + ((b'.val : ℤ) * c) • y := congrArg Subtype.val h
    have h0 : (((a.val : ℤ) - a'.val) * c) • x + (((b.val : ℤ) - b'.val) * c) • y = 0 := by
      rw [sub_mul, sub_mul, sub_smul, sub_smul]
      rw [sub_add_sub_comm, h', sub_self]
    obtain ⟨d1, d2⟩ := P.dvd_of_perp_pair hxy _ _ (by rw [h0, P.zero_left])
      (by rw [h0, P.zero_left])
    rw [hpc] at d1 d2
    have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hcpos.ne'
    have d1' := Int.dvd_of_mul_dvd_mul_right hc0 d1
    have d2' := Int.dvd_of_mul_dvd_mul_right hc0 d2
    have k1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d1'
    have k2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d2'
    push_cast at k1 k2
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, sub_eq_zero] at k1 k2
    rw [k1, k2]
  have := Nat.card_le_card_of_injective g hginj
  rw [Nat.card_prod, Nat.card_zmod] at this
  simpa [pow_two] using this

/-- The subgroup generated by two elements `x`, `y` with `e x y` of order the exponent `N` has
`N ^ 2` elements and meets its orthogonal in `0`. -/
theorem exists_split [Finite K] (hP : P.Nondegenerate) :
    ∃ S : AddSubgroup K, Nat.card S = AddMonoid.exponent K ^ 2 ∧
      ∀ s ∈ S, s ∈ P.perp S → s = 0 := by
  obtain ⟨x, y, hxy⟩ := P.exists_orderOf_eq_exponent hP
  have hN0 : ∀ (w : K) (t : ℤ), ((AddMonoid.exponent K : ℤ) * t) • w = 0 := by
    intro w t
    rw [mul_comm, mul_smul, natCast_zsmul, AddMonoid.exponent_nsmul_eq_zero, smul_zero]
  have hN1 : ∀ (w : K) (t : ℤ), (AddMonoid.exponent K : ℤ) ∣ t → t • w = 0 := by
    intro w t ⟨u, hu⟩
    rw [hu, hN0]
  let fx : ZMod (AddMonoid.exponent K) →+ K := ZMod.lift _ ⟨zmultiplesHom K x, by
    simpa using hN1 x _ dvd_rfl⟩
  let fy : ZMod (AddMonoid.exponent K) →+ K := ZMod.lift _ ⟨zmultiplesHom K y, by
    simpa using hN1 y _ dvd_rfl⟩
  let f : ZMod (AddMonoid.exponent K) × ZMod (AddMonoid.exponent K) →+ K := fx.coprod fy
  have hf : ∀ α β : ℤ, f ((α : ZMod (AddMonoid.exponent K)), (β : ZMod (AddMonoid.exponent K))) =
      α • x + β • y := by
    intro α β
    simp [f, fx, fy, ZMod.lift_coe]
  have key : ∀ α β : ℤ, P (α • x + β • y) x = 1 → P (α • x + β • y) y = 1 →
      α • x + β • y = 0 := by
    intro α β h1 h2
    obtain ⟨d1, d2⟩ := P.dvd_of_perp_pair hxy α β h1 h2
    rw [hN1 x α d1, hN1 y β d2, add_zero]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    obtain ⟨α, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨β, rfl⟩ := ZMod.intCast_surjective b
    rw [hf] at h
    obtain ⟨d1, d2⟩ := P.dvd_of_perp_pair hxy α β (by rw [h, P.zero_left]) (by rw [h, P.zero_left])
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d2]
    rfl
  have hNpos : 0 < AddMonoid.exponent K := AddMonoid.ExponentExists.exponent_pos
    AddMonoid.ExponentExists.of_finite
  have := NeZero.of_pos hNpos
  refine ⟨f.range, ?_, ?_⟩
  · rw [← Nat.card_congr (AddMonoidHom.ofInjective hinj).toEquiv, Nat.card_prod, Nat.card_zmod]
    ring
  · intro s hs hsp
    obtain ⟨⟨a, b⟩, rfl⟩ := hs
    obtain ⟨α, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨β, rfl⟩ := ZMod.intCast_surjective b
    rw [hf] at hsp ⊢
    have hxS : x ∈ f.range := ⟨((1 : ℤ), (0 : ℤ)), by
      have := hf 1 0
      simpa using this⟩
    have hyS : y ∈ f.range := ⟨((0 : ℤ), (1 : ℤ)), by
      have := hf 0 1
      simpa using this⟩
    exact key α β (hsp x hxS) (hsp y hyS)

/-- **Structure consequence.** On a finite group of order `n ^ 2` with a non-degenerate
alternating pairing, if every `p`-torsion subgroup has at most `p ^ 3` elements, the exponent
is `n`. -/
theorem exponent_eq_of_card_torsion_le [Finite K] (hP : P.Nondegenerate) {n : ℕ}
    (hn : Nat.card K = n ^ 2)
    (hT : ∀ p : ℕ, p.Prime → Nat.card {x : K // p • x = 0} ≤ p ^ 3) :
    AddMonoid.exponent K = n := by
  obtain ⟨S, hS, h1⟩ := P.exists_split hP
  have hcard := P.card_eq_mul_perp S h1
  have hQ : Nat.card (P.perp S) = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd hne
    have := Fact.mk hp
    obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' (G := P.perp S) p hpQ
    have hpN : p ∣ AddMonoid.exponent K := by
      have := AddMonoid.addOrder_dvd_exponent (q : K)
      rwa [AddSubgroup.addOrderOf_coe, hq] at this
    have hpS : p ∣ Nat.card S := hS ▸ dvd_pow hpN two_ne_zero
    have A := (P.restrict S).torsion_card_ge (P.nondegenerate_restrict S h1) hp hpS
    have B := (P.restrict (P.perp S)).torsion_card_ge (P.nondegenerate_restrict_perp S hP h1) hp hpQ
    have C := P.card_torsion_mul_le S h1 p
    have D := hT p hp
    have E : p ^ 2 * p ^ 2 ≤ p ^ 3 := (Nat.mul_le_mul A B).trans (C.trans D)
    have : p ^ 3 < p ^ 2 * p ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right hp.one_lt (by norm_num)
    omega
  rw [hQ, hS, mul_one] at hcard
  rw [hn] at hcard
  exact (Nat.pow_left_injective two_ne_zero hcard).symm

/-- There are `x`, `y` with `e x y` of order exactly `n`. -/
theorem exists_orderOf_eq_of_card_torsion_le [Finite K] (hP : P.Nondegenerate) {n : ℕ}
    (hn : Nat.card K = n ^ 2)
    (hT : ∀ p : ℕ, p.Prime → Nat.card {x : K // p • x = 0} ≤ p ^ 3) :
    ∃ x y : K, orderOf (P x y) = n := by
  obtain ⟨x, y, h⟩ := P.exists_orderOf_eq_exponent hP
  exact ⟨x, y, h.trans (P.exponent_eq_of_card_torsion_le hP hn hT)⟩

/-- The same with the divisibility hypothesis `|H| ∣ n`. -/
theorem nondegenerate_of_card_isotropic_dvd [Finite K] {n : ℕ} (hn : Nat.card K = n ^ 2)
    (hbd : ∀ H : AddSubgroup K, P.IsIsotropic H → Nat.card H ∣ n) :
    P.Nondegenerate ∧ ∀ H : AddSubgroup K, P.IsMaxIsotropic H → Nat.card H = n := by
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have : 0 < Nat.card K := Nat.card_pos
      rw [hn, h] at this
      simp at this
    · exact h
  exact P.nondegenerate_of_card_isotropic_le hn fun H hH => Nat.le_of_dvd hpos (hbd H hH)

end AltPairing

end AbelianPetri.Spectral
