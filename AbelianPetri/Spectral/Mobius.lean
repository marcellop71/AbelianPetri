/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Two generators of the same simple transcendental extension differ by a Möbius map

If `l` is transcendental over `K` and `K(l') = K(l)` inside `M`, then
`l' (c l + d) = a l + b` with `a d - b c ≠ 0`.

Proof: `l' = ψ f` for a rational function `f = P / Q`, where `ψ : K(X) → M` is the `K`-embedding
`X ↦ l`. Since `K(l') = K(l)` the field `K(f)` is all of `K(X)`, so
`[K(X) : K(f)] = 1`, and Mathlib's `RatFunc.finrank_eq_max_natDegree` says this is
`max (deg P) (deg Q)`. Hence `P` and `Q` have degree at most one.

Proved: `AbelianPetri.Spectral.exists_mobius_of_adjoin_eq`. Not proved: nothing beyond that
statement (no converse is stated).
-/

open Polynomial IntermediateField

namespace AbelianPetri.Spectral

/-- Two generators of the same simple transcendental extension are related by a Möbius
transformation over `K`. -/
theorem exists_mobius_of_adjoin_eq {K M : Type*} [Field K] [Field M] [Algebra K M] {l l' : M}
    (hl : Transcendental K l)
    (h : IntermediateField.adjoin K {l'} = IntermediateField.adjoin K {l}) :
    ∃ a b c d : K, a * d - b * c ≠ 0 ∧
      l' * (algebraMap K M c * l + algebraMap K M d) = algebraMap K M a * l + algebraMap K M b := by
  classical
  let φ : RatFunc K ≃ₐ[K] K⟮l⟯ := RatFunc.algEquivOfTranscendental l hl
  let ψ : RatFunc K →ₐ[K] M := (K⟮l⟯).val.comp φ.toAlgHom
  have hψ : Function.Injective ψ := Subtype.val_injective.comp φ.injective
  have hψX : ψ (RatFunc.X : RatFunc K) = l := by
    simp [ψ, φ, RatFunc.algEquivOfTranscendental_X]
  have hψp : ∀ p : K[X], ψ (algebraMap K[X] (RatFunc K) p) = Polynomial.aeval l p := by
    intro p
    rw [← hψX, Polynomial.aeval_algHom_apply]
    congr 1
    rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_X_left_apply]
  have hl'mem : l' ∈ K⟮l⟯ := by
    rw [← h]; exact mem_adjoin_simple_self K l'
  let f : RatFunc K := φ.symm ⟨l', hl'mem⟩
  have hf : ψ f = l' := by simp [ψ, f]
  -- `K⟮f⟯ = ⊤`
  have htop : (K⟮f⟯ : IntermediateField K (RatFunc K)) = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    have hx : ψ g ∈ K⟮l'⟯ := by
      rw [h]; exact (φ g).2
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K _).1 hx
    rw [(mem_adjoin_simple_iff K _)]
    refine ⟨r, s, hψ ?_⟩
    rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hf]
    exact hrs
  have hrank : Module.finrank K⟮f⟯ (RatFunc K) = 1 := by
    exact IntermediateField.finrank_eq_one_iff_eq_top.2 htop
  rw [RatFunc.finrank_eq_max_natDegree] at hrank
  have hnum : f.num.natDegree ≤ 1 := by omega
  have hden : f.denom.natDegree ≤ 1 := by omega
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hnum
  obtain ⟨c, d, hcd⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hden
  have hdne : Polynomial.aeval l f.denom ≠ 0 :=
    fun h0 => RatFunc.denom_ne_zero f
      ((transcendental_iff_injective.1 hl) (by rw [h0, map_zero]))
  have hfl : l' = Polynomial.aeval l f.num / Polynomial.aeval l f.denom := by
    rw [← hf, ← RatFunc.num_div_denom f, map_div₀, hψp, hψp]
    rw [RatFunc.num_div_denom]
  have e1 : Polynomial.aeval l f.denom = algebraMap K M c * l + algebraMap K M d := by
    rw [hcd]; simp
  have e2 : Polynomial.aeval l f.num = algebraMap K M a * l + algebraMap K M b := by
    rw [hab]; simp
  have hid : l' * (algebraMap K M c * l + algebraMap K M d) =
      algebraMap K M a * l + algebraMap K M b := by
    rw [← e1, ← e2, hfl, div_mul_cancel₀ _ hdne]
  refine ⟨a, b, c, d, ?_, hid⟩
  intro hdet
  have hne : algebraMap K M c * l + algebraMap K M d ≠ 0 := e1 ▸ hdne
  have hcd0 : ¬ (c = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl⟩
    exact RatFunc.denom_ne_zero f (by rw [hcd]; simp)
  have hab' : a * d = b * c := sub_eq_zero.1 hdet
  have hconst : ∃ t : K, l' = algebraMap K M t := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun hd => hcd0 ⟨hc, hd⟩
      subst hc
      have ha : a = 0 := by simpa [hd] using hab'
      subst ha
      refine ⟨b / d, ?_⟩
      have : (l' - algebraMap K M (b / d)) * algebraMap K M d = 0 := by
        have := hid
        simp only [map_zero, zero_mul, zero_add] at this
        rw [sub_mul, this, ← map_mul, div_mul_cancel₀ _ hd]; simp
      have hd' : algebraMap K M d ≠ 0 := by simpa using hd
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd')
    · refine ⟨a / c, ?_⟩
      have : (l' - algebraMap K M (a / c)) * (algebraMap K M c * l + algebraMap K M d) = 0 := by
        rw [sub_mul, hid]
        have hb : b = a * d / c := by rw [eq_div_iff hc]; exact hab'.symm
        rw [hb]
        simp only [map_div₀, map_mul]
        have hc' : algebraMap K M c ≠ 0 := by simpa using hc
        field_simp
        ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  obtain ⟨t, ht⟩ := hconst
  have hl0 : l ∈ (⊥ : IntermediateField K M) := by
    have : l ∈ IntermediateField.adjoin K {l} := mem_adjoin_simple_self K l
    rw [← h, ht, IntermediateField.adjoin_simple_eq_bot_iff.2
      (IntermediateField.mem_bot.2 ⟨t, rfl⟩)] at this
    exact this
  obtain ⟨s, hs⟩ := (IntermediateField.mem_bot).1 hl0
  exact hl (hs ▸ isAlgebraic_algebraMap s)

end AbelianPetri.Spectral
