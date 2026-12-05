/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.KInv.Pairing

/-!
# An invariant divisor in an isotropic class (route 1E, step T1)

`X` an abelian variety over `ℂ`, `M` an invertible module with `H⁰(X, M)` nonzero and
finite-dimensional, `H` a subgroup of `K(M)`, `e_M = commPairing M hH` the commutator pairing of
`Pairing.lean`.

## Proved here

* `exists_common_eigenvector_of_commute`: a set of pairwise commuting endomorphisms of a
  finite-dimensional `ℂ`-vector space has a common eigenvector in every nonzero invariant
  subspace; `LinSystem.exists_common_eigenvector`: so do the operators of a linear projective
  system over an isotropic subgroup.
* `exists_invariant_section` (**T1**): if `T` is an isotropic subgroup of `H` for `e_M`, there is
  a section `s ≠ 0` of `M` whose zero scheme is invariant under the translation by every point
  of `T`: `(Z(s)).comap (translate X x).left = Z(s)`. No finiteness of `T` is needed.
* `exists_invariant_section_iff`: `e_M` is trivial on `H` exactly when some nonzero section has
  an `H`-invariant zero scheme (T1 and P4 together).
* `finiteDimensional_H0`, `nontrivial_H0`: the two hypotheses on `H⁰(X, M)` from
  `h⁰(X, M) = n ≥ 1`.

## Not proved here

* That an invariant zero scheme is an invariant *curve* (integral, reduced): that uses `hNS` and
  belongs to the files on Lemma A, Lemma B and the stabiliser count.
* Nothing is said about which invariant divisors occur or about uniqueness of `s`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.KInv

/-- **Commuting operators have a common eigenvector** in every nonzero invariant subspace. -/
theorem exists_common_eigenvector_of_commute {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (𝒜 : Set (Module.End ℂ V))
    (hcomm : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ s, A (B s) = B (A s)) :
    ∀ (n : ℕ) (W : Submodule ℂ V), Module.finrank ℂ W = n → W ≠ ⊥ →
      (∀ A ∈ 𝒜, ∀ w ∈ W, A w ∈ W) → ∃ s ∈ W, s ≠ 0 ∧ ∀ A ∈ 𝒜, ∃ c : ℂ, A s = c • s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW hinv
    by_cases hall : ∀ A ∈ 𝒜, ∀ w ∈ W, ∃ c : ℂ, A w = c • w
    · obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
      exact ⟨w, hw, hw0, fun A hA => hall A hA w hw⟩
    simp only [not_forall] at hall
    obtain ⟨A, hA, w₀, hw₀, hne⟩ := hall
    have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 hW
    obtain ⟨ev, hev⟩ := Module.End.exists_eigenvalue (A.restrict (hinv A hA))
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    let W' : Submodule ℂ V := W ⊓ LinearMap.ker (A - ev • (1 : Module.End ℂ V))
    have hmem : ∀ w, w ∈ W' ↔ w ∈ W ∧ A w = ev • w := by
      intro w
      simp only [W', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    have hvW' : (v : V) ∈ W' := by
      rw [hmem]
      refine ⟨v.2, ?_⟩
      have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hv.1)
      simpa using this
    have hW'ne : W' ≠ ⊥ := by
      intro h0
      have : (v : V) = 0 := by
        have := hvW'
        rw [h0, Submodule.mem_bot] at this
        exact this
      exact hv.2 (Subtype.ext this)
    have hlt : W' < W := by
      refine lt_of_le_of_ne inf_le_left fun h0 => ?_
      have := (hmem w₀).1 (h0 ▸ hw₀)
      exact hne ⟨ev, this.2⟩
    have hrank : Module.finrank ℂ W' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨s, hs, hs0, hsA⟩ := ih _ hrank W' rfl hW'ne (by
      intro B hB w hw
      rw [hmem] at hw ⊢
      exact ⟨hinv B hB w hw.1, by rw [hcomm A hA B hB, hw.2, map_smul]⟩)
    exact ⟨s, hlt.le hs, hs0, hsA⟩

/-- **(T1, linear algebra.)** On an isotropic subgroup the operators of a linear projective
system on a nonzero finite-dimensional space have a common eigenvector. -/
theorem LinSystem.exists_common_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {K : Type*} [AddCommGroup K] (S : LinSystem K V)
    (T : AddSubgroup K)
    (hT : S.pairing.IsIsotropic T) : ∃ s : V, s ≠ 0 ∧ ∀ x ∈ T, ∃ c : ℂ, S x s = c • s := by
  obtain ⟨s, -, hs0, hs⟩ := exists_common_eigenvector_of_commute
    (Set.range fun x : T => S (x : K)) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ s
      exact ((S.pairing_eq_one_iff y x).1 (hT y y.2 x x.2)) s) _ ⊤ rfl
    (by simp) (fun _ _ _ _ => Submodule.mem_top)
  exact ⟨s, hs0, fun x hx => hs _ ⟨⟨x, hx⟩, rfl⟩⟩


variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {M : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left M] {H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)}

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left M] in
/-- `H⁰(X, M)` is finite-dimensional when `h⁰(X, M) = n ≥ 1`. -/
theorem finiteDimensional_H0 {n : ℕ} (hn : 1 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom M 0) = n) :
    FiniteDimensional ℂ (H0 X M) :=
  GenericAlg.finiteDimensional_globalSections hn hh0

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left M] in
/-- `H⁰(X, M) ≠ 0` when `h⁰(X, M) = n ≥ 1`. -/
theorem nontrivial_H0 {n : ℕ} (hn : 1 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom M 0) = n) : Nontrivial (H0 X M) :=
  Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [GenericAlg.finrank_globalSections hh0]; omega)

/-- **(T1), for a translation system.** -/
theorem TransSystem.exists_invariant_section [FiniteDimensional ℂ (H0 X M)]
    [Nontrivial (H0 X M)] (S : TransSystem X M H) (T : AddSubgroup (Additive H))
    (hT : S.pairing.IsIsotropic T) :
    ∃ s : H0 X M, s ≠ 0 ∧ ∀ x : H, Additive.ofMul x ∈ T →
      (zeroIdeal s).comap (translate X (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left =
        zeroIdeal s := by
  obtain ⟨s, hs, h⟩ := S.toLin.exists_common_eigenvector T hT
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := h _ hx
  have hc' : S.toFun x s = c • s := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc'
    exact hs ((S.translates x).injective (by rw [hc', map_zero]))
  rw [← S.translates x s, hc', zeroIdeal_smul hc0]

/-- **(T1.) An invariant divisor in an isotropic class.** If `T` is an isotropic subgroup of
`H ≤ K(M)` for the commutator pairing `e_M`, some nonzero section of `M` has a zero scheme
invariant under the translations by the points of `T`. -/
theorem exists_invariant_section [FiniteDimensional ℂ (H0 X M)] [Nontrivial (H0 X M)]
    (hH : H ≤ IncidenceAction.klSubgroup X M) (T : AddSubgroup (Additive H))
    (hT : (commPairing M hH).IsIsotropic T) :
    ∃ s : Γ(M, ⊤), s ≠ 0 ∧ ∀ x : H, Additive.ofMul x ∈ T →
      (Stacks.RegularSectionSequence.zeroScheme X.left M s).comap
          (translate X (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left =
        Stacks.RegularSectionSequence.zeroScheme X.left M s := by
  obtain ⟨S⟩ := nonempty_transSystem hH
  obtain ⟨s, hs, h⟩ := S.exists_invariant_section T fun a ha b hb => by
    rw [← commPairing_eq hH S]
    exact hT a ha b hb
  exact ⟨s, hs, h⟩

/-- **(T1 and P4.)** The pairing `e_M` is trivial on `H` if and only if some nonzero section of
`M` has a zero scheme invariant under the translations by all the points of `H`. -/
theorem exists_invariant_section_iff [FiniteDimensional ℂ (H0 X M)] [Nontrivial (H0 X M)]
    (hH : H ≤ IncidenceAction.klSubgroup X M) :
    (∀ a b : Additive H, commPairing M hH a b = 1) ↔
      ∃ s : Γ(M, ⊤), s ≠ 0 ∧ ∀ x : H,
        (Stacks.RegularSectionSequence.zeroScheme X.left M s).comap
            (translate X (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left =
          Stacks.RegularSectionSequence.zeroScheme X.left M s := by
  constructor
  · intro h
    obtain ⟨s, hs, hinv⟩ := exists_invariant_section hH ⊤ fun a _ b _ => h a b
    exact ⟨s, hs, fun x => hinv x trivial⟩
  · rintro ⟨s, hs, hinv⟩ a b
    exact commPairing_eq_one_of_invariant hH (s := (show H0 X M from s)) hs
      (hinv a.toMul) (hinv b.toMul)

end AbelianPetri.Spectral.KInv
