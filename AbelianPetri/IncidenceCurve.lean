/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.FieldTheory.Galois.Basic
import AbelianPetri.PencilIncidenceFibres

/-!
# From the incidence `Z ⊂ X × 𝔸¹` to a rational quotient curve: the field-theoretic end

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen` step 3, Lemma `lem:gonal`), after `PencilIncidence` and `PencilIncidenceFibres`.
The geometric route is: take an irreducible component `Z₀` of `Z` on which the eigenvalue `l`
is not constant (`infinite_snd_image_inZ`), a curve since the fibres `Z_l` are finite
(`finite_inZ_fibre`); let `H` be its stabiliser in the group `K(L) ⋊ {±1}` of translations by
`K(L)` and `x ↦ -x`, which fixes `l`. A general fibre of `l` on `Z₀` is a single `H`-orbit
(`subset_orbit_of_forall_pm` below and an irreducible-component argument), so in characteristic
`0` the degree `[ℂ(Z₀) : ℂ(l)]` is at most `|H|`. This file proves what follows from there,
which is pure field theory, and the orbit statement on `ℂ`-points.

## Proved here

* `fixedPoints_eq_adjoin`, `nonempty_algEquiv_fixedPoints`: if a finite group `G` acts
  faithfully on a field `F` over `k`, `f ∈ F^G` is transcendental over `k` and
  `[F : k(f)] ≤ |G|`, then `F^G = k(f) ≅ k(t)` (Artin, `FixedPoints.finrank_eq_card`). For
  `F = ℂ(Z₀)`, `G = H`, `f = l`: the quotient `Z₀ / H` is rational.
* `nonempty_algEquiv_of_le`, `nonempty_algEquiv_of_le_fixedPoints`: every intermediate field
  `k ⊊ E' ⊆ F^G` is then `≅ k(t)` (Lüroth, `RatFunc.Luroth.algEquiv`). With
  `E' = ℂ(D₀)^H`, `D₀` the image of `Z₀` in `X`, this gives the rationality of `D₀ / H`, which
  is `D_B / ι` up to birational equivalence, without knowing that `Z₀ → D₀` is birational
  (that is, without `hom(P_x, E) = 1` at the general point of the dual curve).
* `subset_orbit_of_phi_eq_or_eq_neg`, `subset_orbit_of_forall_pm`: a set of `ℂ`-points whose
  classes `φ_L` are all `±c` (a fibre `Z_l`, by `exists_inZ_fibre_subset`) lies in the orbit
  `y₀ K(L) ∪ y₀⁻¹ K(L)` of any of its points.

## Not proved here

Everything that turns the closed set `Z` into a curve with a function field: the reduced
closed subscheme on `Z` and its closed points as the pairs `(x, l)`; `dim Z ≤ 1`; a component
`Z₀` dominating `𝔸¹`; `l ∈ ℂ(Z₀)` transcendental with `ℂ(Z₀)` finite over `ℂ(l)`; the degree
bounded by the number of points of a general fibre (characteristic `0`); the action of `H` on
`Z₀` by scheme automorphisms, faithful on `ℂ(Z₀)`. Nor is the dual abelian surface, on which
`D_B` lives, available in the project: the statements are about `X` and `K(L) ⋊ {±1}`.
-/

open IntermediateField Module

namespace AbelianPetri.IncidenceCurve

section Fields

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  (G : Type*) [Group G] [Fintype G] [MulSemiringAction G F] [SMulCommClass G k F]

/-- **Artin**, for the fixed intermediate field: `[F : F^G] = |G|` for a faithful action. -/
theorem finrank_fixedPoints [FaithfulSMul G F] :
    finrank (FixedPoints.intermediateField G : IntermediateField k F) F = Fintype.card G :=
  FixedPoints.finrank_eq_card G F

/-- **The fixed field is `k(f)`.** If `f ∈ F^G` and `[F : k(f)] ≤ |G|` (`G` faithful), then
`F^G = k(f)`: `k(f) ⊆ F^G` and `[F : F^G] = |G|` (Artin). -/
theorem fixedPoints_eq_adjoin [FaithfulSMul G F] (f : F) (hf : ∀ g : G, g • f = f)
    [FiniteDimensional k⟮f⟯ F] (hdeg : finrank k⟮f⟯ F ≤ Fintype.card G) :
    (FixedPoints.intermediateField G : IntermediateField k F) = k⟮f⟯ :=
  (eq_of_le_of_finrank_le'
    (adjoin_simple_le_iff.2 (FixedPoints.mem_intermediateField_iff.2 hf))
    (hdeg.trans (finrank_fixedPoints G).ge)).symm

/-- **The quotient is rational.** Under the hypotheses of `fixedPoints_eq_adjoin`, with `f`
transcendental over `k`, the fixed field `F^G` is `k`-isomorphic to `k(t)`. -/
theorem nonempty_algEquiv_fixedPoints [FaithfulSMul G F] (f : F) (hf : ∀ g : G, g • f = f)
    (htr : Transcendental k f) [FiniteDimensional k⟮f⟯ F]
    (hdeg : finrank k⟮f⟯ F ≤ Fintype.card G) :
    Nonempty ((FixedPoints.intermediateField G : IntermediateField k F) ≃ₐ[k] RatFunc k) :=
  ⟨(IntermediateField.equivOfEq (fixedPoints_eq_adjoin G f hf hdeg)).trans
    (RatFunc.algEquivOfTranscendental f htr).symm⟩

end Fields

section Luroth

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Lüroth, transported.** If `E ≅ k(t)`, every intermediate field `k ⊊ E' ⊆ E` is `≅ k(t)`
(`RatFunc.Luroth.algEquiv`, applied to the image of `E'` in `k(t)`). -/
theorem nonempty_algEquiv_of_le {E E' : IntermediateField k F} (e : E ≃ₐ[k] RatFunc k)
    (h : E' ≤ E) (hE' : E' ≠ ⊥) : Nonempty (E' ≃ₐ[k] RatFunc k) := by
  set M : IntermediateField k (RatFunc k) := (restrict h).map e.toAlgHom with hMdef
  have hM : M ≠ ⊥ := by
    obtain ⟨x, hxE', hx⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.2 hE')
    intro hM0
    have hy : e ⟨x, h hxE'⟩ ∈ M := ⟨⟨x, h hxE'⟩, (mem_restrict h _).2 hxE', rfl⟩
    rw [hM0, mem_bot] at hy
    obtain ⟨c, hc⟩ := hy
    refine hx (mem_bot.2 ⟨c, ?_⟩)
    have h2 : e.symm (algebraMap k (RatFunc k) c) = ⟨x, h hxE'⟩ := by
      rw [hc, AlgEquiv.symm_apply_apply]
    rw [AlgEquiv.commutes] at h2
    exact congrArg Subtype.val h2
  exact ⟨(restrictAlgEquiv h).trans ((intermediateFieldMap e (restrict h)).trans
    (RatFunc.Luroth.algEquiv hM).symm)⟩

/-- **Subquotients are rational.** Under the hypotheses of `nonempty_algEquiv_fixedPoints`,
every intermediate field `k ⊊ E' ⊆ F^G` is `k`-isomorphic to `k(t)`. -/
theorem nonempty_algEquiv_of_le_fixedPoints (G : Type*) [Group G] [Fintype G]
    [MulSemiringAction G F] [SMulCommClass G k F] [FaithfulSMul G F] (f : F)
    (hf : ∀ g : G, g • f = f) (htr : Transcendental k f) [FiniteDimensional k⟮f⟯ F]
    (hdeg : finrank k⟮f⟯ F ≤ Fintype.card G) {E' : IntermediateField k F}
    (h : E' ≤ FixedPoints.intermediateField G) (hE' : E' ≠ ⊥) :
    Nonempty (E' ≃ₐ[k] RatFunc k) :=
  nonempty_algEquiv_of_le (nonempty_algEquiv_fixedPoints G f hf htr hdeg).some h hE'

end Luroth

section Orbits

open AlgebraicGeometry CategoryTheory MonoidalCategory PencilIncidenceFibres
open scoped CategoryTheory.MonObj

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A `±`-fibre is in one orbit of `K(L) ⋊ {±1}`.** Points `y` with `φ_L(y) = ±φ_L(y₀)` lie in
`y₀ K(L) ∪ y₀⁻¹ K(L)` (`phi_fibre_subset`, `phi_inv`). -/
theorem subset_orbit_of_phi_eq_or_eq_neg {S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)}
    (y₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hS : ∀ y ∈ S, KL.phi X L y = KL.phi X L y₀ ∨ KL.phi X L y = -KL.phi X L y₀) :
    S ⊆ (fun k => y₀ * k) '' KL.kernelSet X L ∪ (fun k => y₀⁻¹ * k) '' KL.kernelSet X L := by
  intro y hy
  rcases hS y hy with h | h
  · exact Or.inl (phi_fibre_subset L y₀ h)
  · exact Or.inr (phi_fibre_subset L y₀⁻¹ (by rw [phi_inv]; exact h))

/-- **The same, from `Z_l ⊆ φ_L⁻¹{c, -c}`** (the form of `exists_inZ_fibre_subset` and of
`EigenCorrespondence.fibre_pm`): such a set lies in the orbit of any of its points. -/
theorem subset_orbit_of_forall_pm {S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)} {c}
    (hS : ∀ y ∈ S, KL.phi X L y = c ∨ KL.phi X L y = -c) {y₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X}
    (hy₀ : y₀ ∈ S) :
    S ⊆ (fun k => y₀ * k) '' KL.kernelSet X L ∪ (fun k => y₀⁻¹ * k) '' KL.kernelSet X L := by
  refine subset_orbit_of_phi_eq_or_eq_neg L y₀ fun y hy => ?_
  rcases hS y₀ hy₀ with h₀ | h₀ <;> rcases hS y hy with h | h
  · exact Or.inl (h.trans h₀.symm)
  · exact Or.inr (by rw [h, h₀])
  · exact Or.inr (by rw [h, h₀, neg_neg])
  · exact Or.inl (h.trans h₀.symm)

end Orbits

end AbelianPetri.IncidenceCurve
