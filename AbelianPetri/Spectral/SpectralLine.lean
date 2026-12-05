/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.SpectralLineExt
import AbelianPetri.Spectral.SpectralLineSub
import AbelianPetri.Spectral.SpectralLineLocal

/-!
# C5: the kernel family is locally free of rank one over `𝒪[y]/(y² - f)`

Plan J v2, lemma C5, for a pencil (`h⁰(A) = 2`), on both charts of `X × ℙ¹`. `Y` is the second
element of a normal form `(1, Y)`, `Y² = f`, of the endomorphisms of `F₀ = ker Ψ` (or of
`F₁ = ker Ψ_∞`), as a morphism: `Y = PencilEnd.endLin _ (b 1)`.

## What is proved

* (a) `pullback_fibreSection_map_ne_smul`: the restriction of `Y` to a fibre `X × {l}` is not a
  constant multiple of the identity (for any finite locally free sheaf on `X × 𝔸¹` with a
  normal form; from `PencilEndRestrict.exists_eq_comp_of_pullback_map_eq_zero`).
* (b) `not_vanishesAt_fibre_lmE`, `not_vanishesAt_fibre_lmE_infty`: for every `l`, every
  constant `c` and EVERY point `x` of `X`, the restriction of `Y - c` to `X × {l}` does not
  vanish at `x` (`SpectralLine.VanishesAt`: the stalk maps into `𝔪_x` times the stalk). Proof:
  if it did, some `Y(l) - c'` with `c'² = f(l)` would vanish at `x`; it is a nonzero
  non-injective endomorphism of `ker(φ - l q)`, whose kernel is then a line bundle of `Pic⁰`
  (`SpectralLineSub.lean`, semistability), so `ker(φ - l q)` is an extension of two line bundles
  of `Pic⁰` and none of its nonzero endomorphisms vanishes at a point (`SpectralLineExt.lean`).
  No case distinction on `f(l)`; no trace.
* (c) `isCyclicAt_lmE`, `isCyclicAt_lmE_infty`: at EVERY point `z` of `X × 𝔸¹` (closed or not)
  the stalk `F_z` has a basis `(v, Y v)` (`SpectralLine.IsCyclicAt`), hence
  (apply `SpectralLine.nonempty_linearEquiv_quadraticAlgebra` to it) it is free of rank one over
  `QuadraticAlgebra 𝒪_z f 0 = 𝒪_z[y]/(y² - f)`, `y` acting as `Y`
  (`SpectralLineLocal.lean`: the cyclic vector without trace hypothesis, the passage from the
  fibre to the stalk, and from closed points to all points).

## What is NOT proved here

* No sheaf of algebras `𝒜` and no sheaf on `X × Σ` is constructed: the statements are
  stalkwise, on each chart `X × 𝔸¹`. The stalkwise isomorphisms are not glued, and their
  compatibility with `PencilChart.glueIso` over `X × 𝔾_m` is not stated (the relation
  `Y₁ = T^{-m} Y₀` there is `PencilEnd.exists_normalForms_lmE`).
* That `Y` is traceless is not stated (it follows from the cyclic basis: in it `Y` is the
  companion matrix of `y² - f`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite LaurentPolynomial
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

namespace AbelianPetri.Spectral.SpectralLine

open PencilEnd PencilEndFibre PencilEndRestrict PencilFamily PencilChart

section A

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear

variable {X : Over (Spec (.of ℂ))}

/-- **C5 (a).** In a normal form `(1, Y)` of a finite locally free sheaf on `X × 𝔸¹`, the
restriction of `Y` to a fibre `X × {l}` is not a constant multiple of the identity. -/
theorem pullback_fibreSection_map_ne_smul {F : (fam X).Modules}
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F)
    (b : Module.Basis (Fin 2) (Polynomial ℂ) (End F)) (h0 : b 0 = 1) (l c : ℂ) :
    (Scheme.Modules.pullback (fibreSection X l)).map (endLin (R := Polynomial ℂ) F (b 1)) ≠
      c • 𝟙 _ := by
  intro heq
  have h1 : (Scheme.Modules.pullback (fibreSection X l)).map
      (endLin (R := Polynomial ℂ) F (b 1 - Polynomial.C c • (1 : End F))) = 0 := by
    have h2 := pullback_fibreSection_map_smul l (Polynomial.C c) (𝟙 F)
    rw [KernelsPicZero.linearOverBase_eq_modulesLinear] at h2
    rw [map_sub, map_smul, endLin_one, Functor.map_sub, h2, heq, Polynomial.eval_C,
      CategoryTheory.Functor.map_id, sub_self]
  obtain ⟨Y', hY'⟩ := exists_eq_comp_of_pullback_map_eq_zero l hF _ h1
  refine basis_one_sub_ne_smul b h0 (Polynomial.not_isUnit_X_sub_C l) (Polynomial.C c)
    (End.of Y') ?_
  apply (endLin (R := Polynomial ℂ) F).injective
  rw [hY', map_smul]
  exact (smul_eq_comp_globalSmulCenter (famA X) _ Y').symm

end A

section B

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear

/-- **C5 (b), abstract form.** Let `N` be an endomorphism of `K` with `N ≫ N = d • 𝟙` that is
not a constant, and suppose no nonzero non-injective endomorphism of `K` vanishes at a point.
Then no `N - c • 𝟙` vanishes at a point. -/
theorem not_vanishesAt_sub_smul_of {X : Over (Spec (.of ℂ))} {K : X.left.Modules} (N : K ⟶ K)
    (d : ℂ) (hN : N ≫ N = d • 𝟙 K) (hns : ∀ c : ℂ, N ≠ c • 𝟙 K)
    (hK : ∀ V : K ⟶ K, V ≠ 0 → ¬ Mono V → ∀ x : X.left, ¬ VanishesAt V x) (c : ℂ) (x : X.left) :
    ¬ VanishesAt (N - c • 𝟙 K) x := by
  intro hv
  have hprod : ∀ a : ℂ, (N - a • 𝟙 K) ≫ (N + a • 𝟙 K) = (d - a ^ 2) • 𝟙 K := fun a => by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, hN, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp]
    module
  have hprod' : ∀ a : ℂ, (N + a • 𝟙 K) ≫ (N - a • 𝟙 K) = (d - a ^ 2) • 𝟙 K := fun a => by
    simp only [Preadditive.add_comp, Preadditive.comp_sub, hN, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp]
    module
  obtain ⟨c', hc', hv'⟩ : ∃ c' : ℂ, c' ^ 2 = d ∧ VanishesAt (N - c' • 𝟙 K) x := by
    by_cases hd : d - c ^ 2 = 0
    · exact ⟨c, by linear_combination -hd, hv⟩
    · obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq d (n := 2) (by norm_num)
      refine ⟨c', hc', ?_⟩
      have h1 : VanishesAt (𝟙 K) x := by
        have h2 := hv.comp_right ((d - c ^ 2)⁻¹ • (N + c • 𝟙 K))
        rwa [Linear.comp_smul, hprod, smul_smul, inv_mul_cancel₀ hd, one_smul] at h2
      have h3 := h1.comp_right (N - c' • 𝟙 K)
      rwa [Category.id_comp] at h3
  refine hK _ (sub_ne_zero.2 (hns c')) (fun hm => ?_) x hv'
  have h4 : (N + c' • 𝟙 K) ≫ (N - c' • 𝟙 K) = 0 ≫ (N - c' • 𝟙 K) := by
    rw [hprod', hc', sub_self, zero_smul, zero_comp]
  have h5 := (cancel_mono (N - c' • 𝟙 K)).1 h4
  exact hns (-c') (by rw [neg_smul]; exact add_eq_zero_iff_eq_neg.1 h5)

/-- **C5 (b), on a fibre identified with `K'`.** -/
theorem not_vanishesAt_fibre_of {X : Over (Spec (.of ℂ))} {F : (fam X).Modules}
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F)
    (b : Module.Basis (Fin 2) (Polynomial ℂ) (End F)) (f : Polynomial ℂ) (h0 : b 0 = 1)
    (hf : b 1 * b 1 = f • (1 : End F)) (l : ℂ) {K' : X.left.Modules}
    (i : (Scheme.Modules.pullback (fibreSection X l)).obj F ≅ K')
    (hK' : ∀ V : K' ⟶ K', V ≠ 0 → ¬ Mono V → ∀ x : X.left, ¬ VanishesAt V x) (c : ℂ)
    (x : X.left) :
    ¬ VanishesAt ((Scheme.Modules.pullback (fibreSection X l)).map
      (endLin (R := Polynomial ℂ) F (b 1)) - c • 𝟙 _) x := by
  refine not_vanishesAt_sub_smul_of _ (f.eval l) ?_
    (pullback_fibreSection_map_ne_smul hF b h0 l) (fun V hV hm y hvan => ?_) c x
  · have h2 := pullback_fibreSection_map_smul l f (𝟙 F)
    rw [KernelsPicZero.linearOverBase_eq_modulesLinear] at h2
    rw [← Functor.map_comp, ← endLin_mul, hf, map_smul, endLin_one, h2,
      CategoryTheory.Functor.map_id]
  · refine hK' (i.inv ≫ V ≫ i.hom) (fun h0' => hV ?_) (fun hm' => hm ?_) y
      ((hvan.comp_right i.hom).comp_left i.inv)
    · have h1 := congrArg (fun k => i.hom ≫ k ≫ i.inv) h0'
      simpa using h1
    · have h1 : V = i.hom ≫ (i.inv ≫ V ≫ i.hom) ≫ i.inv := by simp
      rw [h1]
      infer_instance

end B

section LM

open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **C5 (b), chart `l`.** For every `l`, every constant `c` and every point `x` of `X`, the
restriction of `Y₀ - c` to `X × {l}` does not vanish at `x`. -/
theorem not_vanishesAt_fibre_lmE (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _)) (l c : ℂ)
    (x : X.left) :
    ¬ VanishesAt ((Scheme.Modules.pullback (fibreSection X l)).map
      (endLin (R := Polynomial ℂ) _ (b₀ 1)) - c • 𝟙 _) x := by
  have hyp := hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have := hyp.1
  have := hyp.2.1
  exact not_vanishesAt_fibre_of
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
      (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq
        hφ).1)) b₀ f h₀ hf l (kerFibreIso hyp.2.2.1 φ q hyp.2.2.2.1 l)
    (fun V hV hm y => by
      obtain ⟨P, hP, u, hp, hu, -⟩ := exists_picZero_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs
        h2 q φ hq hφ l V hV hm
      exact not_vanishesAt_kernel_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l P
        hp u hu V hV y) c x

/-- **C5 (b), chart `∞`.** -/
theorem not_vanishesAt_fibre_lmE_infty (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _)) (l c : ℂ)
    (x : X.left) :
    ¬ VanishesAt ((Scheme.Modules.pullback (fibreSection X l)).map
      (endLin (R := Polynomial ℂ) _ (b₁ 1)) - c • 𝟙 _) x := by
  obtain ⟨hφ0, hq'⟩ := swap_hypotheses q φ hq hφ
  have hyp := hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs φ q hφ0 hq'
  have := hyp.1
  have := hyp.2.1
  exact not_vanishesAt_fibre_of
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
      (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq
        hφ).2.1)) b₁ f₁ h₁ hf₁ l (kerFibreIso hyp.2.2.1 q φ hyp.2.2.2.1 l)
    (fun V hV hm y => by
      obtain ⟨P, hP, u, hp, hu, -⟩ :=
        exists_picZero_kernel_infty hdim hamp n hn hh0 hNS t D K hKc s hD hs
          h2 q φ hq hφ l V hV hm
      exact not_vanishesAt_kernel_pencil_infty hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq
        hφ l P hp u hu V hV y) c x

/-- **C5 (c), chart `l`.** At every point `z` of `X × 𝔸¹` the stalk of `F₀ = ker Ψ` has a basis
`(v, Y₀ v)`: it is free of rank one over `𝒪_z[y]/(y² - f)`. -/
theorem isCyclicAt_lmE (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _)) (z : fam X) :
    IsCyclicAt (endLin (R := Polynomial ℂ) _ (b₀ 1)) (polyFn X f) z :=
  isCyclicAt_of_forall_closed
    (h2 ▸ (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).1) _ f
    (by rw [← endLin_mul, hf, map_smul, endLin_one])
    (fun l x _ c => not_vanishesAt_fibre_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ
      b₀ f h₀ hf l c x) z

/-- **C5 (c), chart `∞`.** -/
theorem isCyclicAt_lmE_infty (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _)) (z : fam X) :
    IsCyclicAt (endLin (R := Polynomial ℂ) _ (b₁ 1)) (polyFn X f₁) z :=
  isCyclicAt_of_forall_closed
    (h2 ▸ (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).2.1) _ f₁
    (by rw [← endLin_mul, hf₁, map_smul, endLin_one])
    (fun l x _ c => not_vanishesAt_fibre_lmE_infty hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ
      hq hφ b₁ f₁ h₁ hf₁ l c x) z

end LM

end AbelianPetri.Spectral.SpectralLine
