/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.PencilEndAlgebra
import AbelianPetri.Spectral.PencilEndSections
import AbelianPetri.Spectral.PencilEndFibre

/-!
# C3 on one chart: the endomorphism algebra of the kernel family is `ℂ[T] ⊕ ℂ[T] Y`, `Y² = f`

Plan J v2, lemma C3, for a pencil (`h⁰(A) = 2`), on each of the two charts of `X × ℙ¹`.

"Traceless" is realised without a trace map. `End(F)` is a free `ℂ[T]`-module of rank `2` in
which `1` is primitive; hence (`PencilEndAlgebra.exists_basis_one_mul_self_eq`) it has a basis
`(1, Y)` with `Y * Y = f • 1`. The line `ℂ[T] Y` is the module of traceless endomorphisms: it is
free of rank `1`, its elements have scalar square, and an element of `End(F)` with scalar square
lies in `ℂ[T] 1` or in `ℂ[T] Y` (`PencilEndAlgebra.eq_smul_one_or_eq_smul_of_mul_self_eq`); `Y`
is unique up to a unit of `ℂ[T]`, i.e. a nonzero constant, and `f` up to its square
(`PencilEndAlgebra.exists_unit_smul_of_two_normalForms`).

## What is proved

* `endLin`: `End F ≃ₗ (F ⟶ F)` in a linear category (the two are not the same type).
* `HasNormalForm R F`: `End F` is free of rank `2` over `R` with a basis `(1, Y)`,
  `Y * Y = f • 1`; `HasNormalForm.exists_hom`: the same with morphisms, `Y ≫ Y = f • 𝟙` and
  every endomorphism is `a • 𝟙 + c • Y` for a unique `(a, c)`.
* `free_finite_end`, `exists_finrank_end_fibre_eq`: for a finite locally free sheaf `F` on a
  proper flat `P → Spec A`, `A` a principal ideal domain, `End(F)` is a finite free `A`-module,
  and its rank is `dim End` of the fibre of `F` over every point of a dense open of `Spec A`
  (from the kernel models of `PencilEndSections`).
* `hasNormalForm_of`: the normal form for `ker Ψ` on `X × 𝔸¹`, when it is finite locally free,
  no fibre kernel is zero, and `dim End(ker(φ - l q)) = 2` for infinitely many `l`.
* `hasNormalForm_lmE`, `hasNormalForm_lmE_infty`: the normal form on both charts for the
  Lazarsfeld–Mukai pencil with `h⁰(A) = 2`, under the hypotheses of `Spectral/NoSections.lean`
  (`q` the canonical quotient).

The `ℂ[T]`-linear structure is `famLinear X = Scheme.Modules.linearOverBase (famA X)`; a scalar
acts by composition with `globalSmulCenter` (`PencilEndFibre.smul_eq_comp_globalSmulCenter`,
`PencilEndFibre.X_smul`).

## What is NOT proved here

* `f ≠ 0`, and that `f` is not a square: not in this file.
* No trace map is constructed: "traceless" is the line `ℂ[T] Y` above.
* The comparison of the two charts is in `PencilEnd.lean`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri.Spectral.PencilEnd

open PencilEndAlgebra PencilEndSections PencilEndFibre PencilFamily

section Linear

variable {C : Type*} [Category C] [Preadditive C] {R : Type*} [CommRing R] [Linear R C]

/-- `End F` and `F ⟶ F`, linearly. -/
def endLin (F : C) : End F ≃ₗ[R] (F ⟶ F) :=
  { End.addEquiv with map_smul' := fun _ _ => rfl }

@[simp] theorem endLin_one (F : C) : endLin (R := R) F 1 = 𝟙 F := rfl

@[simp] theorem endLin_mul (F : C) (x y : End F) :
    endLin (R := R) F (x * y) = endLin (R := R) F y ≫ endLin (R := R) F x := rfl

/-- **The rank-2 normal form of an endomorphism algebra**: `End F` is free of rank `2` over
`R`, with a basis `(1, Y)` such that `Y * Y = f • 1`. -/
def HasNormalForm (R : Type*) [CommRing R] [Linear R C] (F : C) : Prop :=
  Module.Free R (End F) ∧ Module.Finite R (End F) ∧ Module.finrank R (End F) = 2 ∧
    ∃ (b : Module.Basis (Fin 2) R (End F)) (f : R), b 0 = 1 ∧ b 1 * b 1 = f • (1 : End F)

/-- The normal form, in terms of morphisms: `Y ≫ Y = f • 𝟙`, and every endomorphism is
`a • 𝟙 + c • Y` for a unique pair `(a, c)`. -/
theorem HasNormalForm.exists_hom {F : C} (h : HasNormalForm R F) :
    ∃ (Y : F ⟶ F) (f : R), Y ≫ Y = f • 𝟙 F ∧ (∀ Z : F ⟶ F, ∃ a c : R, Z = a • 𝟙 F + c • Y) ∧
      ∀ a c : R, a • 𝟙 F + c • Y = 0 → a = 0 ∧ c = 0 := by
  obtain ⟨-, -, -, b, f, h0, h1⟩ := h
  refine ⟨endLin (R := R) F (b 1), f, ?_, fun Z => ?_, fun a c hac => ?_⟩
  · rw [← endLin_mul, h1, map_smul, endLin_one]
  · refine ⟨b.repr ((endLin (R := R) F).symm Z) 0, b.repr ((endLin (R := R) F).symm Z) 1, ?_⟩
    have hZ := b.sum_repr ((endLin (R := R) F).symm Z)
    rw [Fin.sum_univ_two, h0] at hZ
    rw [← endLin_one (R := R), ← map_smul, ← map_smul, ← map_add, hZ, LinearEquiv.apply_symm_apply]
  · have hli := Fintype.linearIndependent_iff.1 b.linearIndependent ![a, c] (by
      rw [Fin.sum_univ_two, h0]
      apply (endLin (R := R) F).injective
      simpa using hac)
    exact ⟨hli 0, hli 1⟩

end Linear

section General

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {P : Scheme.{0}}
  (f : P ⟶ Spec (.of A)) [IsProper f] [Flat f] (F : P.Modules)
  (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F)

include hF in
/-- **Endomorphisms of a vector bundle on a proper flat family over a principal ideal domain
form a finite free module.** -/
theorem free_finite_end :
    letI := Scheme.Modules.linearOverBase f
    Module.Free A (End F) ∧ Module.Finite A (End F) := by
  let := Scheme.Modules.linearOverBase f
  suffices h : Module.Free A (F ⟶ F) ∧ Module.Finite A (F ⟶ F) from
    ⟨Module.Free.of_equiv' h.1 (endLin F).symm,
      @Module.Finite.equiv _ _ _ _ _ _ _ _ h.2 (endLin F).symm⟩
  refine free_of_localModels fun p hp => ?_
  have : p.IsPrime := hp.isPrime
  obtain ⟨g, hg, r, β, D, -, ⟨e⟩, -⟩ := exists_endModel f F hF p
  exact ⟨g, hg, r, ((LinearMap.ker (Matrix.mulVecLin
    (D.map (algebraMap A (Localization.Away g))))).subtype.restrictScalars A).comp e.toLinearMap,
    (Subtype.val_injective).comp e.injective⟩

include hF in
/-- **Its rank is the dimension of the endomorphisms of the general fibre.** -/
theorem exists_finrank_end_fibre_eq :
    ∃ g : A, g ≠ 0 ∧ ∀ (κ : Type) [Field κ] (χ : A →+* κ), χ g ≠ 0 →
      ∀ {X' : Scheme.{0}} {f' : X' ⟶ Spec (.of κ)} {g' : X' ⟶ P},
        IsPullback g' f' f (Spec.map (CommRingCat.ofHom χ)) →
        (letI := Scheme.Modules.linearOverBase f'
         Module.finrank κ
           ((Scheme.Modules.pullback g').obj F ⟶ (Scheme.Modules.pullback g').obj F)) =
        (letI := Scheme.Modules.linearOverBase f
         Module.finrank A (End F)) := by
  let := Scheme.Modules.linearOverBase f
  obtain ⟨g, hg, r, ⟨e⟩, h⟩ := exists_endModel_of_isDomain f F hF
  have hff := free_finite_end f F hF
  have := hff.1
  have := hff.2
  refine ⟨g, hg, fun κ _ χ hχ X' f' g' sq => ?_⟩
  rw [h κ χ hχ sq]
  have e' : LocalizedModule (Submonoid.powers g) (End F) ≃ₗ[A]
      LocalizedModule (Submonoid.powers g) (F ⟶ F) :=
    (IsLocalizedModule.mapEquiv (Submonoid.powers g)
      (LocalizedModule.mkLinearMap (Submonoid.powers g) (End F))
      (LocalizedModule.mkLinearMap (Submonoid.powers g) (F ⟶ F))
      (Localization (Submonoid.powers g)) (endLin F)).restrictScalars A
  exact (finrank_eq_of_localizedModule_equiv g hg r (e'.trans e)).symm

end General

section Chart

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- The `ℂ[T]`-linear structure on the sheaves of modules of `X × 𝔸¹`: `T` acts through the
coordinate (`PencilEndFibre.X_smul`). -/
noncomputable abbrev famLinear (X : Over (Spec (.of ℂ))) :
    Linear (Polynomial ℂ) (fam X).Modules :=
  Scheme.Modules.linearOverBase (famA X)

attribute [local instance] famLinear

variable {X : Over (Spec (.of ℂ))} [IsProper X.hom] {E Q : X.left.Modules}

/-- A polynomial that divides `1` in a module where no `T - l` does is a unit. -/
theorem isUnit_of_smul_eq {N : Type*} [AddCommGroup N] [Module (Polynomial ℂ) N] {e : N}
    (h : ∀ (l : ℂ) (y : N), (Polynomial.X - Polynomial.C l : Polynomial ℂ) • y ≠ e)
    (r : Polynomial ℂ) (y : N) (hr : r • y = e) : IsUnit r := by
  by_contra hu
  have hdeg : r.degree ≠ 0 := fun h0 => by
    have hr0 : r ≠ 0 := fun h => by simp [h] at h0
    exact hu (Polynomial.isUnit_iff_degree_eq_zero.2 h0)
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root r hdeg
  obtain ⟨r', rfl⟩ := Polynomial.dvd_iff_isRoot.2 hl
  exact h l (r' • y) (by rw [← hr, mul_smul])

/-- **C3 on one chart, general form.** -/
theorem hasNormalForm_of [Flat X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent]
    (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel (pencilFamily φ q)))
    (hnz : ∀ l : ℂ, ¬ IsZero (kernel (φ - l • q)))
    (hinf : {l : ℂ | Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2}.Infinite) :
    HasNormalForm (Polynomial ℂ) (kernel (pencilFamily φ q)) := by
  have hff := free_finite_end (famA X) _ hF
  have hfree : Module.Free (Polynomial ℂ) (End (kernel (pencilFamily φ q))) := hff.1
  have hfin : Module.Finite (Polynomial ℂ) (End (kernel (pencilFamily φ q))) := hff.2
  let eL : End (kernel (pencilFamily φ q)) ≃ₗ[Polynomial ℂ]
    (kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) := endLin (kernel (pencilFamily φ q))
  obtain ⟨g, hg, hfib⟩ := exists_finrank_end_fibre_eq (famA X) _ hF
  obtain ⟨l, hl2, hlg⟩ : ∃ l : ℂ, Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2 ∧
      g.eval l ≠ 0 := by
    obtain ⟨l, hl, hlr⟩ := (hinf.sdiff (Polynomial.finite_setOfPred_isRoot hg)).nonempty
    exact ⟨l, hl, hlr⟩
  have hrank : Module.finrank (Polynomial ℂ) (End (kernel (pencilFamily φ q))) = 2 := by
    have h1 := hfib ℂ (Polynomial.evalRingHom l) hlg (isPullback_fibre l)
    rw [KernelsPicZero.linearOverBase_eq_modulesLinear] at h1
    exact h1.symm.trans ((finrank_end_fibre hQ φ q h l).trans hl2)
  refine ⟨hfree, hfin, hrank, ?_⟩
  have h2 : IsUnit (2 : Polynomial ℂ) :=
    (Polynomial.isUnit_C (x := (2 : ℂ))).2 (isUnit_iff_ne_zero.2 two_ne_zero)
  exact exists_basis_one_mul_self_eq h2 hrank
    (isUnit_of_smul_eq fun l y hy => smul_ne_id_of_not_isZero hQ φ q h l (hnz l) (eL y)
      (by rw [← map_smul, hy]; rfl))

end Chart

section LM

open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction PencilChart
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- The set of `l` with `dim End(ker(φ - l q)) = 2` is carried by `l ↦ l⁻¹` into the same set
for the swapped pair. -/
theorem infinite_swap {E Q : X.left.Modules} (φ q : E ⟶ Q)
    (h : {l : ℂ | Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2}.Infinite) :
    {l : ℂ | Module.finrank ℂ (kernel (q - l • φ) ⟶ kernel (q - l • φ)) = 2}.Infinite := by
  refine ((h.sdiff (Set.finite_singleton 0)).image inv_injective.injOn).mono ?_
  rintro _ ⟨l, ⟨hl, hl0⟩, rfl⟩
  exact (finrank_end_eq_of_iso (kernelSwapIso φ q hl0)).symm.trans hl

/-- **C3, chart `l`, for a pencil (`h⁰(A) = 2`).** The `ℂ[T]`-algebra of endomorphisms of
`F₀ = ker Ψ` on `X × 𝔸¹` is free of rank `2` with a basis `(1, Y₀)`, `Y₀² = f`. -/
theorem hasNormalForm_lmE (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    HasNormalForm (Polynomial ℂ) (kernel (pencilFamily φ q)) := by
  have : IsIntegral X.left := inferInstance
  obtain ⟨hEq, hQq, hQt, h, hrk⟩ :=
    hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  refine hasNormalForm_of hQt φ q h
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
      (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq
        hφ).1)) (fun l hz => ?_)
    (infinite_finrank_end_kernel_eq_two hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS
      φ hφ hdeg hg)
  have h3 := (hrk l).symm.trans (rk_eq_zero_of_isZero hz)
  omega

/-- **C3, chart `∞`, for a pencil.** The `ℂ[S]`-algebra of endomorphisms of `F₁ = ker Ψ_∞` on
`X × 𝔸¹` is free of rank `2` with a basis `(1, Y₁)`, `Y₁² = f₁`. -/
theorem hasNormalForm_lmE_infty (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    HasNormalForm (Polynomial ℂ) (kernel (pencilFamilyInfty φ q)) := by
  have : IsIntegral X.left := inferInstance
  obtain ⟨hφ0, hq'⟩ := swap_hypotheses q φ hq hφ
  obtain ⟨hEq, hQq, hQt, h, hrk⟩ :=
    hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs φ q hφ0 hq'
  refine hasNormalForm_of hQt q φ h
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
      (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq
        hφ).2.1)) (fun l hz => ?_)
    (infinite_swap φ q
      (infinite_finrank_end_kernel_eq_two hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w
        hS φ hφ hdeg hg))
  have h3 := (hrk l).symm.trans (rk_eq_zero_of_isZero hz)
  omega

end LM

end AbelianPetri.Spectral.PencilEnd
