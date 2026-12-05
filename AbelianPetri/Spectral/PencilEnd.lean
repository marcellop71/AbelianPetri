/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.PencilEndChart
import AbelianPetri.Spectral.PencilEndRestrict

/-!
# C3 for a pencil: the endomorphism `Y_F` of the kernel family on `X × ℙ¹`, chart by chart

Plan J v2, lemma C3, rank-2 case (`h⁰(A) = 2`). The kernel family `F` on `X × ℙ¹` is given by
its two charts `F₀ = ker Ψ`, `F₁ = ker Ψ_∞` on `X × 𝔸¹` and the gluing isomorphism
`PencilChart.glueIso` over `X × 𝔾_m`. This file compares the normal forms of the two charts
(`PencilEndChart.lean`) and proves `f ≠ 0`.

## What is proved

* `hasNormalForm_gm`: over `X × 𝔾_m` the endomorphisms of the restriction of `F₀` form a free
  `ℂ[T, T⁻¹]`-module of rank `2` with a basis `(1, Z)`, `Z²` scalar.
* `chartEnd`, `chartEnd_smul`, `chartEnd_mul_self`, `chartEnd_sub_ne_smul`: restriction of an
  endomorphism through a chart `T ↦ a` is semilinear along `Polynomial.aeval a`, and the
  restriction of the generator `Y` of a normal form is congruent to no constant modulo any
  `T - l`, `l ≠ 0` (from `PencilEndRestrict.exists_eq_comp_of_pullback_map_eq_zero`, C5 (a)).
* `comparison_of` (general `E`, `Q`), `comparison_lmE`: for ANY normal forms `(1, Y₀)`,
  `Y₀² = f`, of `F₀` and `(1, Y₁)`, `Y₁² = f₁`, of `F₁` there are an
  integer `m` and `c ≠ 0` with `glue ≫ Y₁|_{𝔾_m} ≫ glue⁻¹ = (c T^{-m}) • Y₀|_{𝔾_m}`,
  `f₁(1/T) = c² T^{-2m} f(T)`; for the Lazarsfeld–Mukai pencil moreover `f ≠ 0`, `m ≥ 0`,
  `deg f ≤ 2m`, `f₁ = c² · f.reflect (2m)`.
* `eval_ne_zero_of_idempotent`, `ne_zero_lmE`: `f(l) ≠ 0` wherever `ker(φ - l q)` has a
  `2`-dimensional endomorphism algebra with a nontrivial idempotent; hence `f ≠ 0`.
* `exists_normalForms_lmE`: the normalised statement (`c = 1`): normal forms with `f ≠ 0`,
  `deg f ≤ 2m`, `f₁ = f.reflect (2 * m)` (the convention of `DoubleCover.SheafData`) and
  `Y₁ = T^{-m} Y₀` over `X × 𝔾_m`.

## What is NOT proved here

* Uniqueness of `m` is not stated as a separate theorem (it follows from the displayed relation
  since `(1, Y₀|_{𝔾_m})` is a basis; the units of `ℂ[T, T⁻¹]` are the `c T^k`).
* That `f` is not a square, that `F` is locally free over `𝒪[Y_F]`, and the spectral sheaf: not
  in this file.
* No sheaf on `X × ℙ¹` is constructed: the statements are about the two charts and `glueIso`.
* The quasi-coherence of `E`, `Q`, the finite type of `Q` and the two families of epimorphisms
  enter `comparison_lmE` and `exists_normalForms_lmE` as arguments, because `glueIso` depends on
  them; they are provided by `PencilEndFibre.hypotheses_lmE` and `PencilChart.swap_hypotheses`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

namespace AbelianPetri.Spectral.PencilEnd

open PencilEndAlgebra PencilEndSections PencilEndFibre PencilEndRestrict PencilFamily PencilChart

section Algebra

/-- In a basis `(1, Y)`, no `Y - a` is divisible by a non-unit. -/
theorem basis_one_sub_ne_smul {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (b : Module.Basis (Fin 2) R E) (h0 : b 0 = 1) {r : R} (hr : ¬ IsUnit r) (a : R) (z : E) :
    b 1 - a • (1 : E) ≠ r • z := by
  intro h
  have h1 := congrArg (fun x => b.repr x 1) h
  simp only [map_sub, map_smul, ← h0, Module.Basis.repr_self, Finsupp.coe_sub, Finsupp.coe_smul,
    Pi.sub_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at h1
  rw [Finsupp.single_eq_of_ne (by decide), mul_zero, sub_zero] at h1
  exact hr (isUnit_iff_exists_inv.2 ⟨_, h1.symm⟩)

theorem two_ne_zero_laurent : (2 : LaurentPolynomial ℂ) ≠ 0 := fun h => by
  have h1 := congrArg (evalAt 1 one_ne_zero) h
  rw [map_ofNat, map_zero] at h1
  exact two_ne_zero h1

/-- **A basis `(1, y)` from a normal form and an element of scalar square** that is congruent to
no constant modulo any `T - l`, `l ≠ 0`. -/
theorem exists_basis_of_not_dvd {N : Type*} [Ring N] [Algebra (LaurentPolynomial ℂ) N]
    (b : Module.Basis (Fin 2) (LaurentPolynomial ℂ) N) (h : LaurentPolynomial ℂ) (hb0 : b 0 = 1)
    (hb1 : b 1 * b 1 = h • (1 : N)) (y : N) (g : LaurentPolynomial ℂ)
    (hy : y * y = g • (1 : N))
    (hnd : ∀ l : ℂ, l ≠ 0 → ∀ (c : ℂ) (z : N),
      y - (C c : LaurentPolynomial ℂ) • (1 : N) ≠
        Polynomial.toLaurent (Polynomial.X - Polynomial.C l) • z) :
    ∃ b' : Module.Basis (Fin 2) (LaurentPolynomial ℂ) N, b' 0 = 1 ∧ b' 1 = y := by
  rcases eq_smul_one_or_eq_smul_of_mul_self_eq two_ne_zero_laurent b h hb0 hb1 hy with
    ⟨a, ha⟩ | ⟨c, hc⟩
  · exfalso
    have hk : a - C (evalAt 1 one_ne_zero a) ∈ RingHom.ker (evalAt 1 one_ne_zero) := by
      rw [RingHom.mem_ker, map_sub, evalAt_C, sub_self]
    rw [ker_evalAt, Ideal.mem_span_singleton] at hk
    obtain ⟨d, hd⟩ := hk
    exact hnd 1 one_ne_zero (evalAt 1 one_ne_zero a) (d • 1) (by
      rw [ha, ← sub_smul, hd, mul_smul])
  · have hdvd : ∀ l : ℂ, l ≠ 0 →
        ¬ Polynomial.toLaurent (Polynomial.X - Polynomial.C l) ∣ c := by
      rintro l hl ⟨d, rfl⟩
      exact hnd l hl 0 (d • b 1) (by rw [hc, map_zero, zero_smul, sub_zero, mul_smul])
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hdvd 1 one_ne_zero (dvd_zero _)
    obtain ⟨c0, k, hc0', rfl⟩ := exists_eq_C_mul_T_of_not_dvd hc0 hdvd
    refine ⟨b.unitsSMul ![1, (isUnit_C_mul_T hc0' k).unit], ?_, ?_⟩
    · rw [Module.Basis.unitsSMul_apply]
      simp [hb0]
    · rw [Module.Basis.unitsSMul_apply, hc]
      simp [Units.smul_def]

theorem aeval_T_one (p : Polynomial ℂ) :
    Polynomial.aeval (T 1 : LaurentPolynomial ℂ) p = Polynomial.toLaurent p := by
  have : (Polynomial.aeval (T 1 : LaurentPolynomial ℂ) : Polynomial ℂ →ₐ[ℂ] _).toRingHom =
      Polynomial.toLaurent :=
    Polynomial.ringHom_ext (fun a => by simp [LaurentPolynomial.algebraMap_apply])
      (by simp [Polynomial.toLaurent_X])
  exact congrArg (fun k : Polynomial ℂ →+* LaurentPolynomial ℂ => k p) this

theorem aeval_T_neg_one (p : Polynomial ℂ) :
    Polynomial.aeval (T (-1) : LaurentPolynomial ℂ) p = invert (Polynomial.toLaurent p) := by
  have : (Polynomial.aeval (T (-1) : LaurentPolynomial ℂ) : Polynomial ℂ →ₐ[ℂ] _).toRingHom =
      (invert : LaurentPolynomial ℂ ≃ₐ[ℂ] _).toAlgHom.toRingHom.comp Polynomial.toLaurent :=
    Polynomial.ringHom_ext (fun a => by simp [LaurentPolynomial.algebraMap_apply])
      (by simp [Polynomial.toLaurent_X])
  exact congrArg (fun k : Polynomial ℂ →+* LaurentPolynomial ℂ => k p) this

/-- Evaluation at `l ≠ 0`, as a `ℂ`-algebra map. -/
noncomputable def evalAlg (l : ℂ) (hl : l ≠ 0) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ :=
  { evalAt l hl with
    commutes' := fun c => by
      rw [LaurentPolynomial.algebraMap_apply]
      exact evalAt_C l hl c }

@[simp] theorem evalAlg_apply (l : ℂ) (hl : l ≠ 0) (a : LaurentPolynomial ℂ) :
    evalAlg l hl a = evalAt l hl a := rfl

/-- In a `2`-dimensional `ℂ`-algebra with a nontrivial idempotent, an element of square zero is
zero (the algebra is `ℂ × ℂ`). -/
theorem eq_zero_of_mul_self_eq_zero {A : Type*} [Ring A] [Algebra ℂ A]
    (hA : Module.finrank ℂ A = 2) (e : A) (he : e * e = e) (he0 : e ≠ 0) (he1 : e ≠ 1) (y : A)
    (hy : y * y = 0) : y = 0 := by
  have hli : LinearIndependent ℂ ![(1 : A), e] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h1 : (s + t) • e = 0 := by
      have h2 := congrArg (fun x => x * e) hst
      simp only [add_mul, smul_mul_assoc, one_mul, he, zero_mul] at h2
      rw [add_smul]
      exact h2
    have hst' : s + t = 0 := (smul_eq_zero.1 h1).resolve_right he0
    have h3 : s • ((1 : A) - e) = 0 := by
      rw [smul_sub, sub_eq_zero]
      have h4 : t = -s := by linear_combination hst'
      rw [h4, neg_smul, add_neg_eq_zero] at hst
      exact hst
    have hs : s = 0 := (smul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 (Ne.symm he1))
    exact ⟨hs, by rw [hs, zero_add] at hst'; exact hst'⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hA])
  have hB : ∀ i, B i = ![(1 : A), e] i := fun i => by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hy' : y = B.repr y 0 • (1 : A) + B.repr y 1 • e := by
    have h1 := B.sum_repr y
    rw [Fin.sum_univ_two, hB 0, hB 1] at h1
    exact h1.symm
  generalize B.repr y 0 = α at hy'
  generalize B.repr y 1 = β at hy'
  have h2 : (α * α) • (1 : A) + (2 * α * β + β * β) • e = 0 := by
    rw [← hy, hy']
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he, smul_add,
      smul_smul]
    module
  obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 hli _ _ h2
  have hα : α = 0 := mul_self_eq_zero.1 h3
  rw [hα] at h4
  have hβ : β = 0 := mul_self_eq_zero.1 (by simpa using h4)
  rw [hy', hα, hβ, zero_smul, zero_smul, add_zero]

end Algebra

section Gm

open Stacks.RegularSequence

variable (X : Over (Spec (.of ℂ)))

/-- A `ℂ`-point of `𝔾_m`. -/
noncomputable abbrev gmPt (χ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) : Spec (.of ℂ) ⟶ gm :=
  Spec.map (CommRingCat.ofHom χ.toRingHom)

theorem gmPt_gmStr (χ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) : gmPt χ ≫ gmStr = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

/-- The fibre of `X × 𝔾_m` over a point. -/
noncomputable def gmSection (χ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) : X.left ⟶ famGm X :=
  pullback.lift (𝟙 X.left) (X.hom ≫ gmPt χ) (by
    rw [Category.assoc, gmPt_gmStr, Category.comp_id, Category.id_comp])

variable {X}

theorem isPullback_gmSection (χ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    IsPullback (gmSection X χ) X.hom (famGmA X) (gmPt χ) := by
  have hr : IsPullback (famGmX X) (famGmA X) X.hom gmStr := IsPullback.of_hasPullback _ _
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) hr
  rw [show gmSection X χ ≫ famGmX X = 𝟙 _ from pullback.lift_fst _ _ _, gmPt_gmStr]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem gmSection_chart (χ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (a : LaurentPolynomial ℂ) :
    gmSection X χ ≫ chart X a = fibreSection X (χ a) := by
  apply pullback.hom_ext
  · rw [Category.assoc, chart_famX, fibreSection_famX]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, chart_famA, fibreSection_famA, ← Category.assoc,
      show gmSection X χ ≫ famGmA X = X.hom ≫ gmPt χ from pullback.lift_snd _ _ _,
      Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    · simpa [LaurentPolynomial.algebraMap_apply] using χ.commutes x
    · simp


/-- The `ℂ[T, T⁻¹]`-linear structure on the sheaves of modules of `X × 𝔾_m`. -/
noncomputable abbrev famGmLinear (X : Over (Spec (.of ℂ))) :
    Linear (LaurentPolynomial ℂ) (famGm X).Modules :=
  Scheme.Modules.linearOverBase (famGmA X)

attribute [local instance] famLinear famGmLinear

/-- Restriction of an endomorphism to `X × 𝔾_m` through the chart `T ↦ a`, transported by an
isomorphism `e`. -/
noncomputable def chartEnd (a : LaurentPolynomial ℂ) {F : (fam X).Modules}
    {G : (famGm X).Modules} (e : G ≅ (Scheme.Modules.pullback (chart X a)).obj F) (W : F ⟶ F) :
    G ⟶ G :=
  e.hom ≫ (Scheme.Modules.pullback (chart X a)).map W ≫ e.inv

section

variable (a : LaurentPolynomial ℂ) {F : (fam X).Modules} {G : (famGm X).Modules}
  (e : G ≅ (Scheme.Modules.pullback (chart X a)).obj F)

@[simp] theorem chartEnd_id : chartEnd a e (𝟙 F) = 𝟙 G := by
  simp [chartEnd]

theorem chartEnd_comp (U V : F ⟶ F) : chartEnd a e (U ≫ V) = chartEnd a e U ≫ chartEnd a e V := by
  simp [chartEnd]

theorem chartEnd_sub (U V : F ⟶ F) : chartEnd a e (U - V) = chartEnd a e U - chartEnd a e V := by
  simp [chartEnd]

theorem chartEnd_smul (r : Polynomial ℂ) (U : F ⟶ F) :
    chartEnd a e (r • U) = Polynomial.aeval a r • chartEnd a e U := by
  have h := pullback_map_smul (famA X) (famGmA X) (chart X a)
    (Polynomial.aeval a : Polynomial ℂ →ₐ[ℂ] _).toRingHom (chart_famA a) r U
  rw [chartEnd, h, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- If the restriction of `chartEnd a e W` to the fibre over `χ` vanishes, so does the
restriction of `W` to the fibre over `χ a`. -/
theorem pullback_fibreSection_eq_zero_of_chartEnd (χ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (W : F ⟶ F)
    (h : (Scheme.Modules.pullback (gmSection X χ)).map (chartEnd a e W) = 0) :
    (Scheme.Modules.pullback (fibreSection X (χ a))).map W = 0 := by
  have h1 : (Scheme.Modules.pullback (gmSection X χ)).map
      ((Scheme.Modules.pullback (chart X a)).map W) = 0 := by
    have h2 : (Scheme.Modules.pullback (chart X a)).map W = e.inv ≫ chartEnd a e W ≫ e.hom := by
      simp [chartEnd]
    rw [h2, Functor.map_comp, Functor.map_comp, h, zero_comp, comp_zero]
  have key : ∀ k : X.left ⟶ fam X, gmSection X χ ≫ chart X a = k →
      (Scheme.Modules.pullback k).map W = 0 := by
    rintro _ rfl
    have nat := (Scheme.Modules.pullbackComp (gmSection X χ) (chart X a)).hom.naturality W
    rw [Functor.comp_map, h1, zero_comp] at nat
    refine (Iso.cancel_iso_hom_left
      ((Scheme.Modules.pullbackComp (gmSection X χ) (chart X a)).app F) _ _).1 ?_
    rw [comp_zero]
    exact nat.symm
  exact key _ (gmSection_chart χ a)

include e in
/-- The fibre over `χ` of a sheaf pulled back through a chart is the fibre over `χ a`. -/
theorem nonempty_gmSection_iso (χ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    Nonempty ((Scheme.Modules.pullback (gmSection X χ)).obj G ≅
      (Scheme.Modules.pullback (fibreSection X (χ a))).obj F) := by
  have key : ∀ k : X.left ⟶ fam X, gmSection X χ ≫ chart X a = k →
      Nonempty ((Scheme.Modules.pullback (gmSection X χ)).obj G ≅
        (Scheme.Modules.pullback k).obj F) := by
    rintro _ rfl
    exact ⟨(Scheme.Modules.pullback (gmSection X χ)).mapIso e ≪≫
      (Scheme.Modules.pullbackComp (gmSection X χ) (chart X a)).app F⟩
  exact key _ (gmSection_chart χ a)

/-- Restriction to the fibre over `l ≠ 0` kills the multiples of `T - l`. -/
theorem pullback_gmSection_map_smul_eq_zero (l : ℂ) (hl : l ≠ 0) {M N : (famGm X).Modules}
    (u : M ⟶ N) :
    (Scheme.Modules.pullback (gmSection X (evalAlg l hl))).map
      (Polynomial.toLaurent (Polynomial.X - Polynomial.C l) • u) = 0 := by
  let := Scheme.Modules.linearOverBase X.hom
  have h := pullback_map_smul (famGmA X) X.hom (gmSection X (evalAlg l hl))
    (evalAlg l hl).toRingHom (pullback.lift_snd _ _ _)
    (Polynomial.toLaurent (Polynomial.X - Polynomial.C l)) u
  have h0 : (evalAlg l hl).toRingHom (Polynomial.toLaurent (Polynomial.X - Polynomial.C l)) = 0 :=
    (evalAt_eq_zero_iff l hl _).2 dvd_rfl
  rw [h, h0, zero_smul]

/-- **The restricted generator is congruent to no constant modulo `T - l`** (C5 (a)). -/
theorem chartEnd_sub_ne_smul (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F)
    (b : Module.Basis (Fin 2) (Polynomial ℂ) (End F)) (h0 : b 0 = 1) (l : ℂ) (hl : l ≠ 0) (c : ℂ)
    (z : End G) :
    (endLin (R := LaurentPolynomial ℂ) G).symm (chartEnd a e (endLin (R := Polynomial ℂ) F (b 1))) -
      (C c : LaurentPolynomial ℂ) • (1 : End G) ≠
        Polynomial.toLaurent (Polynomial.X - Polynomial.C l) • z := by
  intro heq
  have h1 : chartEnd a e (endLin (R := Polynomial ℂ) F (b 1 - Polynomial.C c • (1 : End F))) =
      Polynomial.toLaurent (Polynomial.X - Polynomial.C l) •
        endLin (R := LaurentPolynomial ℂ) G z := by
    have hC : Polynomial.aeval a (Polynomial.C c) = (C c : LaurentPolynomial ℂ) := by
      simp [LaurentPolynomial.algebraMap_apply]
    rw [map_sub, map_smul, endLin_one, chartEnd_sub, chartEnd_smul, chartEnd_id, hC, ← map_smul,
      ← heq, map_sub,
      map_smul, endLin_one, LinearEquiv.apply_symm_apply]
  have h2 := pullback_fibreSection_eq_zero_of_chartEnd a e (evalAlg l hl) _
    (h1 ▸ pullback_gmSection_map_smul_eq_zero l hl _)
  obtain ⟨Y', hY'⟩ := exists_eq_comp_of_pullback_map_eq_zero _ hF _ h2
  have h3 : b 1 - Polynomial.C c • (1 : End F) =
      (Polynomial.X - Polynomial.C (evalAlg l hl a) : Polynomial ℂ) •
        (endLin (R := Polynomial ℂ) F).symm Y' := by
    apply (endLin (R := Polynomial ℂ) F).injective
    rw [hY', map_smul, LinearEquiv.apply_symm_apply]
    exact (smul_eq_comp_globalSmulCenter (famA X) _ Y').symm
  exact basis_one_sub_ne_smul b h0 (Polynomial.not_isUnit_X_sub_C _) _ _ h3

/-- The restricted generator has scalar square. -/
theorem chartEnd_mul_self (b : Module.Basis (Fin 2) (Polynomial ℂ) (End F)) (f : Polynomial ℂ)
    (hf : b 1 * b 1 = f • (1 : End F)) :
    (endLin (R := LaurentPolynomial ℂ) G).symm
        (chartEnd a e (endLin (R := Polynomial ℂ) F (b 1))) *
      (endLin (R := LaurentPolynomial ℂ) G).symm
        (chartEnd a e (endLin (R := Polynomial ℂ) F (b 1))) =
      Polynomial.aeval a f • (1 : End G) := by
  apply (endLin (R := LaurentPolynomial ℂ) G).injective
  rw [endLin_mul, LinearEquiv.apply_symm_apply, ← chartEnd_comp, ← endLin_mul, hf, map_smul,
    endLin_one, chartEnd_smul, chartEnd_id, map_smul, endLin_one]

end

section Compare

attribute [local instance] AlgebraicGeometry.modulesLinear

variable [IsProper X.hom] [Flat X.hom] {E Q : X.left.Modules} [E.IsQuasicoherent]
  [Q.IsQuasicoherent] (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q))
  (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel (pencilFamily φ q)))
  (hnz : ∀ l : ℂ, ¬ IsZero (kernel (φ - l • q)))
  (hinf : {l : ℂ | Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2}.Infinite)

include hQ h hF hnz hinf in
/-- **The normal form over `X × 𝔾_m`**: the endomorphisms of the restriction of `ker Ψ` form a
free `ℂ[T, T⁻¹]`-module of rank `2` with a basis `(1, Z)`, `Z² ∈ ℂ[T, T⁻¹]`. -/
theorem hasNormalForm_gm :
    HasNormalForm (LaurentPolynomial ℂ)
      ((Scheme.Modules.pullback (chart X (T 1))).obj (kernel (pencilFamily φ q))) := by
  have hGf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (chart X (T 1))).obj (kernel (pencilFamily φ q))) :=
    SheafOfModules.IsFiniteLocallyFree.pullback_scheme (chart X (T 1)) _ hF
  generalize hG : (Scheme.Modules.pullback (chart X (T 1))).obj (kernel (pencilFamily φ q)) = G
    at hGf
  have e : G ≅ (Scheme.Modules.pullback (chart X (T 1))).obj (kernel (pencilFamily φ q)) :=
    eqToIso hG.symm
  have hff := free_finite_end (famGmA X) G hGf
  have hfree : Module.Free (LaurentPolynomial ℂ) (End G) := hff.1
  have hfin : Module.Finite (LaurentPolynomial ℂ) (End G) := hff.2
  obtain ⟨g, hg, hfib⟩ := exists_finrank_end_fibre_eq (famGmA X) G hGf
  have hiso : ∀ (l : ℂ) (hl : l ≠ 0), Nonempty
      ((Scheme.Modules.pullback (gmSection X (evalAlg l hl))).obj G ≅ kernel (φ - l • q)) :=
    fun l hl => by
      obtain ⟨i⟩ := nonempty_gmSection_iso (T 1) e (evalAlg l hl)
      rw [show evalAlg l hl (T 1) = l by simp] at i
      exact ⟨i ≪≫ kerFibreIso hQ φ q h l⟩
  have hrank : Module.finrank (LaurentPolynomial ℂ) (End G) = 2 := by
    obtain ⟨l, ⟨hl2, hl0⟩, hlg⟩ := ((hinf.sdiff (Set.finite_singleton 0)).sdiff
      (finite_setOf_toLaurent_dvd hg)).nonempty
    have hl0' : l ≠ 0 := hl0
    obtain ⟨i⟩ := hiso l hl0'
    have h1 := hfib ℂ (evalAlg l hl0').toRingHom ((evalAt_ne_zero_iff l hl0' g).2 hlg)
      (isPullback_gmSection (evalAlg l hl0'))
    rw [KernelsPicZero.linearOverBase_eq_modulesLinear] at h1
    exact h1.symm.trans ((finrank_end_eq_of_iso i).trans hl2)
  have : Nontrivial (End G) :=
    Module.nontrivial_of_finrank_pos (R := LaurentPolynomial ℂ) (by rw [hrank]; norm_num)
  have h2 : IsUnit (2 : LaurentPolynomial ℂ) := by
    have h3 := isUnit_C_mul_T (two_ne_zero (α := ℂ)) 0
    rwa [T_zero, mul_one, map_ofNat] at h3
  refine ⟨hfree, hfin, hrank, exists_basis_one_mul_self_eq h2 hrank
    (isUnit_of_smul_eq_one fun l hl y hy => ?_)⟩
  have h3 := pullback_gmSection_map_smul_eq_zero l hl (endLin (R := LaurentPolynomial ℂ) G y)
  rw [← map_smul, hy, endLin_one, CategoryTheory.Functor.map_id] at h3
  obtain ⟨i⟩ := hiso l hl
  exact hnz l (((IsZero.iff_id_eq_zero _).2 h3).of_iso i.symm)

include hF hnz hinf in
/-- **C3, comparison of the two charts (general form).** Two normal forms `(1, Y₀)`,
`Y₀² = f`, on the chart `l` and `(1, Y₁)`, `Y₁² = f₁`, on the chart `∞` are related over
`X × 𝔾_m` by `Y₁ = c T^{-m} Y₀` through the gluing isomorphism. -/
theorem comparison_of (h' : ∀ l : ℂ, Epi (q - l • φ))
    (hF₁ : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel (pencilFamilyInfty φ q)))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _)) :
    ∃ (m : ℤ) (c : ℂ), c ≠ 0 ∧
      (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (C c * T (-m) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1)) ∧
      invert (Polynomial.toLaurent f₁) = C (c ^ 2) * T (-2 * m) * Polynomial.toLaurent f ∧
      (f ≠ 0 → 0 ≤ m ∧ (f.natDegree : ℤ) ≤ 2 * m ∧ f₁.natDegree ≤ 2 * m.toNat ∧
        f₁ = Polynomial.C (c ^ 2) * f.reflect (2 * m.toNat)) ∧ (f = 0 → f₁ = 0) := by
  obtain ⟨-, -, -, bZ, hZ, hZ0, hZ1⟩ := hasNormalForm_gm hQ φ q h hF hnz hinf
  obtain ⟨b₀', hb₀', hb₀'1⟩ := exists_basis_of_not_dvd bZ hZ hZ0 hZ1 _ _
    (chartEnd_mul_self (T 1) (Iso.refl _) b₀ f hf)
    (fun l hl c z => chartEnd_sub_ne_smul (T 1) (Iso.refl _) hF b₀ h₀ l hl c z)
  obtain ⟨b₁', hb₁', hb₁'1⟩ := exists_basis_of_not_dvd bZ hZ hZ0 hZ1 _ _
    (chartEnd_mul_self (T (-1)) (glueIso hQ φ q h h') b₁ f₁ hf₁)
    (fun l hl c z => chartEnd_sub_ne_smul (T (-1)) (glueIso hQ φ q h h') hF₁ b₁ h₁ l hl c z)
  obtain ⟨m, c, hc, hrel, rest⟩ := pencil_comparison b₀' b₁' hb₀' hb₁' f f₁
    (by rw [hb₀'1, chartEnd_mul_self (T 1) (Iso.refl _) b₀ f hf, aeval_T_one])
    (by rw [hb₁'1, chartEnd_mul_self (T (-1)) (glueIso hQ φ q h h') b₁ f₁ hf₁, aeval_T_neg_one])
  refine ⟨m, c, hc, ?_, rest⟩
  rw [hb₀'1, hb₁'1] at hrel
  have h3 := congrArg (endLin (R := LaurentPolynomial ℂ) _) hrel
  rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h3
  simpa [chartEnd] using h3

omit [Flat X.hom] in
include hQ h hF in
/-- **`f(l) ≠ 0` at a split fibre**: if `End(ker(φ - l q))` has dimension `2` and contains a
nontrivial idempotent, the restriction of `Y₀` to the fibre is not nilpotent. -/
theorem eval_ne_zero_of_idempotent
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _)) (l : ℂ)
    (hl2 : Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2)
    (e : kernel (φ - l • q) ⟶ kernel (φ - l • q)) (he : e ≫ e = e) (he0 : e ≠ 0)
    (he1 : e ≠ 𝟙 _) : f.eval l ≠ 0 := by
  intro hfl
  generalize hW : endLin (R := Polynomial ℂ) _ (b₀ 1) = W
  have hWW : W ≫ W = f • 𝟙 _ := by
    rw [← hW, ← endLin_mul, hf, map_smul, endLin_one]
  have hy : (Scheme.Modules.pullback (fibreSection X l)).map W ≫
      (Scheme.Modules.pullback (fibreSection X l)).map W = 0 := by
    let := Scheme.Modules.linearOverBase X.hom
    rw [← Functor.map_comp, hWW, pullback_fibreSection_map_smul l f, hfl, zero_smul]
  have hz : (endLin (R := ℂ) (kernel (φ - l • q))).symm ((kerFibreIso hQ φ q h l).inv ≫
      (Scheme.Modules.pullback (fibreSection X l)).map W ≫ (kerFibreIso hQ φ q h l).hom) = 0 := by
    refine eq_zero_of_mul_self_eq_zero ((endLin (R := ℂ) _).finrank_eq.trans hl2)
      ((endLin (R := ℂ) _).symm e) ?_ ?_ ?_ _ ?_
    · apply (endLin (R := ℂ) _).injective
      rw [endLin_mul, LinearEquiv.apply_symm_apply, he]
    · exact fun h0 => he0 (by simpa using congrArg (endLin (R := ℂ) _) h0)
    · exact fun h1 => he1 (by simpa using congrArg (endLin (R := ℂ) _) h1)
    · apply (endLin (R := ℂ) _).injective
      rw [endLin_mul, LinearEquiv.apply_symm_apply, map_zero]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% hy, zero_comp, comp_zero]
  have hz' : (Scheme.Modules.pullback (fibreSection X l)).map W = 0 := by
    have h1 := congrArg (endLin (R := ℂ) _) hz
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    have h2 := congrArg (fun k => (kerFibreIso hQ φ q h l).hom ≫ k ≫
      (kerFibreIso hQ φ q h l).inv) h1
    simpa using h2
  obtain ⟨Y', hY'⟩ := exists_eq_comp_of_pullback_map_eq_zero l hF W hz'
  refine basis_one_sub_ne_smul b₀ h₀ (Polynomial.not_isUnit_X_sub_C l) 0
    (End.of Y') ?_
  apply (endLin (R := Polynomial ℂ) _).injective
  rw [zero_smul, sub_zero, hW, map_smul, hY']
  exact (smul_eq_comp_globalSmulCenter (famA X) _ Y').symm

end Compare
end Gm

section LM

open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **C3, `f ≠ 0`.** In every normal form `(1, Y₀)`, `Y₀² = f`, of the chart `l`, the
polynomial `f` is nonzero: `f(l) ≠ 0` wherever `ker(φ - l q)` splits as `P ⊕ P⁻¹`, `P² ≠ 𝒪`. -/
theorem ne_zero_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _)) : f ≠ 0 := by
  obtain ⟨hEq, hQq, hQt, h, hrk⟩ :=
    hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  obtain ⟨l, hl2, e, he, he0, he1⟩ :=
    (infinite_finrank_end_kernel_eq_two_and hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS
      φ hφ hdeg hg).nonempty
  intro hf0
  refine eval_ne_zero_of_idempotent hQt φ q h
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
      (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq
        hφ).1)) b₀ f h₀ hf l hl2 e he he0 he1 ?_
  rw [hf0, Polynomial.eval_zero]

/-- **C3, comparison of the two charts, for a pencil.** For any normal forms `(1, Y₀)`,
`Y₀² = f`, of `F₀ = ker Ψ` and `(1, Y₁)`, `Y₁² = f₁`, of `F₁ = ker Ψ_∞`, there are an integer
`m ≥ 0` and a constant `c ≠ 0` with `Y₁ = c T^{-m} Y₀` over `X × 𝔾_m` (through `glueIso`),
`f₁(1/T) = c² T^{-2m} f(T)`, `deg f ≤ 2m` and `f₁ = c² · reflect (2m) f`. -/
theorem comparison_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _)) :
    ∃ (m : ℤ) (c : ℂ), c ≠ 0 ∧
      (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (C c * T (-m) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1)) ∧
      invert (Polynomial.toLaurent f₁) = C (c ^ 2) * T (-2 * m) * Polynomial.toLaurent f ∧
      f ≠ 0 ∧ 0 ≤ m ∧ (f.natDegree : ℤ) ≤ 2 * m ∧ f₁.natDegree ≤ 2 * m.toNat ∧
        f₁ = Polynomial.C (c ^ 2) * f.reflect (2 * m.toNat) := by
  have : IsIntegral X.left := inferInstance
  have hrk := (hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).2.2.2.2
  have hch := pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  obtain ⟨m', c, hc, hrel, hinv, hne, -⟩ := comparison_of hQ φ q h
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _ (hM := hch.1))
    (fun l hz => by
      have h3 := (hrk l).symm.trans (rk_eq_zero_of_isZero hz)
      omega)
    (infinite_finrank_end_kernel_eq_two hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS
      φ hφ hdeg hg) h'
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _ (hM := hch.2.1))
    b₀ f h₀ hf b₁ f₁ h₁ hf₁
  have hf0 := ne_zero_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg
    b₀ f h₀ hf
  exact ⟨m', c, hc, hrel, hinv, hf0, hne hf0⟩

/-- **C3 for a pencil, normalised.** There are normal forms `(1, Y₀)`, `Y₀² = f`, of
`F₀ = ker Ψ` over `ℂ[T]` and `(1, Y₁)`, `Y₁² = f₁`, of `F₁ = ker Ψ_∞` over `ℂ[S]`, and `m : ℕ`,
with `f ≠ 0`, `deg f ≤ 2m`, `f₁ = reflect (2m) f` (the convention of `DoubleCover.SheafData`)
and `Y₁ = T^{-m} Y₀` over `X × 𝔾_m` through the gluing isomorphism. -/
theorem exists_normalForms_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    ∃ (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
      (f : Polynomial ℂ)
      (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
      (f₁ : Polynomial ℂ) (m : ℕ),
      b₀ 0 = 1 ∧ b₀ 1 * b₀ 1 = f • (1 : End _) ∧ b₁ 0 = 1 ∧ b₁ 1 * b₁ 1 = f₁ • (1 : End _) ∧
      f ≠ 0 ∧ f.natDegree ≤ 2 * m ∧ f₁ = f.reflect (2 * m) ∧
      (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1)) := by
  obtain ⟨-, -, -, b₀, f, h₀, hf⟩ :=
    hasNormalForm_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS
      φ hq hφ hdeg hg
  obtain ⟨-, -, -, b₁, f₁, h₁, hf₁⟩ :=
    hasNormalForm_lmE_infty hdim hamp n hn hh0 hNS t D K hKc s hD hs h2
      j q w hS φ hq hφ hdeg hg
  obtain ⟨m', c, hc, hrel, -, hf0, hm, hdegf, -, hf₁'⟩ :=
    comparison_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs
      h2 j q w hS φ hq hφ hdeg hg hQ h h' b₀ f h₀ hf b₁ f₁ h₁ hf₁
  have hu : IsUnit (Polynomial.C c⁻¹ : Polynomial ℂ) :=
    Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hc))
  have hb1 : (b₁.unitsSMul ![1, hu.unit]) 1 = (Polynomial.C c⁻¹ : Polynomial ℂ) • b₁ 1 := by
    rw [Module.Basis.unitsSMul_apply]
    simp [Units.smul_def]
  refine ⟨b₀, f, b₁.unitsSMul ![1, hu.unit], f.reflect (2 * m'.toNat), m'.toNat, h₀, hf, ?_, ?_,
    hf0, ?_, rfl, ?_⟩
  · rw [Module.Basis.unitsSMul_apply]
    simp [h₁]
  · rw [hb1, smul_mul_smul_comm, hf₁, hf₁', smul_smul, ← mul_assoc,
      ← Polynomial.C_mul, ← Polynomial.C_mul]
    have hcc : c⁻¹ * c⁻¹ * c ^ 2 = 1 := by field_simp
    rw [hcc, Polynomial.C_1, one_mul]
  · have h3 : ((2 * m'.toNat : ℕ) : ℤ) = 2 * m' := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hm]
      rfl
    exact_mod_cast h3 ▸ hdegf
  · have h4 := chartEnd_smul (T (-1)) (glueIso hQ φ q h h') (Polynomial.C c⁻¹)
      (endLin (R := Polynomial ℂ) _ (b₁ 1))
    rw [hb1, map_smul]
    have hC : Polynomial.aeval (T (-1) : LaurentPolynomial ℂ) (Polynomial.C c⁻¹) =
        (C c⁻¹ : LaurentPolynomial ℂ) := by
      simp [LaurentPolynomial.algebraMap_apply]
    rw [hC] at h4
    refine h4.trans ?_
    rw [chartEnd, hrel, smul_smul, Int.toNat_of_nonneg hm, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_mul]

end LM

end AbelianPetri.Spectral.PencilEnd
