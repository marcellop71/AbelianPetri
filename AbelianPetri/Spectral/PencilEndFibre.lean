/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.PencilChart
import AbelianPetri.Spectral.NoSections
import AbelianPetri.KernelsSymmetry
import AbelianPetri.StructureChi
import AbelianPetri.IncidenceAction
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionPoints

/-!
# Endomorphisms of the family of kernels of the pencil, on the fibres

Setting of `PencilFamily.lean` and `Spectral/PencilChart.lean`: `φ, q : E → Q` on `X` over `ℂ`,
`fam X = X × 𝔸¹`, `famA X : fam X → 𝔸¹ = Spec ℂ[T]`, `Ψ = p^*φ - T·p^*q` (`pencilFamily φ q`)
and `F = ker Ψ`, whose fibre over `l ∈ ℂ` (`fibreSection X l`) is `K_l = ker(φ - l q)`
(`kerFibreIso`). This file collects what is needed to restrict a `ℂ[T]`-algebra of endomorphisms
of `F` to the fibres.

## Linear structures

Two `ℂ`-linear structures on `X.left.Modules` are in use: `Scheme.Modules.linearOverBase X.hom`
(Stacks) and `AlgebraicGeometry.modulesLinear ℂ X` (the local instance of most of the project).
They are **equal** (`KernelsPicZero.linearOverBase_eq_modulesLinear`). The general statements
on scalars (`smul_eq_comp_globalSmulCenter`, `pullback_map_smul`,
`pullback_fibreSection_map_smul`) are stated with `linearOverBase`. The statements on the
Lazarsfeld–Mukai pencil are given twice: with `modulesLinear` (the form in which the project's
lemmas apply, hypothesis block of `Spectral/PencilChart.lean`), and, suffix `_linearOverBase`,
with every `ℂ`-scalar taken for `linearOverBase X.hom`; the second is the first rewritten along
that equality. The `ℂ[T]`-linear structure on `(fam X).Modules` is always
`Scheme.Modules.linearOverBase (famA X)`.

## Proved here

* (C1) `smul_eq_comp_globalSmulCenter`: for `f : P → Spec A`, the scalar `a ∈ A` of
  `linearOverBase f` acts on `u : M → N` as `u` followed by multiplication by the function
  `f^♯ a` (`Stacks.RegularSequence.globalSmulCenter`); `baseScalars_apply` identifies the
  function. On `fam X`: `X_smul` (`T • u = u ≫ (coordT X ·)`), `C_smul` (constants act through
  the structure map `fam X → 𝔸¹ → Spec ℂ`), from `smul_comp_specMap`.
* (C2) `pullback_map_smul`: for a commutative square `g ≫ f = f' ≫ Spec χ`,
  `g^*(a • u) = χ(a) • g^* u`. `pullback_fibreSection_map_smul`:
  `s_l^*(a • u) = a(l) • s_l^* u` for `a ∈ ℂ[T]`; `pullback_fibreSection_map_sub_smul`:
  `s_l^*((T - l) • u) = 0`.
* (C3) `smul_ne_id_of_not_isZero`, `smul_ne_id_lmE`: `(T - l) • Y ≠ 𝟙 F` for every endomorphism
  `Y` of `F = ker Ψ`, as soon as `K_l ≠ 0`; for the Lazarsfeld–Mukai pencil when `h⁰(A) ≠ 0`
  (`K_l` has rank `h⁰(A)`).
* (C4) `isPullback_fibre`: the square of `fibreSection X l`, `X.hom`, `famA X` and
  `Spec (evalRingHom l)` is cartesian (it is `PencilFamily.isPullback_fibreSection`:
  `aff1Pt l` is by definition `Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom l))`).
  `isProper_famA`, `flat_famA`: `famA X` is proper, resp. flat, when `X.hom` is (instances of
  Mathlib found by `inferInstance`).
* (C5) `finrank_end_eq_of_iso` (`dim End` is invariant under isomorphism, in a `ℂ`-linear
  category), `finrank_end_fibre`, `finrank_end_fibre_lmE`:
  `dim End(s_l^* F) = dim End(K_l)`.
* (C6) `infinite_finrank_end_kernel_eq_two`: for the Lazarsfeld–Mukai bundle of a base-point-free
  pencil of degree `n` with `h⁰ = 2` on a smooth curve of genus `n + 1`, the canonical sequence
  `0 → 𝒪_X^m → E → Q → 0` and `φ ∉ ℂ q`: **the `l ∈ ℂ` with `dim End(K_l) = 2` are infinitely
  many**. `infinite_finrank_end_kernel_eq_two_and`: for the same `l`, `K_l` has an idempotent
  other than `0` and `𝟙`. Pointwise: `finrank_end_kernel_of_inZ` (if `P_x → K_l` is nonzero
  and `2 φ_L(x) ≠ 0`, then `K_l ≅ P_x ⊕ P_x⁻¹`, `dim End(K_l) = 2`).
  Tools: `finrank_end_invertible` (`dim End(P) = 1` for `P` invertible on the abelian
  variety), `finrank_end_biprod`, `exists_idempotent_biprod`,
  `finite_two_nsmul_phi_eq_zero` (the points `x` with `2 φ_L(x) = 0` are finitely many when
  `K(L)` is finite: they are torsion of order dividing `2 |K(L)|`, Stacks 03RP).

The proof of (C6). The classes `φ_L(x) ≠ 0` with `Hom(P_x, E) ≠ 0` are infinitely many
(`DualCurveInfinite.globalDualCurveInfinite`), so the `l` carrying such a class are infinitely
many (`PencilIncidenceFibres.infinite_snd_image_inZ`). The `x` with `2 φ_L(x) = 0` are finitely
many, and each `x` with `φ_L(x) ≠ 0` occurs for finitely many `l`
(`finite_inZ_line`); so infinitely many `l` carry an `x` with `2 φ_L(x) ≠ 0`. For those,
`K_l ≅ P_x ⊕ P_x⁻¹` (`KernelsSymmetry.exists_section_of_pencil`) with `[P_x] ≠ [P_x⁻¹]`, so
`Hom(P_x, P_x⁻¹) = 0 = Hom(P_x⁻¹, P_x)` (`KernelsPicZero.hom_eq_zero_of_cls_ne`) and
`End(K_l) = End(P_x) × End(P_x⁻¹) = ℂ²`.

## Differences from the plan

* (C1) is stated with the function `f^♯ a` written as
  `f.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)`; `linearOverBase` uses
  `Stacks.LocalCohomology.baseScalars A f a` (with `appLE ⊤ ⊤`), equal by `baseScalars_apply`.
* (C3) needs `h⁰(A) ≠ 0` (hypothesis `h0pos`), not `h⁰(A) = 2`.
* (C6) has the hypotheses of `Spectral/NoSections.lean` beyond the block of
  `Spectral/PencilChart.lean`: `q` is the quotient of a short exact sequence
  `0 → 𝒪_X^m → E → Q → 0` (`j`, `w`, `hS`), `deg D = n` (`hdeg`) and `C` is a smooth curve of
  genus `n + 1` (`hg`); they are what `DualCurveInfinite.globalDualCurveInfinite` and
  `PencilIncidenceFibres.exists_inZ_iff` ask. `q ≠ 0` is not used there. The infinitude of the
  dual curve is **not** a hypothesis: it is the theorem `globalDualCurveInfinite`.

## Not proved here

* Nothing on the fibres over `l` with `dim End(K_l) ≠ 2`, nor that they are finitely many.
* Nothing on the fibre at `l = ∞` (the chart `pencilFamilyInfty`).
* No statement on the `ℂ[T]`-module `End(F)` itself (finiteness, rank, base change
  `End(F) ⊗ ℂ[T]/(T - l) → End(K_l)`): only the restriction map on morphisms
  (`pullback_fibreSection_map_smul`) and the dimension of its target.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri.Spectral.PencilEndFibre

open PencilFamily Stacks.RegularSequence

/-! ### Scalars of a scheme over `Spec A` -/

section Scalars

variable {A : Type} [CommRing A] {P : Scheme.{0}} (f : P ⟶ Spec (.of A))

/-- The structure map `A → Γ(P, 𝒪_P)` of `Scheme.Modules.linearOverBase f`
(`Stacks.LocalCohomology.baseScalars`, written with `appLE ⊤ ⊤`) is `f^♯` after `Γ(Spec A) = A`. -/
theorem baseScalars_apply (a : A) :
    Stacks.LocalCohomology.baseScalars A f a =
      f.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a) :=
  congrArg (fun k : Γ(Spec (.of A), ⊤) ⟶ Γ(P, ⊤) => k.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))
    (Scheme.Hom.appLE_eq_app f (U := ⊤))

/-- **(C1) Scalars are multiplication by functions.** For `f : P → Spec A` and the `A`-linear
structure `Scheme.Modules.linearOverBase f`, `a • u` is `u` followed by multiplication by the
global function `f^♯ a`. -/
theorem smul_eq_comp_globalSmulCenter (a : A) {M N : P.Modules} (u : M ⟶ N) :
    letI := Scheme.Modules.linearOverBase f
    a • u =
      u ≫ (globalSmulCenter P (f.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))).app N := by
  let := Scheme.Modules.linearOverBase f
  rw [← baseScalars_apply]
  exact (show a • u = (globalSmulCenter P (Stacks.LocalCohomology.baseScalars A f a)).app M ≫ u
    from rfl).trans ((globalSmulCenter P _).naturality u).symm

end Scalars

section Pull

variable {A A' : Type} [CommRing A] [CommRing A'] {P P' : Scheme.{0}}
  (f : P ⟶ Spec (.of A)) (f' : P' ⟶ Spec (.of A')) (g : P' ⟶ P) (χ : A →+* A')

/-- For a commutative square `g ≫ f = f' ≫ Spec χ`, `g^♯ (f^♯ a) = f'^♯ (χ a)`. -/
theorem appTop_baseScalars (w : g ≫ f = f' ≫ Spec.map (CommRingCat.ofHom χ)) (a : A) :
    g.appTop.hom (f.appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a)) =
      f'.appTop.hom ((Scheme.ΓSpecIso (.of A')).inv.hom (χ a)) := by
  have h1 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom χ)
  have h2 := congrArg (fun k => k.hom a) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h2
  have h3 : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)),
      (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := by
    intro A B C f g x
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [← h3, w, h3, ← h2]

/-- **(C2), general form.** For a commutative square `g ≫ f = f' ≫ Spec χ` (`f : P → Spec A`,
`f' : P' → Spec A'`, `χ : A → A'`), pulling back along `g` turns the scalar `a` into `χ a`. -/
theorem pullback_map_smul (w : g ≫ f = f' ≫ Spec.map (CommRingCat.ofHom χ)) (a : A)
    {M N : P.Modules} (u : M ⟶ N) :
    letI := Scheme.Modules.linearOverBase f
    letI := Scheme.Modules.linearOverBase f'
    (Scheme.Modules.pullback g).map (a • u) = χ a • (Scheme.Modules.pullback g).map u := by
  let := Scheme.Modules.linearOverBase f
  let := Scheme.Modules.linearOverBase f'
  rw [smul_eq_comp_globalSmulCenter f, smul_eq_comp_globalSmulCenter f', Functor.map_comp,
    pullback_map_globalSmulCenter]
  congr 2
  exact congrArg _ (appTop_baseScalars f f' g χ w a)

/-- Restriction of scalars: for `f' : P' → Spec A'` and `χ : A → A'`, the scalar `a ∈ A` of the
structure over `Spec A` (through `Spec χ`) is the scalar `χ a` of the structure over `Spec A'`. -/
theorem smul_comp_specMap (a : A) {M N : P'.Modules} (u : M ⟶ N) :
    letI := Scheme.Modules.linearOverBase (f' ≫ Spec.map (CommRingCat.ofHom χ))
    a • u = (letI := Scheme.Modules.linearOverBase f'; χ a • u) := by
  let := Scheme.Modules.linearOverBase (f' ≫ Spec.map (CommRingCat.ofHom χ))
  rw [smul_eq_comp_globalSmulCenter (f' ≫ Spec.map (CommRingCat.ofHom χ)),
    smul_eq_comp_globalSmulCenter f']
  have h := appTop_baseScalars (f' ≫ Spec.map (CommRingCat.ofHom χ)) f' (𝟙 P') χ
    (Category.id_comp _) a
  rw [← h]
  simp

end Pull

/-! ### The family `X × 𝔸¹` -/

section Fam

variable {X : Over (Spec (.of ℂ))}

/-- **(C1) on `X × 𝔸¹`**: `T • u` is `u` followed by multiplication by the coordinate `coordT X`. -/
theorem X_smul {M N : (fam X).Modules} (u : M ⟶ N) :
    letI := Scheme.Modules.linearOverBase (famA X)
    (Polynomial.X : Polynomial ℂ) • u = u ≫ (globalSmulCenter (fam X) (coordT X)).app N :=
  smul_eq_comp_globalSmulCenter (famA X) Polynomial.X u

/-- **(C1) on `X × 𝔸¹`, constants**: `Polynomial.C c` acts as `c` for the `ℂ`-linear structure of
`fam X → 𝔸¹ → Spec ℂ`. -/
theorem C_smul (c : ℂ) {M N : (fam X).Modules} (u : M ⟶ N) :
    letI := Scheme.Modules.linearOverBase (famA X)
    (Polynomial.C c : Polynomial ℂ) • u =
      (letI := Scheme.Modules.linearOverBase (famA X ≫ aff1Str); c • u) := by
  let := Scheme.Modules.linearOverBase (famA X)
  exact (smul_comp_specMap (famA X) (algebraMap ℂ (Polynomial ℂ)) c u).symm

/-- **(C2) Restriction to the fibre is evaluation**: `s_l^*(a • u) = a(l) • s_l^* u` for
`a ∈ ℂ[T]`, with the `ℂ[T]`-structure of `famA X` on `fam X` and the `ℂ`-structure
`linearOverBase X.hom` on `X`. -/
theorem pullback_fibreSection_map_smul (l : ℂ) (a : Polynomial ℂ) {M N : (fam X).Modules}
    (u : M ⟶ N) :
    letI := Scheme.Modules.linearOverBase (famA X)
    letI := Scheme.Modules.linearOverBase X.hom
    (Scheme.Modules.pullback (fibreSection X l)).map (a • u) =
      a.eval l • (Scheme.Modules.pullback (fibreSection X l)).map u :=
  pullback_map_smul (famA X) X.hom (fibreSection X l) (Polynomial.evalRingHom l)
    (fibreSection_famA l) a u

/-- **(C2) Pullback kills `T - l` on the fibre over `l`.** -/
theorem pullback_fibreSection_map_sub_smul (l : ℂ) {M N : (fam X).Modules} (u : M ⟶ N) :
    letI := Scheme.Modules.linearOverBase (famA X)
    (Scheme.Modules.pullback (fibreSection X l)).map
      ((Polynomial.X - Polynomial.C l : Polynomial ℂ) • u) = 0 := by
  let := Scheme.Modules.linearOverBase (famA X)
  let := Scheme.Modules.linearOverBase X.hom
  rw [pullback_fibreSection_map_smul]
  simp

/-- **(C4) The cartesian square of the fibre over `l`**, with bottom map `Spec` of
`Polynomial.evalRingHom l` (this is `PencilFamily.isPullback_fibreSection`). -/
theorem isPullback_fibre (l : ℂ) :
    IsPullback (fibreSection X l) X.hom (famA X)
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom l))) :=
  isPullback_fibreSection l

/-- **(C4)** `X × 𝔸¹ → 𝔸¹` is proper when `X` is. -/
theorem isProper_famA [IsProper X.hom] : IsProper (famA X) := inferInstance

/-- **(C4)** `X × 𝔸¹ → 𝔸¹` is flat when `X` is. -/
theorem flat_famA [Flat X.hom] : Flat (famA X) := inferInstance

end Fam

/-! ### Endomorphisms in a `ℂ`-linear category -/

section Linear

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]

/-- **(C5), general form**: `dim End` is invariant under isomorphism. -/
theorem finrank_end_eq_of_iso {A B : C} (e : A ≅ B) :
    Module.finrank ℂ (A ⟶ A) = Module.finrank ℂ (B ⟶ B) :=
  (Linear.homCongr ℂ e e).finrank_eq

/-- `dim End(A ⊕ B) = 2` when `Hom(A, B) = 0 = Hom(B, A)` and `dim End(A) = 1 = dim End(B)`:
`End(A ⊕ B) = End(A) × End(B)`. -/
theorem finrank_end_biprod {A B : C} [HasBinaryBiproduct A B] (hAB : ∀ f : A ⟶ B, f = 0)
    (hBA : ∀ f : B ⟶ A, f = 0) (hA : Module.finrank ℂ (A ⟶ A) = 1)
    (hB : Module.finrank ℂ (B ⟶ B) = 1) : Module.finrank ℂ (A ⊞ B ⟶ A ⊞ B) = 2 := by
  have : Module.Finite ℂ (A ⟶ A) := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℂ (B ⟶ B) := Module.finite_of_finrank_pos (by omega)
  let e : (A ⊞ B ⟶ A ⊞ B) ≃ₗ[ℂ] (A ⟶ A) × (B ⟶ B) :=
    { toFun := fun f => (biprod.inl ≫ f ≫ biprod.fst, biprod.inr ≫ f ≫ biprod.snd)
      map_add' := by intros; simp
      map_smul' := by intros; simp
      invFun := fun p => biprod.map p.1 p.2
      left_inv := fun f => by
        apply biprod.hom_ext <;> apply biprod.hom_ext'
        · simp
        · simpa using (hBA (biprod.inr ≫ f ≫ biprod.fst)).symm
        · simpa using (hAB (biprod.inl ≫ f ≫ biprod.snd)).symm
        · simp
      right_inv := fun p => by ext <;> simp }
  rw [e.finrank_eq, Module.finrank_prod, hA, hB]

omit [Linear ℂ C] in
/-- A direct sum of two nonzero objects has an idempotent other than `0` and `𝟙`. -/
theorem exists_idempotent_biprod {A B : C} [HasBinaryBiproduct A B] (hA : 𝟙 A ≠ 0)
    (hB : 𝟙 B ≠ 0) : ∃ e : A ⊞ B ⟶ A ⊞ B, e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 _ := by
  refine ⟨biprod.fst ≫ biprod.inl, by simp, fun h => hA ?_, fun h => hB ?_⟩
  · have := congrArg (fun f => biprod.inl ≫ f ≫ biprod.fst) h
    simpa using this
  · have := congrArg (fun f => biprod.inr ≫ f ≫ biprod.snd) h
    simpa using this.symm

/-- An object isomorphic to `A ⊕ B` with `dim End(A) = 1 = dim End(B)` has an idempotent other
than `0` and `𝟙`. -/
theorem exists_idempotent_of_iso_biprod {K A B : C} [HasBinaryBiproduct A B] (e : K ≅ A ⊞ B)
    (hA : Module.finrank ℂ (A ⟶ A) = 1) (hB : Module.finrank ℂ (B ⟶ B) = 1) :
    ∃ p : K ⟶ K, p ≫ p = p ∧ p ≠ 0 ∧ p ≠ 𝟙 _ := by
  have h1 : ∀ {Z : C}, Module.finrank ℂ (Z ⟶ Z) = 1 → 𝟙 Z ≠ 0 := fun {Z} hZ h => by
    have : Subsingleton (Z ⟶ Z) :=
      ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h, zero_comp, zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at hZ
    omega
  obtain ⟨p, hp, hp0, hp1⟩ := exists_idempotent_biprod (h1 hA) (h1 hB)
  refine ⟨e.hom ≫ p ≫ e.inv, ?_, fun h => hp0 ?_, fun h => hp1 ?_⟩
  · rw [Category.assoc, Category.assoc, e.inv_hom_id_assoc, reassoc_of% hp]
  · have := congrArg (fun f => e.inv ≫ f ≫ e.hom) h
    simpa using this
  · have := congrArg (fun f => e.inv ≫ f ≫ e.hom) h
    simpa using this

end Linear

/-! ### The family of kernels, with `AlgebraicGeometry.modulesLinear` -/

section Geometry

open MonoidalCategory Stacks.Zeta Stacks.AlgebraicGeometry.ReflexiveModules
open KLVanish DegDiv ExceptionalCurveContraction PencilIncidenceFibres
open DegreeGMinusOne (dualCurve)
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear

section Primitive

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}

/-- **(C3) `1` is not divisible by `T - l` in `End(ker Ψ)`**, when `ker(φ - l q) ≠ 0`: the
restriction to the fibre over `l` kills `(T - l) • Y` and sends `𝟙` to `𝟙`. -/
theorem smul_ne_id_of_not_isZero [E.IsQuasicoherent] [Q.IsQuasicoherent] (hQ : Q.IsFiniteType)
    (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) (l : ℂ) (hl : ¬ IsZero (kernel (φ - l • q)))
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) :
    letI := Scheme.Modules.linearOverBase (famA X)
    (Polynomial.X - Polynomial.C l : Polynomial ℂ) • Y ≠ 𝟙 _ := by
  let := Scheme.Modules.linearOverBase (famA X)
  intro hY
  have h0 := pullback_fibreSection_map_sub_smul l Y
  rw [hY, CategoryTheory.Functor.map_id] at h0
  exact hl (((IsZero.iff_id_eq_zero _).2 h0).of_iso (kerFibreIso hQ φ q h l).symm)

/-- **(C5)** `dim End(s_l^* ker Ψ) = dim End(ker(φ - l q))` (`PencilFamily.kerFibreIso`). -/
theorem finrank_end_fibre [E.IsQuasicoherent] [Q.IsQuasicoherent] (hQ : Q.IsFiniteType)
    (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) (l : ℂ) :
    Module.finrank ℂ ((Scheme.Modules.pullback (fibreSection X l)).obj
        (kernel (pencilFamily φ q)) ⟶
      (Scheme.Modules.pullback (fibreSection X l)).obj (kernel (pencilFamily φ q))) =
      Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) :=
  finrank_end_eq_of_iso (kerFibreIso hQ φ q h l)

end Primitive

section Invertible

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- **`dim End(P) = 1`** for `P` invertible on the abelian variety: `End(P) = H⁰(P ⊗ P^∨)`
(`EndCoh.h0TwistEquiv`), `P ⊗ P^∨ ≅ 𝒪_X` and `h⁰(𝒪_X) = 1`. -/
theorem finrank_end_invertible (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] :
    Module.finrank ℂ (P ⟶ P) = 1 := by
  let P' := (Scheme.Modules.pullback (𝟙 X.left)).obj P
  have e : P' ≅ P := (Scheme.Modules.pullbackId X.left).app P
  have hP' : Stacks.Ample.IsInvertibleModule X.left P' := isInvertible_pullbackObj _ P
  have hd := DualCurveInfinite.isInvertibleModule_dual_pullback (𝟙 X.left) P
  have hc : cls (tens X.left P' (dualSheaf P')) = cls (structureModule X.left) := by
    rw [KernelsDet.cls_tens, DualCurveInfinite.cls_dual_pullback, ← schemePullbackClass_cls,
      KernelsDet.cls_unit]
    exact add_neg_cancel _
  obtain ⟨i⟩ := KernelsDet.nonempty_iso_of_cls_eq hc
  have hF := DualCurveInfinite.isFiniteLocallyFree_of_invertible P'
  have h1 : @Module.finrank ℂ (P' ⟶ P') _ _
      (@Linear.homModule ℂ _ _ _ _ (Scheme.Modules.linearOverBase X.hom) P' P') =
      Module.finrank ℂ (cohomologyOverField ℂ X.hom (tens X.left P' (dualSheaf P')) 0) := by
    let := Scheme.Modules.linearOverBase X.hom
    exact (EndCoh.h0TwistEquiv X.hom P' hF P').finrank_eq.symm
  rw [← finrank_end_eq_of_iso e, ← KernelsPicZero.finrank_hom_linearOverBase, h1,
    finrank_cohomologyOverField_eq_of_iso ℂ X.hom i 0]
  exact hi_unit_zero X

end Invertible

/-! ### The Lazarsfeld–Mukai pencil -/

section LM

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- The hypotheses of the general statements, for the Lazarsfeld–Mukai pencil: `E`, `Q`
quasi-coherent, `Q` of finite type, every `φ - l q` onto with kernel of rank `h⁰(A)`
(`KernelsChiZero.pencil_kernel`). -/
theorem hypotheses_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    (lmE _ s).IsQuasicoherent ∧ (pushedLineBundle L t (K - D)).IsQuasicoherent ∧
      (pushedLineBundle L t (K - D)).IsFiniteType ∧ (∀ l : ℂ, Epi (φ - l • q)) ∧
      ∀ l : ℂ, rk X (kernel (φ - l • q)) = h0 (curveOf X L t) D := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hE : (lmE _ s).IsCoherent :=
    KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hQ : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have hEq := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (lmE _ s)).1
  have hQq := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (pushedLineBundle L t (K - D))
  have hk : ∀ l : ℂ, Epi (φ - l • q) ∧ rk X (kernel (φ - l • q)) = h0 (curveOf X L t) D :=
    fun l => by
      have h := KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ 1
        (-l) (Or.inl one_ne_zero)
      rw [one_smul, neg_smul, ← sub_eq_add_neg] at h
      exact ⟨h.1, h.2.2.1⟩
  exact ⟨hEq, hQq.1, hQq.2, fun l => (hk l).1, fun l => (hk l).2⟩

/-- **(C3) for the Lazarsfeld–Mukai pencil**: `(T - l) • Y ≠ 𝟙` for every `l ∈ ℂ` and every
endomorphism `Y` of `ker Ψ`, when `h⁰(A) ≠ 0`. -/
theorem smul_ne_id_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (h0pos : h0 (curveOf X L t) D ≠ 0) (l : ℂ)
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) :
    letI := Scheme.Modules.linearOverBase (famA X)
    (Polynomial.X - Polynomial.C l : Polynomial ℂ) • Y ≠ 𝟙 _ := by
  have : IsIntegral X.left := inferInstance
  obtain ⟨hEq, hQq, hQt, h, hrk⟩ :=
    hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  exact smul_ne_id_of_not_isZero hQt φ q h l
    (fun hz => h0pos ((hrk l).symm.trans (rk_eq_zero_of_isZero hz))) Y

/-- **(C5) for the Lazarsfeld–Mukai pencil.** -/
theorem finrank_end_fibre_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ) :
    Module.finrank ℂ ((Scheme.Modules.pullback (fibreSection X l)).obj
        (kernel (pencilFamily φ q)) ⟶
      (Scheme.Modules.pullback (fibreSection X l)).obj (kernel (pencilFamily φ q))) =
      Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) := by
  obtain ⟨hEq, hQq, hQt, h, -⟩ :=
    hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  exact finrank_end_fibre hQt φ q h l

/-- **The points with `2 φ_L(x) = 0` are finitely many** when `K(L)` is finite: `x²` lies in
`K(L)`, so `x` is torsion of order dividing `2 |K(L)|`, and the torsion points of given order of
an abelian variety over `ℂ` are finitely many (Stacks 03RP). -/
theorem finite_two_nsmul_phi_eq_zero (hfin : (KL.kernelSet X L).Finite) :
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X | 2 • KL.phi X L x = 0}.Finite := by
  let H := IncidenceAction.klSubgroup X L
  have : Finite H := hfin.to_subtype
  set N := Nat.card H
  have hN : 0 < N := Nat.card_pos
  have hT := Stacks.Groupoids.finite_torsionBy_of_isUnit X (2 * N) (by
    rw [isUnit_iff_ne_zero]
    exact_mod_cast (by omega : 2 * N ≠ 0))
  have hpow : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, 2 • KL.phi X L x = 0 → x ^ (2 * N) = 1 := by
    intro x hx
    have hm : x ^ 2 ∈ H := by
      rw [IncidenceAction.mem_klSubgroup, pow_two, KL.phi_mul, ← two_nsmul]
      exact hx
    have h1 := pow_card_eq_one' (G := H) (x := ⟨x ^ 2, hm⟩)
    have h2 := congrArg Subtype.val h1
    rw [pow_mul]
    exact (SubmonoidClass.coe_pow (⟨x ^ 2, hm⟩ : H) N).symm.trans h2
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (β := Submodule.torsionBy ℤ (Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) ((2 * N : ℕ) : ℤ))
    (fun x => ⟨Additive.ofMul x.1, by
      rw [Submodule.mem_torsionBy_iff, ← ofMul_zpow, zpow_natCast, hpow x.1 x.2, ofMul_one]⟩)
    fun a b h => Subtype.ext ?_)
  simpa using congrArg Subtype.val h

/-- **A kernel containing a class that is not of order `≤ 2` splits, and `dim End = 2`.** If
`P_x → ker(φ - l q)` is nonzero and `2 φ_L(x) ≠ 0`, then `ker(φ - l q) ≅ P_x ⊕ P_x⁻¹`
(`KernelsSymmetry.exists_section_of_pencil`) with `Hom(P_x, P_x⁻¹) = 0 = Hom(P_x⁻¹, P_x)`: its
endomorphisms have dimension `2`, and it has an idempotent other than `0` and `𝟙`. -/
theorem finrank_end_kernel_of_inZ (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (h2x : 2 • KL.phi X L x ≠ 0) {l : ℂ}
    (hz : InZ L φ q x l) :
    Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2 ∧
      ∃ e : kernel (φ - l • q) ⟶ kernel (φ - l • q), e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 _ := by
  have := isInvertibleModule_fibreBundle L x
  have := isInvertibleModule_invL (fibreBundle L x)
  have hp : cls (fibreBundle L x) ∈ Faltings.picZero ℂ X := by
    rw [cls_fibreBundle]; exact phi_mem_picZero L x
  have hp' : cls (invL X (fibreBundle L x)) ∈ Faltings.picZero ℂ X := by
    rw [cls_invL]; exact neg_mem hp
  have hne : cls (fibreBundle L x) ≠ cls (invL X (fibreBundle L x)) := by
    rw [cls_invL, cls_fibreBundle]
    intro h
    exact h2x ((two_nsmul _).trans (eq_neg_iff_add_eq_zero.1 h))
  obtain ⟨u, hu⟩ := hz
  obtain ⟨π, w', σ, -, -, ⟨e⟩⟩ := KernelsSymmetry.exists_section_of_pencil hdim hamp n hn hh0
    hNS t D K hKc s hD hs h2 q φ hφ l (fibreBundle L x) hp
    (by rw [cls_fibreBundle]; exact h2x) u hu
  have hA := finrank_end_invertible (fibreBundle L x)
  have hB := finrank_end_invertible (invL X (fibreBundle L x))
  refine ⟨?_, ?_⟩
  · rw [finrank_end_eq_of_iso e]
    exact finrank_end_biprod
      (fun f => KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS _ _ hp hp' hne f)
      (fun f => KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS _ _ hp' hp hne.symm f) hA hB
  · exact exists_idempotent_of_iso_biprod e hA hB

/-- **(C6), with the idempotents.** Infinitely many `l ∈ ℂ` have `dim End(ker(φ - l q)) = 2` and
an idempotent of `ker(φ - l q)` other than `0` and `𝟙`. -/
theorem infinite_finrank_end_kernel_eq_two_and (hdim : topologicalKrullDim X.left = 2)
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
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    {l : ℂ | Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2 ∧
      ∃ e : kernel (φ - l • q) ⟶ kernel (φ - l • q), e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 _}.Infinite := by
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hinf : (KL.phi X L '' dualCurve X L t D K).Infinite :=
    DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS t hg D K hKc hD h2 hdeg
  have hset : dualCurve X L t D K =
      {x | KL.phi X L x ≠ 0 ∧ ∃ u : fibreBundle L x ⟶ lmE _ s, u ≠ 0} :=
    (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ).symm.trans
      (fst_image_inZ_eq hdim hamp n hn hh0 hNS t D K s hD hs j q w hS φ)
  rw [hset] at hinf
  have hsnd := infinite_snd_image_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ hφ hinf
  have hT := finite_two_nsmul_phi_eq_zero (L := L) (openKLFinite X hdim L hamp n hn hh0 hNS)
  have hbad : (⋃ x ∈ {x | 2 • KL.phi X L x = 0 ∧ KL.phi X L x ≠ 0},
      {l : ℂ | InZ L φ q x l}).Finite :=
    (hT.subset fun x hx => hx.1).biUnion fun x hx =>
      (finite_inZ_line hdim hamp hNS j q w hS hE φ hx.2).1
  refine (hsnd.sdiff hbad).mono ?_
  rintro l ⟨⟨⟨x, l'⟩, ⟨hx, hz⟩, rfl⟩, hnb⟩
  have h2x : 2 • KL.phi X L x ≠ 0 := fun h => hnb (Set.mem_biUnion (x := x) ⟨h, hx⟩ hz)
  exact finrank_end_kernel_of_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ h2x hz

/-- **(C6) Infinitely many kernels of the pencil have `dim End = 2`.** -/
theorem infinite_finrank_end_kernel_eq_two (hdim : topologicalKrullDim X.left = 2)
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
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    {l : ℂ | Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2}.Infinite :=
  (infinite_finrank_end_kernel_eq_two_and hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ
    hφ hdeg hg).mono fun _ h => h.1

end LM

end Geometry

/-! ### The same statements with `Scheme.Modules.linearOverBase X.hom` -/

section LinearOverBase

open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open scoped CategoryTheory.MonObj

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(C3)**, with the `ℂ`-scalars of `Scheme.Modules.linearOverBase X.hom`. -/
theorem smul_ne_id_lmE_linearOverBase (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) :
    letI := Scheme.Modules.linearOverBase X.hom
    ∀ (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)), q ≠ 0 → (∀ c : ℂ, φ ≠ c • q) →
      h0 (curveOf X L t) D ≠ 0 →
      ∀ (l : ℂ) (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)),
        (letI := Scheme.Modules.linearOverBase (famA X)
         (Polynomial.X - Polynomial.C l : Polynomial ℂ) • Y) ≠ 𝟙 _ := by
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear]
  exact fun q φ hq hφ h0pos l Y =>
    smul_ne_id_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ h0pos l Y

/-- **(C5)**, with the `ℂ`-linear structure `Scheme.Modules.linearOverBase X.hom`. -/
theorem finrank_end_fibre_lmE_linearOverBase (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) :
    letI := Scheme.Modules.linearOverBase X.hom
    ∀ (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)), q ≠ 0 → (∀ c : ℂ, φ ≠ c • q) → ∀ l : ℂ,
      Module.finrank ℂ ((Scheme.Modules.pullback (fibreSection X l)).obj
          (kernel (pencilFamily φ q)) ⟶
        (Scheme.Modules.pullback (fibreSection X l)).obj (kernel (pencilFamily φ q))) =
        Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) := by
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear]
  exact fun q φ hq hφ l =>
    finrank_end_fibre_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ l

/-- **(C6), with the idempotents**, for the `ℂ`-linear structure
`Scheme.Modules.linearOverBase X.hom`. -/
theorem infinite_finrank_end_kernel_eq_two_and_linearOverBase
    (hdim : topologicalKrullDim X.left = 2)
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
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    letI := Scheme.Modules.linearOverBase X.hom
    (∀ c : ℂ, φ ≠ c • q) →
      {l : ℂ | Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2 ∧
        ∃ e : kernel (φ - l • q) ⟶ kernel (φ - l • q),
          e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 _}.Infinite := by
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear]
  exact fun hφ => infinite_finrank_end_kernel_eq_two_and hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 j q w hS φ hφ hdeg hg

/-- **(C6)**, for the `ℂ`-linear structure `Scheme.Modules.linearOverBase X.hom`. -/
theorem infinite_finrank_end_kernel_eq_two_linearOverBase (hdim : topologicalKrullDim X.left = 2)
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
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1)) :
    letI := Scheme.Modules.linearOverBase X.hom
    (∀ c : ℂ, φ ≠ c • q) →
      {l : ℂ | Module.finrank ℂ (kernel (φ - l • q) ⟶ kernel (φ - l • q)) = 2}.Infinite := by
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear]
  exact fun hφ => infinite_finrank_end_kernel_eq_two hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 j q w hS φ hφ hdeg hg

end LinearOverBase

end AbelianPetri.Spectral.PencilEndFibre
