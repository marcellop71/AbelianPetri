/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.SpectralLineBasic
import AbelianPetri.Spectral.CyclicVector
import AbelianPetri.Spectral.DoubleCover
import AbelianPetri.Spectral.PencilPointwise
import StacksFrontier.AlgebraicGeometry.FreeStalkBasis.LocalRank
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-!
# A square root of `f(T)` that is nowhere a scalar is cyclic at every point

Plan J v2, lemma C5 (c), and the passage "fibre → stalk". Definitions `VanishesAt`,
`IsCyclicAt` of `Spectral/SpectralLineBasic.lean`.

## What is proved

**Local algebra** (no hypothesis on the trace or on `2`; `Spectral/CyclicVector.lean` is the
traceless case).

* `exists_cyclic_equiv_of_nonscalar`: `R` local, `N` free of rank two, `Y² = a`, and for every
  `c : R` some `Y n - c n ∉ 𝔪 N`. Then there are `v` and `Φ : R × R ≃ N`,
  `Φ (r, s) = r v + s Y v`, `Y (Φ (r, s)) = Φ (a s, r)`. (In a basis, with matrix `M`:
  `det (v, M v) = M₁₀ v₀² + (M₁₁ - M₀₀) v₀ v₁ - M₀₁ v₁²`; one of `(0, 1)`, `(1, 0)`, `(1, 1)`
  works, `exists_isUnit_det_mulVec_of_nonscalar`.)
* `nonscalar_of_cyclic_equiv`: the converse.
* `exists_cyclic_equiv_of_span`: over any commutative ring, if `(w, Y w)` spans a free module
  of rank two then it is a basis of the companion form.

**Sheaf form**, `W` a scheme, `Y : F ⟶ F`, `Y ≫ Y = (globalSmulCenter W a).app F`.

* `isCyclicAt_of_nonscalar` (`F` finite locally free of rank two; `isCyclicAt_of_nonscalar'`
  with the stalk free of rank two): not a scalar modulo `𝔪_z` implies `IsCyclicAt Y a z`;
  `nonscalar_of_isCyclicAt` is the converse.
* `nonempty_linearEquiv_quadraticAlgebra`: `IsCyclicAt Y a z` makes the stalk `F_z` free of
  rank one over `QuadraticAlgebra 𝒪_z a_z 0` (module structure `DoubleCover.moduleOfEnd`).
* `stalk_free_finrank`: the stalks of a finite locally free module of rank `n` are free of
  rank `n`, in the `modStalk` spelling.

**From the fibre to the stalk.**

* `vanishesAt_pullback_map`: for any `j : P ⟶ W` and `u : F ⟶ G`, `VanishesAt u (j x)` implies
  `VanishesAt (j^* u) x` (no hypothesis on `F`, `G`).
* `IsRationalPt x`: every germ at `x` is a constant modulo `𝔪_x` (the conclusion of
  `Spectral.exists_sub_constGerm_mem`); closed points of `X` locally of finite type over `ℂ`
  are rational (`isRationalPt_of_isClosed`).
* `isCyclicAt_fibreSection`: `F` finite locally free of rank two on `X × 𝔸¹`, `Y ≫ Y = f • 𝟙`
  (`ℂ[T]`-structure `PencilEnd.famLinear X`), `x` rational. If no `s_l^* Y - c • 𝟙`, `c : ℂ`
  (`ℂ`-structure `AlgebraicGeometry.modulesLinear`), vanishes at `x`, then
  `IsCyclicAt Y (polyFn X f) (fibreSection X l x)`.

**All points.**

* `isCyclicAt_of_specializes` (α): for `F` finite locally free of rank two on a scheme
  (`isCyclicAt_of_specializes'`: quasi-coherent with `F_z` free of rank two), `IsCyclicAt` at
  `z₀` passes to every `z ⤳ z₀`. Proof on an affine open around `z₀`: the cyclic vector and
  the expression of any section in it spread to a neighbourhood
  (`Stacks.ModuleStalkSpecialization`), which contains `z`.
* `exists_specializes_fibreSection` (β): for `X` locally of finite type over `ℂ`, every point
  of `X × 𝔸¹` specializes to some `s_l(x)`, `x` closed in `X` (`exists_fibreSection_eq`: a
  closed point of `X × 𝔸¹` is `s_l` of its image).
* `isCyclicAt_of_forall_closed`: so, if for every `l` and every closed `x` no `s_l^* Y - c`
  vanishes at `x`, then `IsCyclicAt Y (polyFn X f) z` for **every** `z : fam X`;
  `isCyclicAt_of_forall_rational` has the hypothesis at every rational point;
  `nonempty_linearEquiv_quadraticAlgebra_of_forall_closed` is the rank one statement.

## What is NOT proved

* The hypothesis itself for the Lazarsfeld–Mukai kernel family (that `s_l^* Y₀` is nowhere a
  scalar on `ker (φ - l q)`): nothing here is about the pencil.
* Nothing at the fibre at infinity (second chart), and no global statement: the isomorphisms
  `Φ` are stalkwise and are not glued to a module over a sheaf of algebras on `X × 𝔸¹`.
* The converse of `vanishesAt_pullback_map` and of `isCyclicAt_fibreSection`.
* `IsRationalPt` is only shown at closed points; that a rational point is closed is not shown.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open Stacks.RegularSequence
open AbelianPetri.PencilFamily

namespace AbelianPetri.Spectral.SpectralLine

/-! ### Local algebra -/

section Algebra

open Module

/-- A linear map carries `I • ⊤` into `I • ⊤`. -/
theorem map_mem_smul_top_of_mem {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (I : Ideal R) (f : M →ₗ[R] M') {m : M}
    (h : m ∈ I • (⊤ : Submodule R M)) : f m ∈ I • (⊤ : Submodule R M') := by
  refine Submodule.smul_induction_on h (fun r hr n _ => ?_) fun x y hx hy => ?_
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- **From a spanning pair to the companion form.** If `N` is free of rank two, `Y² = a` and
`(w, Y w)` spans `N`, then `(r, s) ↦ r • w + s • Y w` is an isomorphism `R × R ≃ N` in which
`Y` is the companion matrix of `y² - a`. No hypothesis on `R`. -/
theorem exists_cyclic_equiv_of_span {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N]
    [Module R N] [Module.Free R N] [Module.Finite R N] (hN : finrank R N = 2) (Y : N →ₗ[R] N)
    (a : R) (hY : Y ∘ₗ Y = a • LinearMap.id) (w : N)
    (hw : ∀ n : N, ∃ r s : R, n = r • w + s • Y w) :
    ∃ Φ : (R × R) ≃ₗ[R] N, (∀ r s, Φ (r, s) = r • w + s • Y w) ∧
      ∀ x : R × R, Y (Φ x) = Φ (a * x.2, x.1) := by
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : finrank R N = 1 := by
      rw [finrank, rank_subsingleton (R := R) (M := N)]
      simp
    omega
  let Ψ : (R × R) →ₗ[R] N :=
    (LinearMap.fst R R R).smulRight w + (LinearMap.snd R R R).smulRight (Y w)
  have hΨ : ∀ r s, Ψ (r, s) = r • w + s • Y w := fun r s => rfl
  have hsurj : Function.Surjective Ψ := fun n => by
    obtain ⟨r, s, h⟩ := hw n
    exact ⟨(r, s), h.symm⟩
  let e : N ≃ₗ[R] (R × R) :=
    (Module.finBasisOfFinrankEq R N hN).equivFun.trans (LinearEquiv.finTwoArrow R R)
  have hinj : Function.Injective Ψ := by
    have h1 : Function.Surjective (e.toLinearMap ∘ₗ Ψ) := e.surjective.comp hsurj
    have h2 := OrzechProperty.injective_of_surjective_endomorphism _ h1
    exact fun x y hxy => h2 (congrArg e hxy)
  refine ⟨LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩, hΨ, fun x => ?_⟩
  obtain ⟨r, s⟩ := x
  have hYY : Y (Y w) = a • w := LinearMap.congr_fun hY w
  change Y (Ψ (r, s)) = Ψ (a * s, r)
  rw [hΨ, hΨ, map_add, map_smul, map_smul, hYY, smul_smul, mul_comm s a]
  abel

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Matrix form: a `2 × 2` matrix over a local ring no translate `M - c` of which has all its
entries in the maximal ideal has a cyclic vector. -/
theorem exists_isUnit_det_mulVec_of_nonscalar (M : Matrix (Fin 2) (Fin 2) R)
    (hM : ∀ c : R, ∃ i j, IsUnit ((M - c • (1 : Matrix (Fin 2) (Fin 2) R)) i j)) :
    ∃ v : Fin 2 → R, IsUnit (Matrix.det (Matrix.of ![v, M.mulVec v])) := by
  have key : ∀ v : Fin 2 → R, Matrix.det (Matrix.of ![v, M.mulVec v]) =
      M 1 0 * v 0 ^ 2 + (M 1 1 - M 0 0) * v 0 * v 1 - M 0 1 * v 1 ^ 2 := by
    intro v
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    ring
  by_cases hb : IsUnit (M 0 1)
  · refine ⟨![0, 1], ?_⟩
    rw [key]
    simpa using hb.neg
  by_cases hc : IsUnit (M 1 0)
  · refine ⟨![1, 0], ?_⟩
    rw [key]
    simpa using hc
  have hd : IsUnit (M 1 1 - M 0 0) := by
    obtain ⟨i, j, hij⟩ := hM (M 0 0)
    fin_cases i <;> fin_cases j
    · simp at hij
    · exact absurd (by simpa using hij) hb
    · exact absurd (by simpa using hij) hc
    · simpa using hij
  refine ⟨![1, 1], ?_⟩
  rw [key]
  by_contra hu
  refine (IsLocalRing.mem_maximalIdeal _).1 ?_ hd
  have e : M 1 1 - M 0 0 = (M 1 0 * ![1, 1] 0 ^ 2 + (M 1 1 - M 0 0) * ![1, 1] 0 * ![1, 1] 1 -
      M 0 1 * ![(1 : R), 1] 1 ^ 2) - M 1 0 + M 0 1 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hu)
    ((IsLocalRing.mem_maximalIdeal _).2 hc)) ((IsLocalRing.mem_maximalIdeal _).2 hb)

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- **C5 (c), pure algebra.** `R` local, `N` free of rank two, `Y² = a`, and `Y` not a scalar
modulo the maximal ideal: then some `v` gives a basis `(v, Y v)`, in which `Y` is the companion
matrix of `y² - a`. No hypothesis on the trace or on `2`. -/
theorem exists_cyclic_equiv_of_nonscalar [Module.Free R N] [Module.Finite R N]
    (hN : finrank R N = 2) (Y : N →ₗ[R] N) (a : R) (hY : Y ∘ₗ Y = a • LinearMap.id)
    (hns : ∀ c : R, ∃ n : N,
      Y n - c • n ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N)) :
    ∃ (v : N) (Φ : (R × R) ≃ₗ[R] N), (∀ r s, Φ (r, s) = r • v + s • Y v) ∧
      ∀ x : R × R, Y (Φ x) = Φ (a * x.2, x.1) := by
  let b := Module.finBasisOfFinrankEq R N hN
  have hM : ∀ c : R, ∃ i j, IsUnit
      ((LinearMap.toMatrix b b Y - c • (1 : Matrix (Fin 2) (Fin 2) R)) i j) := by
    intro c
    have h := exists_isUnit_entry b (Y - c • LinearMap.id) (fun hall => by
      obtain ⟨n, hn⟩ := hns c
      exact hn (by simpa using hall n))
    simpa [map_sub, LinearMap.toMatrix_id] using h
  obtain ⟨vv, hvv⟩ := exists_isUnit_det_mulVec_of_nonscalar _ hM
  set v : N := b.equivFun.symm vv with hv
  have hrepr : ⇑(b.repr v) = vv := by
    change b.equivFun v = vv
    rw [hv]
    exact b.equivFun.apply_symm_apply vv
  have hYv : b.repr (Y v) = (LinearMap.toMatrix b b Y).mulVec vv := by
    rw [← LinearMap.toMatrix_mulVec_repr b b Y v, hrepr]
  have hdet : IsUnit (b.det ![v, Y v]) := by
    rw [Basis.det_apply]
    have : b.toMatrix ![v, Y v] =
        (Matrix.of ![vv, (LinearMap.toMatrix b b Y).mulVec vv]).transpose := by
      ext i j
      fin_cases j <;> simp [Basis.toMatrix_apply, hrepr, hYv]
    rw [this, Matrix.det_transpose]
    exact hvv
  have hb := (Basis.is_basis_iff_det b).mpr hdet
  let B : Basis (Fin 2) R N := Basis.mk hb.1 hb.2.ge
  have hB0 : B 0 = v := by simp [B]
  have hB1 : B 1 = Y v := by simp [B]
  obtain ⟨Φ, h1, h2⟩ := exists_cyclic_equiv_of_span hN Y a hY v (fun n =>
    ⟨B.repr n 0, B.repr n 1, by
      conv_lhs => rw [← B.sum_repr n]
      rw [Fin.sum_univ_two, hB0, hB1]⟩)
  exact ⟨v, Φ, h1, h2⟩

/-- The converse: in a companion basis, `Y` is not a scalar modulo the maximal ideal. -/
theorem nonscalar_of_cyclic_equiv (Y : N →ₗ[R] N) (a : R) (Φ : (R × R) ≃ₗ[R] N)
    (hΦ : ∀ x : R × R, Y (Φ x) = Φ (a * x.2, x.1)) (c : R) :
    ∃ n : N, Y n - c • n ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
  refine ⟨Φ (1, 0), fun h => ?_⟩
  have h1 := map_mem_smul_top_of_mem _ (LinearMap.snd R R R ∘ₗ Φ.symm.toLinearMap) h
  have h2 : (LinearMap.snd R R R ∘ₗ Φ.symm.toLinearMap) (Y (Φ (1, 0)) - c • Φ (1, 0)) = 1 := by
    rw [hΦ, ← map_smul, ← map_sub]
    simp
  rw [h2, smul_eq_mul, Ideal.mul_top] at h1
  exact (IsLocalRing.maximalIdeal R).ne_top_iff_one.1
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top h1

end Algebra

/-! ### Sheaf form -/

section Sheaf

variable {W : Scheme.{0}}

/-- The stalks of a finite locally free module of rank `n` are free of rank `n`. -/
theorem stalk_free_finrank (F : W.Modules) (n : ℕ)
    (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F n) (z : W) :
    Module.Free (ringStalk W.sheaf z) (modStalk F z) ∧
      Module.Finite (ringStalk W.sheaf z) (modStalk F z) ∧
      Module.finrank (ringStalk W.sheaf z) (modStalk F z) = n := by
  obtain ⟨b⟩ := AlgebraicGeometry.nonempty_stalkBasis_of_isFiniteLocallyFreeOfRank F n hF z
  let b' : Module.Basis (Fin n) (ringStalk W.sheaf z) (modStalk F z) := b
  exact ⟨Module.Free.of_basis b', Module.Finite.of_basis b',
    (Module.finrank_eq_card_basis b').trans (Fintype.card_fin n)⟩

/-- On stalks, `Y ≫ Y = a` reads `Y_z ∘ Y_z = a_z`. -/
theorem stalkHom_comp_self {F : W.Modules} (Y : F ⟶ F) (a : Γ(W, ⊤))
    (hY : Y ≫ Y = (globalSmulCenter W a).app F) (z : W) :
    stalkHom Y z ∘ₗ stalkHom Y z =
      (TopCat.Presheaf.germ W.sheaf.obj ⊤ z trivial).hom a • LinearMap.id := by
  rw [← stalkHom_comp, hY]
  exact LinearMap.ext fun m => PencilEndRestrict.stalkHom_globalSmulCenter a F z m

/-- **C5 (c), stalk form.** -/
theorem isCyclicAt_of_nonscalar' {F : W.Modules} (Y : F ⟶ F) (a : Γ(W, ⊤))
    (hY : Y ≫ Y = (globalSmulCenter W a).app F) (z : W)
    (hfree : Module.Free (ringStalk W.sheaf z) (modStalk F z))
    (hfin : Module.Finite (ringStalk W.sheaf z) (modStalk F z))
    (hrk : Module.finrank (ringStalk W.sheaf z) (modStalk F z) = 2)
    (hns : ∀ c : ringStalk W.sheaf z, ∃ m : modStalk F z, stalkHom Y z m - c • m ∉
      IsLocalRing.maximalIdeal (ringStalk W.sheaf z) •
        (⊤ : Submodule (ringStalk W.sheaf z) (modStalk F z))) :
    IsCyclicAt Y a z := by
  obtain ⟨v, Φ, -, hΦ⟩ := exists_cyclic_equiv_of_nonscalar hrk (stalkHom Y z) _
    (stalkHom_comp_self Y a hY z) hns
  exact ⟨Φ, hΦ⟩

/-- **C5 (c), sheaf form.** -/
theorem isCyclicAt_of_nonscalar {F : W.Modules}
    (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F 2) (Y : F ⟶ F) (a : Γ(W, ⊤))
    (hY : Y ≫ Y = (globalSmulCenter W a).app F) (z : W)
    (hns : ∀ c : ringStalk W.sheaf z, ∃ m : modStalk F z, stalkHom Y z m - c • m ∉
      IsLocalRing.maximalIdeal (ringStalk W.sheaf z) •
        (⊤ : Submodule (ringStalk W.sheaf z) (modStalk F z))) :
    IsCyclicAt Y a z :=
  isCyclicAt_of_nonscalar' Y a hY z (stalk_free_finrank F 2 hF z).1
    (stalk_free_finrank F 2 hF z).2.1 (stalk_free_finrank F 2 hF z).2.2 hns

/-- The converse: a cyclic `Y` is not a scalar modulo `𝔪_z`. -/
theorem nonscalar_of_isCyclicAt {F : W.Modules} (Y : F ⟶ F) (a : Γ(W, ⊤)) (z : W)
    (h : IsCyclicAt Y a z) (c : ringStalk W.sheaf z) :
    ∃ m : modStalk F z, stalkHom Y z m - c • m ∉
      IsLocalRing.maximalIdeal (ringStalk W.sheaf z) •
        (⊤ : Submodule (ringStalk W.sheaf z) (modStalk F z)) := by
  obtain ⟨Φ, hΦ⟩ := h
  exact nonscalar_of_cyclic_equiv (stalkHom Y z) _ Φ hΦ c

/-- **Rank one over the quadratic algebra.** If `Y` is cyclic at `z`, the stalk `F_z` is free of
rank one over `𝒪_z[y]/(y² - a)`, `y` acting as `Y`. -/
theorem nonempty_linearEquiv_quadraticAlgebra {F : W.Modules} (Y : F ⟶ F) (a : Γ(W, ⊤))
    (hY : Y ≫ Y = (globalSmulCenter W a).app F) (z : W) (h : IsCyclicAt Y a z) :
    letI := DoubleCover.moduleOfEnd (stalkHom Y z) (stalkHom_comp_self Y a hY z)
    Nonempty (QuadraticAlgebra (ringStalk W.sheaf z)
        ((TopCat.Presheaf.germ W.sheaf.obj ⊤ z trivial).hom a) 0
      ≃ₗ[QuadraticAlgebra (ringStalk W.sheaf z)
        ((TopCat.Presheaf.germ W.sheaf.obj ⊤ z trivial).hom a) 0] modStalk F z) := by
  obtain ⟨Φ, hΦ⟩ := h
  exact DoubleCover.nonempty_linearEquiv_of_cyclic _ _ Φ hΦ

end Sheaf

/-! ### From the fibre to the stalk -/

section Pullback

open scoped TensorProduct

/-- Base change along a local homomorphism carries `𝔪_A N` into `𝔪_B (B ⊗ N)`. -/
theorem one_tmul_mem_smul_top {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] (hloc : IsLocalHom (algebraMap A B)) {N : Type*}
    [AddCommGroup N] [Module A N] {n : N}
    (h : n ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N)) :
    (1 : B) ⊗ₜ[A] n ∈ IsLocalRing.maximalIdeal B • (⊤ : Submodule B (B ⊗[A] N)) := by
  refine Submodule.smul_induction_on h (fun r hr n _ => ?_) fun x y hx hy => ?_
  · have e : (1 : B) ⊗ₜ[A] (r • n) = algebraMap A B r • ((1 : B) ⊗ₜ[A] n) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rw [e]
    refine Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_)
      Submodule.mem_top
    exact (IsLocalRing.mem_maximalIdeal _).1 hr (hloc.map_nonunit r hu)
  · rw [TensorProduct.tmul_add]
    exact Submodule.add_mem _ hx hy

/-- **(i) Vanishing at a point passes to the pullback.** If `u : F ⟶ G` vanishes at `j x`,
then `j^* u` vanishes at `x`. No hypothesis on `F`, `G`. -/
theorem vanishesAt_pullback_map {P W : Scheme.{0}} (j : P ⟶ W) {F G : W.Modules} (u : F ⟶ G)
    (x : P) (h : VanishesAt u (j x)) :
    VanishesAt ((Scheme.Modules.pullback j).map u) x := by
  let : Algebra (ringStalk W.sheaf (j x)) (ringStalk P.sheaf x) := (j.stalkMap x).hom.toAlgebra
  have hloc : IsLocalHom (algebraMap (ringStalk W.sheaf (j x)) (ringStalk P.sheaf x)) :=
    inferInstanceAs (IsLocalHom (j.stalkMap x).hom)
  let eF : modStalk ((Scheme.Modules.pullback j).obj F) x ≃ₗ[ringStalk P.sheaf x]
      (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk F (j x)) :=
    Scheme.Modules.pullbackStalkEquiv j F x
  let eG : modStalk ((Scheme.Modules.pullback j).obj G) x ≃ₗ[ringStalk P.sheaf x]
      (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk G (j x)) :=
    Scheme.Modules.pullbackStalkEquiv j G x
  let L : (ringStalk P.sheaf x) ⊗[ringStalk W.sheaf (j x)] (modStalk F (j x))
      →ₗ[ringStalk P.sheaf x] modStalk ((Scheme.Modules.pullback j).obj G) x :=
    stalkHom ((Scheme.Modules.pullback j).map u) x ∘ₗ eF.symm.toLinearMap
  have key : ∀ w, L w ∈ IsLocalRing.maximalIdeal (ringStalk P.sheaf x) •
      (⊤ : Submodule (ringStalk P.sheaf x)
        (modStalk ((Scheme.Modules.pullback j).obj G) x)) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | tmul r m0 =>
      have e1 : r ⊗ₜ[ringStalk W.sheaf (j x)] m0 =
          r • ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)] m0) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e1, map_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨V, hz, t, rfl⟩ := exists_germ_eq F m0
      have e2 : eF.symm ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)]
          germAt F V (j x) hz t) = _ :=
        Scheme.Modules.pullbackStalkEquiv_symm_one_tmul j F x V hz t
      have e3 : eG.symm ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)]
          germAt G V (j x) hz (Scheme.Modules.Hom.app u V t)) = _ :=
        Scheme.Modules.pullbackStalkEquiv_symm_one_tmul j G x V hz
          (Scheme.Modules.Hom.app u V t)
      have n := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.naturality u
      simp only [Functor.id_map, Functor.comp_map] at n
      have hs := congrArg (fun r : F ⟶ (Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.pullback j).obj G) => r.val.app (op V) t) n
      have e4 : L ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)]
            germAt F V (j x) hz t) =
          eG.symm ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)]
            stalkHom u (j x) (germAt F V (j x) hz t)) := by
        refine (congrArg (stalkHom ((Scheme.Modules.pullback j).map u) x) e2).trans ?_
        refine (stalkHom_germAt ((Scheme.Modules.pullback j).map u) x (j ⁻¹ᵁ V) hz _).trans ?_
        refine (congrArg (germAt ((Scheme.Modules.pullback j).obj G) (j ⁻¹ᵁ V) x hz)
          hs.symm).trans ?_
        refine e3.symm.trans ?_
        exact congrArg (fun y => eG.symm ((1 : ringStalk P.sheaf x) ⊗ₜ[ringStalk W.sheaf (j x)] y))
          (stalkHom_germAt u (j x) V hz t).symm
      rw [e4]
      exact map_mem_smul_top_of_mem _ eG.symm.toLinearMap (one_tmul_mem_smul_top hloc (h _))
  intro m
  have h1 := key (eF m)
  have h2 : L (eF m) = stalkHom ((Scheme.Modules.pullback j).map u) x m :=
    congrArg (stalkHom ((Scheme.Modules.pullback j).map u) x) (eF.symm_apply_apply m)
  rw [h2] at h1
  exact h1

end Pullback

section Fibre

variable {X : Over (Spec (.of ℂ))}

attribute [local instance] AlgebraicGeometry.modulesLinear PencilEnd.famLinear

open PencilEndRestrict

/-- The point `x` of `X` is rational: every germ at `x` is a constant modulo `𝔪_x`. This is
the conclusion of `Spectral.exists_sub_constGerm_mem`, which holds at closed points. -/
def IsRationalPt (x : X.left) : Prop :=
  ∀ r : ringStalk X.left.sheaf x, ∃ c : ℂ,
    r - constGerm x c ∈ IsLocalRing.maximalIdeal (ringStalk X.left.sheaf x)

/-- Closed points of a scheme locally of finite type over `ℂ` are rational. -/
theorem isRationalPt_of_isClosed [LocallyOfFiniteType X.hom] (x : X.left)
    (hx : IsClosed ({x} : Set X.left)) : IsRationalPt x :=
  exists_sub_constGerm_mem x hx

/-- The constant `c₀` on `X × 𝔸¹` restricts to the constant `c₀` on the fibre, on germs. -/
theorem stalkMap_germ_polyFn_C (l c₀ : ℂ) (x : X.left) :
    ((fibreSection X l).stalkMap x).hom
      ((TopCat.Presheaf.germ (fam X).sheaf.obj ⊤ (fibreSection X l x) trivial).hom
        (polyFn X (Polynomial.C c₀))) = constGerm x c₀ := by
  refine ((fibreSection X l).germ_stalkMap_apply ⊤ x trivial _).trans ?_
  have h := PencilEndFibre.appTop_baseScalars (famA X) X.hom (fibreSection X l)
    (Polynomial.evalRingHom l) (fibreSection_famA l) (Polynomial.C c₀)
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_C] at h
  exact congrArg (TopCat.Presheaf.germ X.left.sheaf.obj ⊤ x trivial).hom h

/-- At a point of the fibre over `l` lying over a rational point of `X`, every germ is a
constant modulo the maximal ideal. -/
theorem exists_sub_germ_polyFn_C_mem (l : ℂ) (x : X.left) (hx : IsRationalPt x)
    (c : ringStalk (fam X).sheaf (fibreSection X l x)) :
    ∃ c₀ : ℂ, c - (TopCat.Presheaf.germ (fam X).sheaf.obj ⊤ (fibreSection X l x) trivial).hom
      (polyFn X (Polynomial.C c₀)) ∈
        IsLocalRing.maximalIdeal (ringStalk (fam X).sheaf (fibreSection X l x)) := by
  obtain ⟨c₀, hc₀⟩ := hx (((fibreSection X l).stalkMap x).hom c)
  refine ⟨c₀, (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
    (IsLocalRing.mem_maximalIdeal _).1 hc₀ ?_⟩
  have h1 := hu.map ((fibreSection X l).stalkMap x).hom
  have h2 := (map_sub ((fibreSection X l).stalkMap x).hom c _).trans
    (congrArg (fun y => ((fibreSection X l).stalkMap x).hom c - y)
      (stalkMap_germ_polyFn_C l c₀ x))
  exact h2 ▸ h1

/-- The scalar `C c₀` of the `ℂ[T]`-structure acts on stalks through the germ of the constant
function `c₀`. -/
theorem stalkHom_C_smul_id (c₀ : ℂ) (F : (fam X).Modules) (z : fam X) (m : modStalk F z) :
    stalkHom ((Polynomial.C c₀ : Polynomial ℂ) • 𝟙 F) z m =
      (TopCat.Presheaf.germ (fam X).sheaf.obj ⊤ z trivial).hom (polyFn X (Polynomial.C c₀)) •
        m := by
  rw [PencilEndFibre.smul_eq_comp_globalSmulCenter (famA X), Category.id_comp]
  exact stalkHom_globalSmulCenter _ F z m

/-- `Y² = f` for the `ℂ[T]`-structure is `Y² =` multiplication by the function `f(T)`. -/
theorem comp_self_eq_globalSmulCenter {F : (fam X).Modules} (Y : F ⟶ F) (f : Polynomial ℂ)
    (hY : Y ≫ Y = f • 𝟙 F) : Y ≫ Y = (globalSmulCenter (fam X) (polyFn X f)).app F := by
  rw [hY, PencilEndFibre.smul_eq_comp_globalSmulCenter (famA X), Category.id_comp]
  rfl

/-- Restriction to the fibre over `l` of `Y - c₀`. -/
theorem pullback_map_sub_C_smul (l c₀ : ℂ) {F : (fam X).Modules} (Y : F ⟶ F) :
    (Scheme.Modules.pullback (fibreSection X l)).map
        (Y - (Polynomial.C c₀ : Polynomial ℂ) • 𝟙 F) =
      (Scheme.Modules.pullback (fibreSection X l)).map Y - c₀ • 𝟙 _ := by
  have h1 := PencilEndFibre.pullback_fibreSection_map_smul l (Polynomial.C c₀) (𝟙 F)
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear] at h1
  rw [Functor.map_sub, h1, Polynomial.eval_C, CategoryTheory.Functor.map_id]

/-- **(ii) From the fibre to the stalk.** `F` finite locally free of rank two on `X × 𝔸¹`,
`Y² = f(T)`, `x` a rational point of `X`. If no `s_l^* Y - c`, `c ∈ ℂ`, vanishes at `x`, then
`Y` is cyclic at the point `s_l(x)` of `X × 𝔸¹`. -/
theorem isCyclicAt_fibreSection {F : (fam X).Modules}
    (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F 2) (Y : F ⟶ F)
    (f : Polynomial ℂ) (hY : Y ≫ Y = f • 𝟙 F) (l : ℂ) (x : X.left) (hx : IsRationalPt x)
    (h : ∀ c : ℂ, ¬ VanishesAt
      ((Scheme.Modules.pullback (fibreSection X l)).map Y - c • 𝟙 _) x) :
    IsCyclicAt Y (polyFn X f) (fibreSection X l x) := by
  refine isCyclicAt_of_nonscalar hF Y _ (comp_self_eq_globalSmulCenter Y f hY) _ fun c => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨c₀, hc₀⟩ := exists_sub_germ_polyFn_C_mem l x hx c
  refine h c₀ ?_
  rw [← pullback_map_sub_C_smul]
  refine vanishesAt_pullback_map (fibreSection X l) _ x fun m => ?_
  have h1 : stalkHom Y (fibreSection X l x) =
      stalkHom (Y - (Polynomial.C c₀ : Polynomial ℂ) • 𝟙 F) (fibreSection X l x) +
        stalkHom ((Polynomial.C c₀ : Polynomial ℂ) • 𝟙 F) (fibreSection X l x) := by
    rw [← stalkHom_add, sub_add_cancel]
  have h2 := LinearMap.congr_fun h1 m
  rw [LinearMap.add_apply, stalkHom_C_smul_id] at h2
  have e : stalkHom (Y - (Polynomial.C c₀ : Polynomial ℂ) • 𝟙 F) (fibreSection X l x) m =
      (stalkHom Y (fibreSection X l x) m - c • m) +
        (c - (TopCat.Presheaf.germ (fam X).sheaf.obj ⊤ (fibreSection X l x) trivial).hom
          (polyFn X (Polynomial.C c₀))) • m := by
    rw [h2]
    module
  rw [e]
  exact Submodule.add_mem _ (hcon m) (Submodule.smul_mem_smul hc₀ Submodule.mem_top)

end Fibre

/-! ### Generization -/

section Specialization

variable {W : Scheme.{0}}

/-- The germ of a function on `U`, in the stalk spelling of this file. -/
noncomputable abbrev germR (U : W.Opens) (x : W) (hx : x ∈ U) (c : Γ(W, U)) :
    ringStalk W.sheaf x :=
  (TopCat.Presheaf.germ W.sheaf.obj U x hx).hom c

/-- A function invertible at `z₀` is invertible at every generization of `z₀`. -/
theorem isUnit_germR_of_specializes {U : W.Opens} {z z₀ : W} (h : z ⤳ z₀) (hz₀ : z₀ ∈ U)
    (hz : z ∈ U) (d : Γ(W, U)) (hd : IsUnit (germR U z₀ hz₀ d)) : IsUnit (germR U z hz d) := by
  have h1 : z₀ ∈ W.basicOpen d := (W.mem_basicOpen d z₀ hz₀).2 hd
  have h2 : z ∈ W.basicOpen d := h.mem_open (W.basicOpen d).isOpen h1
  exact (W.mem_basicOpen d z hz).1 h2

/-- On an affine open, a function outside the prime of `x` is invertible at `x`. -/
theorem isUnit_germR_of_mem_primeCompl {U : W.Opens} (hU : IsAffineOpen U) {x : W} (hx : x ∈ U)
    {c : Γ(W, U)} (hc : c ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) :
    IsUnit (germR U x hx c) := by
  let : Algebra Γ(W, U) (W.presheaf.stalk x) := (W.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (W.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (W.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal c).mpr hc

/-- Every germ of a function at a point of an affine open is a fraction of functions on it. -/
theorem exists_germR_mul_eq {U : W.Opens} (hU : IsAffineOpen U) {x : W} (hx : x ∈ U)
    (r : ringStalk W.sheaf x) :
    ∃ α σ : Γ(W, U), IsUnit (germR U x hx σ) ∧ germR U x hx σ * r = germR U x hx α := by
  let : Algebra Γ(W, U) (W.presheaf.stalk x) := (W.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (W.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨α, σ⟩, h⟩ := IsLocalization.surj (S := W.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl r
  exact ⟨α, σ, isUnit_germR_of_mem_primeCompl hU hx σ.2, (mul_comm _ _).trans h⟩

/-- Every germ of a quasi-coherent module at a point of an affine open is a fraction of a
section on it (`Stacks.ModuleStalkSpecialization.exists_germ_smul_eq_germ`). -/
theorem exists_germR_smul_eq (F : W.Modules) [F.IsQuasicoherent] {U : W.Opens}
    (hU : IsAffineOpen U) {x : W} (hx : x ∈ U) (m : modStalk F x) :
    ∃ (s : Γ(F, U)) (c : Γ(W, U)), IsUnit (germR U x hx c) ∧
      germR U x hx c • m = germAt F U x hx s := by
  obtain ⟨s, c, hc, h⟩ := Stacks.ModuleStalkSpecialization.exists_germ_smul_eq_germ F hU hx m
  exact ⟨s, c, isUnit_germR_of_mem_primeCompl hU hx hc, h⟩

/-- Two sections of a quasi-coherent module on an affine open with the same germ at a point
agree after multiplication by a function invertible at that point. -/
theorem exists_smul_eq_of_germAt_eq (F : W.Modules) [F.IsQuasicoherent] {U : W.Opens}
    (hU : IsAffineOpen U) {x : W} (hx : x ∈ U) (s t : Γ(F, U))
    (h : germAt F U x hx s = germAt F U x hx t) :
    ∃ c : Γ(W, U), IsUnit (germR U x hx c) ∧ c • s = c • t := by
  obtain ⟨c, hc, h⟩ := Stacks.ModuleStalkSpecialization.exists_smul_eq_of_germ_eq F hU hx s t h
  exact ⟨c, isUnit_germR_of_mem_primeCompl hU hx hc, h⟩

/-- **(α) Cyclicity passes to generizations.** `F` quasi-coherent with `F_z` free of rank
two, `Y² = a`. If `z` specializes to `z₀` and `Y` is cyclic at `z₀`, then `Y` is cyclic at
`z`. -/
theorem isCyclicAt_of_specializes' {F : W.Modules} [F.IsQuasicoherent] (Y : F ⟶ F)
    (a : Γ(W, ⊤)) (hY : Y ≫ Y = (globalSmulCenter W a).app F) {z z₀ : W} (h : z ⤳ z₀)
    (hfree : Module.Free (ringStalk W.sheaf z) (modStalk F z))
    (hfin : Module.Finite (ringStalk W.sheaf z) (modStalk F z))
    (hrk : Module.finrank (ringStalk W.sheaf z) (modStalk F z) = 2)
    (hc : IsCyclicAt Y a z₀) : IsCyclicAt Y a z := by
  obtain ⟨_, ⟨U, hU : IsAffineOpen U, rfl⟩, hz₀U, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z₀) isOpen_univ
  have hzU : z ∈ U := h.mem_open U.isOpen hz₀U
  obtain ⟨Φ, hΦ⟩ := hc
  set v := Φ (1, 0) with hv
  have hYv : stalkHom Y z₀ v = Φ (0, 1) := by
    rw [hv, hΦ]
    simp
  have hrep : ∀ m₀ : modStalk F z₀,
      m₀ = (Φ.symm m₀).1 • v + (Φ.symm m₀).2 • stalkHom Y z₀ v := by
    intro m₀
    rw [hYv, hv, ← map_smul, ← map_smul, ← map_add]
    simp
  obtain ⟨t, c₁, hc₁, ht⟩ := exists_germR_smul_eq F hU hz₀U v
  have hYt₀ : germR U z₀ hz₀U c₁ • stalkHom Y z₀ v =
      germAt F U z₀ hz₀U (Scheme.Modules.Hom.app Y U t) := by
    rw [← map_smul, ht]
    exact stalkHom_germAt Y z₀ U hz₀U t
  have claim : ∀ s : Γ(F, U), ∃ d β β' : Γ(W, U), IsUnit (germR U z₀ hz₀U d) ∧
      d • s = β • t + β' • Scheme.Modules.Hom.app Y U t := by
    intro s
    obtain ⟨α, σ, hσ, hα⟩ := exists_germR_mul_eq hU hz₀U (Φ.symm (germAt F U z₀ hz₀U s)).1
    obtain ⟨α', σ', hσ', hα'⟩ := exists_germR_mul_eq hU hz₀U (Φ.symm (germAt F U z₀ hz₀U s)).2
    have e : germAt F U z₀ hz₀U ((σ * σ' * c₁) • s) =
        germAt F U z₀ hz₀U ((α * σ') • t + (α' * σ) • Scheme.Modules.Hom.app Y U t) := by
      have e1 : germAt F U z₀ hz₀U ((σ * σ' * c₁) • s) =
          (germR U z₀ hz₀U σ * germR U z₀ hz₀U σ' * germR U z₀ hz₀U c₁) •
            germAt F U z₀ hz₀U s :=
        (germAt_smul F hz₀U _ s).trans (congrArg (· • germAt F U z₀ hz₀U s)
          ((map_mul _ _ _).trans (congrArg (· * germR U z₀ hz₀U c₁) (map_mul _ _ _))))
      have e2 : germAt F U z₀ hz₀U ((α * σ') • t + (α' * σ) • Scheme.Modules.Hom.app Y U t) =
          (germR U z₀ hz₀U α * germR U z₀ hz₀U σ') • germAt F U z₀ hz₀U t +
            (germR U z₀ hz₀U α' * germR U z₀ hz₀U σ) •
              germAt F U z₀ hz₀U (Scheme.Modules.Hom.app Y U t) :=
        (germAt_add F hz₀U _ _).trans (congrArg₂ (· + ·)
          ((germAt_smul F hz₀U _ t).trans (congrArg (· • germAt F U z₀ hz₀U t) (map_mul _ _ _)))
          ((germAt_smul F hz₀U _ _).trans (congrArg
            (· • germAt F U z₀ hz₀U (Scheme.Modules.Hom.app Y U t)) (map_mul _ _ _))))
      rw [e1, e2, ← ht, ← hYt₀, ← hα, ← hα']
      conv_lhs => rw [hrep (germAt F U z₀ hz₀U s)]
      module
    obtain ⟨τ, hτ, hτe⟩ := exists_smul_eq_of_germAt_eq F hU hz₀U _ _ e
    refine ⟨τ * (σ * σ' * c₁), τ * (α * σ'), τ * (α' * σ), ?_, ?_⟩
    · have e3 : germR U z₀ hz₀U (τ * (σ * σ' * c₁)) = germR U z₀ hz₀U τ *
          (germR U z₀ hz₀U σ * germR U z₀ hz₀U σ' * germR U z₀ hz₀U c₁) :=
        (map_mul _ _ _).trans (congrArg (germR U z₀ hz₀U τ * ·)
          ((map_mul _ _ _).trans (congrArg (· * germR U z₀ hz₀U c₁) (map_mul _ _ _))))
      rw [e3]
      exact hτ.mul ((hσ.mul hσ').mul hc₁)
    · rw [mul_smul, hτe, smul_add]
      simp only [mul_smul]
  have hw : ∀ m : modStalk F z, ∃ r s : ringStalk W.sheaf z,
      m = r • germAt F U z hzU t + s • stalkHom Y z (germAt F U z hzU t) := by
    intro m
    obtain ⟨s, c₂, hc₂, hs⟩ := exists_germR_smul_eq F hU hzU m
    obtain ⟨d, β, β', hd, hds⟩ := claim s
    have hd' := isUnit_germR_of_specializes h hz₀U hzU d hd
    have e : germR U z hzU d • germR U z hzU c₂ • m =
        germR U z hzU β • germAt F U z hzU t +
          germR U z hzU β' • stalkHom Y z (germAt F U z hzU t) := by
      rw [hs, stalkHom_germAt Y z U hzU t]
      refine (germAt_smul F hzU d s).symm.trans ((congrArg (germAt F U z hzU) hds).trans ?_)
      exact (germAt_add F hzU _ _).trans (congrArg₂ (· + ·) (germAt_smul F hzU _ _)
        (germAt_smul F hzU _ _))
    obtain ⟨u, hu⟩ := hd'.mul hc₂
    refine ⟨↑u⁻¹ * germR U z hzU β, ↑u⁻¹ * germR U z hzU β', ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← e, smul_smul, smul_smul, mul_assoc, ← hu,
      Units.inv_mul, one_smul]
  have := hfree
  have := hfin
  obtain ⟨Φ', -, hΦ'⟩ := exists_cyclic_equiv_of_span hrk (stalkHom Y z) _
    (stalkHom_comp_self Y a hY z) (germAt F U z hzU t) hw
  exact ⟨Φ', hΦ'⟩

/-- A finite locally free module of constant rank is quasi-coherent. -/
theorem isQuasicoherent_of_isFiniteLocallyFreeOfRank (F : W.Modules) (n : ℕ)
    (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F n) : F.IsQuasicoherent := by
  have h : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F n
  obtain ⟨q, hq, -⟩ := h.exists_isFiniteLocallyFreeData
  let _ : q.IsLocallyFreeData := hq
  exact q.quasiCoherentData.isQuasicoherent

/-- **(α)**, for a finite locally free module of rank two. -/
theorem isCyclicAt_of_specializes {F : W.Modules}
    (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F 2) (Y : F ⟶ F) (a : Γ(W, ⊤))
    (hY : Y ≫ Y = (globalSmulCenter W a).app F) {z z₀ : W} (h : z ⤳ z₀)
    (hc : IsCyclicAt Y a z₀) : IsCyclicAt Y a z :=
  have := isQuasicoherent_of_isFiniteLocallyFreeOfRank F 2 hF
  isCyclicAt_of_specializes' Y a hY h (stalk_free_finrank F 2 hF z).1
    (stalk_free_finrank F 2 hF z).2.1 (stalk_free_finrank F 2 hF z).2.2 hc

end Specialization

/-! ### All points of `X × 𝔸¹` -/

section AllPoints

variable {X : Over (Spec (.of ℂ))}

attribute [local instance] AlgebraicGeometry.modulesLinear PencilEnd.famLinear

open PencilEndRestrict

/-- A closed point of `X × 𝔸¹` is `s_l(x)` for its image `x` in `X` and some `l ∈ ℂ`. -/
theorem exists_fibreSection_eq [LocallyOfFiniteType X.hom] (y : fam X)
    (hy : IsClosed ({y} : Set (fam X))) : ∃ l : ℂ, fibreSection X l (famX X y) = y := by
  set j := (fam X).fromSpecResidueField y with hjdef
  let e := residueFieldIsoBase (famX X ≫ X.hom) y hy
  have hs : Spec.map e.inv = j ≫ famX X ≫ X.hom := SpecMap_residueFieldIsoBase_inv _ _ _
  let ψ := Spec.preimage (Spec.map e.hom ≫ j ≫ famA X)
  have hψ : Spec.map ψ = Spec.map e.hom ≫ j ≫ famA X := Spec.map_preimage _
  have hψC : CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)) ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, Spec.map_id, Category.assoc, Category.assoc]
    change Spec.map e.hom ≫ j ≫ famA X ≫ aff1Str = _
    rw [← pullback.condition, ← hs, ← Spec.map_comp, e.inv_hom_id, Spec.map_id]
  have hψe : ψ = CommRingCat.ofHom (Polynomial.evalRingHom (ψ.hom Polynomial.X)) := by
    ext1
    refine Polynomial.ringHom_ext (fun c => ?_) (by simp)
    have := congrArg (fun k => k.hom c) hψC
    simpa using this
  refine ⟨ψ.hom Polynomial.X, ?_⟩
  have hjA : j ≫ famA X = (j ≫ famX X ≫ X.hom) ≫ aff1Pt (ψ.hom Polynomial.X) := by
    rw [← hs]
    change _ = Spec.map e.inv ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.evalRingHom (ψ.hom Polynomial.X)))
    rw [← hψe, hψ, ← Category.assoc, ← Spec.map_comp, e.hom_inv_id, Spec.map_id,
      Category.id_comp]
  have hj : (j ≫ famX X) ≫ fibreSection X (ψ.hom Polynomial.X) = j := by
    apply pullback.hom_ext
    · rw [Category.assoc, fibreSection_famX, Category.comp_id]
    · rw [Category.assoc, fibreSection_famA, hjA]
      simp only [Category.assoc]
  have hp : j (IsLocalRing.closedPoint _) = y := Scheme.fromSpecResidueField_apply y _
  have h1 : fibreSection X (ψ.hom Polynomial.X) (famX X (j (IsLocalRing.closedPoint _))) =
      j (IsLocalRing.closedPoint _) :=
    congrArg (fun k : Spec ((fam X).residueField y) ⟶ fam X =>
      k (IsLocalRing.closedPoint _)) hj
  rw [hp] at h1
  exact h1

/-- **(β) Every point of `X × 𝔸¹` specializes to a point `s_l(x)` with `x` closed in `X`.** -/
theorem exists_specializes_fibreSection [LocallyOfFiniteType X.hom] (z : fam X) :
    ∃ (l : ℂ) (x : X.left), IsClosed ({x} : Set X.left) ∧ z ⤳ fibreSection X l x := by
  have : JacobsonSpace (fam X) := LocallyOfFiniteType.jacobsonSpace (famX X ≫ X.hom)
  obtain ⟨y, hyz, hycl⟩ := nonempty_inter_closedPoints (Z := closure {z})
    ⟨z, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  have hycl' : IsClosed ({y} : Set (fam X)) := hycl
  obtain ⟨l, hl⟩ := exists_fibreSection_eq y hycl'
  refine ⟨l, famX X y, ?_, ?_⟩
  · have h1 : ({famX X y} : Set X.left) = fibreSection X l ⁻¹' {y} := by
      ext x'
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      refine ⟨fun h => h ▸ hl, fun h => ?_⟩
      have h2 : famX X (fibreSection X l x') = x' :=
        congrArg (fun k : X.left ⟶ X.left => k x') (fibreSection_famX (X := X) l)
      rw [h] at h2
      exact h2.symm
    rw [h1]
    exact hycl'.preimage (fibreSection X l).continuous
  · rw [hl]
    exact specializes_iff_mem_closure.2 hyz

/-- **C5 (c) at every point of `X × 𝔸¹`.** `X` locally of finite type over `ℂ`, `F` finite
locally free of rank two on `X × 𝔸¹`, `Y² = f(T)`. If for every `l ∈ ℂ` and every closed
point `x` of `X` no `s_l^* Y - c`, `c ∈ ℂ`, vanishes at `x`, then `Y` is cyclic at every
point of `X × 𝔸¹`. -/
theorem isCyclicAt_of_forall_closed [LocallyOfFiniteType X.hom] {F : (fam X).Modules}
    (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F 2) (Y : F ⟶ F)
    (f : Polynomial ℂ) (hY : Y ≫ Y = f • 𝟙 F)
    (h : ∀ (l : ℂ) (x : X.left), IsClosed ({x} : Set X.left) → ∀ c : ℂ, ¬ VanishesAt
      ((Scheme.Modules.pullback (fibreSection X l)).map Y - c • 𝟙 _) x) (z : fam X) :
    IsCyclicAt Y (polyFn X f) z := by
  obtain ⟨l, x, hx, hz⟩ := exists_specializes_fibreSection z
  exact isCyclicAt_of_specializes hF Y _ (comp_self_eq_globalSmulCenter Y f hY) hz
    (isCyclicAt_fibreSection hF Y f hY l x (isRationalPt_of_isClosed x hx) (h l x hx))

/-- The same with the hypothesis at every rational point (a closed point is rational). -/
theorem isCyclicAt_of_forall_rational [LocallyOfFiniteType X.hom] {F : (fam X).Modules}
    (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F 2) (Y : F ⟶ F)
    (f : Polynomial ℂ) (hY : Y ≫ Y = f • 𝟙 F)
    (h : ∀ (l : ℂ) (x : X.left), IsRationalPt x → ∀ c : ℂ, ¬ VanishesAt
      ((Scheme.Modules.pullback (fibreSection X l)).map Y - c • 𝟙 _) x) (z : fam X) :
    IsCyclicAt Y (polyFn X f) z :=
  isCyclicAt_of_forall_closed hF Y f hY
    (fun l x hx => h l x (isRationalPt_of_isClosed x hx)) z

/-- At every point of `X × 𝔸¹` the stalk is free of rank one over `𝒪_z[y]/(y² - f)`. -/
theorem nonempty_linearEquiv_quadraticAlgebra_of_forall_closed [LocallyOfFiniteType X.hom]
    {F : (fam X).Modules} (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F 2)
    (Y : F ⟶ F) (f : Polynomial ℂ) (hY : Y ≫ Y = f • 𝟙 F)
    (h : ∀ (l : ℂ) (x : X.left), IsClosed ({x} : Set X.left) → ∀ c : ℂ, ¬ VanishesAt
      ((Scheme.Modules.pullback (fibreSection X l)).map Y - c • 𝟙 _) x) (z : fam X) :
    letI := DoubleCover.moduleOfEnd (stalkHom Y z)
      (stalkHom_comp_self Y (polyFn X f) (comp_self_eq_globalSmulCenter Y f hY) z)
    Nonempty (QuadraticAlgebra (ringStalk (fam X).sheaf z)
        ((TopCat.Presheaf.germ (fam X).sheaf.obj ⊤ z trivial).hom (polyFn X f)) 0
      ≃ₗ[QuadraticAlgebra (ringStalk (fam X).sheaf z)
        ((TopCat.Presheaf.germ (fam X).sheaf.obj ⊤ z trivial).hom (polyFn X f)) 0]
        modStalk F z) :=
  nonempty_linearEquiv_quadraticAlgebra Y (polyFn X f) (comp_self_eq_globalSmulCenter Y f hY) z
    (isCyclicAt_of_forall_closed hF Y f hY h z)

end AllPoints

end AbelianPetri.Spectral.SpectralLine
