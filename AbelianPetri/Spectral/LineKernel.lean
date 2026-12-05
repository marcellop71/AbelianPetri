/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.LineCharts
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Kernels of a pencil of linear maps, as sheaves on the line by charts

Plan J, version 2, lemma C2: the linear algebra, in the vocabulary of `LineCharts.lean`
(Mathlib and `LineCharts` only). `k` a field, `V`, `W` vector spaces over `k`, `a, b : V → W`
linear. The map of sheaves on `ℙ¹` in question is `a - l b : V ⊗ 𝒪 → W ⊗ 𝒪(1)`.

## Definitions

* `LineGluing.Hom`, `LineGluing.Iso`: morphisms and isomorphisms of `LineGluing`s (a linear map
  on each of the three modules, compatible with the restrictions), with `twist`, `symm`,
  `trans`, `comp`, `Hom.mapSections`, `Iso.sections`, `Iso.H1`.
* `LineGluing.const k V`: the constant sheaf `V ⊗ 𝒪` (`k[l] ⊗ V`, `k[l'] ⊗ V`, `k[T, T⁻¹] ⊗ V`).
* `LineGluing.pencilMap A u a b : A ⊗ V → A ⊗ W`, the map `a - u b` over a `k`-algebra `A`.
* `LineGluing.kerGluing a b`: the kernel of `a - l b`, by charts: `ker(a - l b)` over `k[l]`,
  `ker(b - l' a)` over `k[l']`, `ker(a - T b)` over `k[T, T⁻¹]`, with the restrictions of
  `const k V` (`pencilMap_swap`: over the overlap `a - T b = -T (b - T⁻¹ a)`).

## Results

* `Hom.exact_mapSections`, `Hom.mapSections_injective`, `Hom.finite_sections`,
  `Hom.finrank_sections_le`: global sections are left exact, and
  `h⁰(G') ≤ h⁰(G) + h⁰(G'')` for `0 → G → G' → G''`.
* `IsLocalizing.of_iso`, `prod_twist`.
* `W = 0`: `kerGluingIsoConst : kerGluing a b ≅ const k V`; for `dim V = 2`,
  `constIso : 𝒪 ⊕ 𝒪 ≅ const k V`, `finrank_sections_const : h⁰((V ⊗ 𝒪)(d)) = 2 (d + 1)⁺`,
  `finrank_H1_const : h¹ = 2 (-d - 1)⁺`, and the same for `kerGluing`
  (`finrank_sections_kerGluing_of_subsingleton`, `finrank_H1_kerGluing_of_subsingleton`).
* `dim V = 2`, `dim W = 1`, every `a - l b` (`l ∈ k`) and `b` onto, i.e. `a`, `b` linearly
  independent functionals (`exists_dual_bases`: they are the coordinates of a basis):
  `kerGluingIso : 𝒪(-1) ≅ kerGluing a b`; hence
  `finrank_sections_kerGluing : h⁰(K(d)) = d⁺`, `finrank_H1_kerGluing : h¹(K(d)) = (-d)⁺`,
  and `kerGluing_isLocalizing`: `K` is quasi-coherent, its modules on the two charts are free
  of rank `1 = dim V - dim W`, and `a - l b`, `b - l' a` are onto over `k[l]`, `k[l']`.
* The two cases of C2, as statements on `h⁰` of the twists of a `LineGluing` `G`:
  `finrank_sections_twist_of_iso_const` (`G ≅ V ⊗ 𝒪`, `dim V = 2`: `h⁰(G(d)) = 2 (d + 1)⁺`, so
  `h⁰(G(-1)) = 0`) and `finrank_sections_twist_of_exact` (`0 → L → G → K` exact on the charts
  with `L ≅ 𝒪(1)` and `K = kerGluing a b` as above: `h⁰(G(d)) = d + 2` for `d ≤ 0`, so
  `h⁰(G(-1)) = 1`).

## Not proved here

* **The kernel of `a - l b` is not the restriction of the family of kernels to `x × ℙ¹` when
  `x` is on the curve.** For two independent functionals on a plane it is `𝒪(-1)`, of rank one;
  the restriction of the family has rank two and is an extension of this kernel by a
  `Tor₁` term isomorphic to `𝒪(1)` (C2 of the plan: `𝒪(1) ⊕ 𝒪(-1)`). The invariant
  `h⁰(F_x(-1)) ≠ 0` comes from the `Tor₁` term alone: `h⁰(K(-1)) = 0`. This file gives the
  consequence for `h⁰` of an extension (`finrank_sections_twist_of_exact`), not the extension.
* That an extension of `𝒪(-1)` by `𝒪(1)` splits (`H¹(𝒪(2)) = 0`), and `h¹` of an extension:
  there is no long exact sequence here, only left exactness of sections.
* The general case: for arbitrary `dim V`, `dim W` and `k` algebraically closed, that
  surjectivity of every `a - l b` and of `b` makes `a - l b` onto over `k[l]` with a kernel
  locally free of rank `dim V - dim W`. Only `(dim V, dim W) = (2, 0), (2, 1)` are done.
-/

noncomputable section

namespace AbelianPetri.Spectral

open Polynomial LaurentPolynomial Module TensorProduct

namespace LineGluing

/-! ### Morphisms and isomorphisms -/

section Hom

variable {k : Type*} [CommRing k]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]
variable {P₀ P₁ P₀₁ : Type*} [AddCommGroup P₀] [Module k[X] P₀]
  [AddCommGroup P₁] [Module k[X] P₁] [AddCommGroup P₀₁] [Module k[T;T⁻¹] P₀₁]

/-- A morphism of sheaves on the line, by charts: a linear map on each of the three modules,
compatible with the restrictions. -/
structure Hom (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁) where
  /-- On the chart at `0`. -/
  f₀ : M₀ →ₗ[k[X]] N₀
  /-- On the chart at `∞`. -/
  f₁ : M₁ →ₗ[k[X]] N₁
  /-- On the overlap. -/
  f₀₁ : M₀₁ →ₗ[k[T;T⁻¹]] N₀₁
  comm₀ : ∀ a, f₀₁ (G.res₀ a) = G'.res₀ (f₀ a)
  comm₁ : ∀ b, f₀₁ (G.res₁ b) = G'.res₁ (f₁ b)

/-- An isomorphism of sheaves on the line, by charts. -/
structure Iso (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁) where
  /-- On the chart at `0`. -/
  e₀ : M₀ ≃ₗ[k[X]] N₀
  /-- On the chart at `∞`. -/
  e₁ : M₁ ≃ₗ[k[X]] N₁
  /-- On the overlap. -/
  e₀₁ : M₀₁ ≃ₗ[k[T;T⁻¹]] N₀₁
  comm₀ : ∀ a, e₀₁ (G.res₀ a) = G'.res₀ (e₀ a)
  comm₁ : ∀ b, e₀₁ (G.res₁ b) = G'.res₁ (e₁ b)

variable {G : LineGluing k M₀ M₁ M₀₁} {G' : LineGluing k N₀ N₁ N₀₁}
  {G'' : LineGluing k P₀ P₁ P₀₁}

/-- The same maps, between the twists. -/
def Hom.twist (f : Hom G G') (d : ℤ) : Hom (G.twist d) (G'.twist d) where
  f₀ := f.f₀
  f₁ := f.f₁
  f₀₁ := f.f₀₁
  comm₀ := f.comm₀
  comm₁ b := by rw [twist_res₁_apply, twist_res₁_apply, map_smul, f.comm₁]

/-- The same maps, between the twists. -/
def Iso.twist (e : Iso G G') (d : ℤ) : Iso (G.twist d) (G'.twist d) where
  e₀ := e.e₀
  e₁ := e.e₁
  e₀₁ := e.e₀₁
  comm₀ := e.comm₀
  comm₁ b := by rw [twist_res₁_apply, twist_res₁_apply, map_smul, e.comm₁]

/-- The underlying morphism. -/
def Iso.toHom (e : Iso G G') : Hom G G' where
  f₀ := e.e₀
  f₁ := e.e₁
  f₀₁ := e.e₀₁
  comm₀ := e.comm₀
  comm₁ := e.comm₁

/-- The inverse isomorphism. -/
def Iso.symm (e : Iso G G') : Iso G' G where
  e₀ := e.e₀.symm
  e₁ := e.e₁.symm
  e₀₁ := e.e₀₁.symm
  comm₀ a := by
    rw [LinearEquiv.symm_apply_eq, e.comm₀, LinearEquiv.apply_symm_apply]
  comm₁ b := by
    rw [LinearEquiv.symm_apply_eq, e.comm₁, LinearEquiv.apply_symm_apply]

/-- Composition of isomorphisms. -/
def Iso.trans (e : Iso G G') (e' : Iso G' G'') : Iso G G'' where
  e₀ := e.e₀.trans e'.e₀
  e₁ := e.e₁.trans e'.e₁
  e₀₁ := e.e₀₁.trans e'.e₀₁
  comm₀ a := by
    rw [LinearEquiv.trans_apply, e.comm₀, e'.comm₀, LinearEquiv.trans_apply]
  comm₁ b := by
    rw [LinearEquiv.trans_apply, e.comm₁, e'.comm₁, LinearEquiv.trans_apply]

/-- Composition of morphisms. -/
def Hom.comp (g : Hom G' G'') (f : Hom G G') : Hom G G'' where
  f₀ := g.f₀ ∘ₗ f.f₀
  f₁ := g.f₁ ∘ₗ f.f₁
  f₀₁ := g.f₀₁ ∘ₗ f.f₀₁
  comm₀ a := by
    rw [LinearMap.comp_apply, f.comm₀, g.comm₀, LinearMap.comp_apply]
  comm₁ b := by
    rw [LinearMap.comp_apply, f.comm₁, g.comm₁, LinearMap.comp_apply]

theorem IsLocalizing.of_iso (e : Iso G G') (hG : G.IsLocalizing) : G'.IsLocalizing where
  exists_res₀ z := by
    obtain ⟨n, a, ha⟩ := hG.exists_res₀ (e.e₀₁.symm z)
    refine ⟨n, e.e₀ a, ?_⟩
    rw [← e.comm₀, ha, map_smul, LinearEquiv.apply_symm_apply]
  eq_zero₀ a ha := by
    obtain ⟨n, hn⟩ := hG.eq_zero₀ (e.e₀.symm a) (by
      apply e.e₀₁.injective
      rw [e.comm₀, LinearEquiv.apply_symm_apply, ha, map_zero])
    refine ⟨n, ?_⟩
    apply e.e₀.symm.injective
    rw [map_smul, hn, map_zero]
  exists_res₁ z := by
    obtain ⟨n, b, hb⟩ := hG.exists_res₁ (e.e₀₁.symm z)
    refine ⟨n, e.e₁ b, ?_⟩
    rw [← e.comm₁, hb, map_smul, LinearEquiv.apply_symm_apply]
  eq_zero₁ b hb := by
    obtain ⟨n, hn⟩ := hG.eq_zero₁ (e.e₁.symm b) (by
      apply e.e₀₁.injective
      rw [e.comm₁, LinearEquiv.apply_symm_apply, hb, map_zero])
    refine ⟨n, ?_⟩
    apply e.e₁.symm.injective
    rw [map_smul, hn, map_zero]

theorem prod_twist (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁) (d : ℤ) :
    (G.prod G').twist d = (G.twist d).prod (G'.twist d) := by
  ext x <;> rfl

end Hom

section Sections

variable {k : Type*} [CommRing k]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
  [Module k M₀] [IsScalarTower k k[X] M₀] [Module k M₁] [IsScalarTower k k[X] M₁]
  [Module k M₀₁] [IsScalarTower k k[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]
  [Module k N₀] [IsScalarTower k k[X] N₀] [Module k N₁] [IsScalarTower k k[X] N₁]
  [Module k N₀₁] [IsScalarTower k k[T;T⁻¹] N₀₁]
variable {P₀ P₁ P₀₁ : Type*} [AddCommGroup P₀] [Module k[X] P₀]
  [AddCommGroup P₁] [Module k[X] P₁] [AddCommGroup P₀₁] [Module k[T;T⁻¹] P₀₁]
  [Module k P₀] [IsScalarTower k k[X] P₀] [Module k P₁] [IsScalarTower k k[X] P₁]
  [Module k P₀₁] [IsScalarTower k k[T;T⁻¹] P₀₁]
variable {G : LineGluing k M₀ M₁ M₀₁} {G' : LineGluing k N₀ N₁ N₀₁}
  {G'' : LineGluing k P₀ P₁ P₀₁}

/-- The map on global sections. -/
def Hom.mapSections (f : Hom G G') : G.sections →ₗ[k] G'.sections :=
  LinearMap.restrict ((f.f₀.restrictScalars k).prodMap (f.f₁.restrictScalars k)) (fun x hx => by
    rw [mem_sections] at hx ⊢
    change G'.res₀ (f.f₀ x.1) = G'.res₁ (f.f₁ x.2)
    rw [← f.comm₀, ← f.comm₁, hx])

theorem Hom.mapSections_coe (f : Hom G G') (s : G.sections) :
    (f.mapSections s : N₀ × N₁) = (f.f₀ s.1.1, f.f₁ s.1.2) := rfl

theorem Hom.mapSections_injective (f : Hom G G') (h₀ : Function.Injective f.f₀)
    (h₁ : Function.Injective f.f₁) : Function.Injective f.mapSections := by
  intro s s' h
  have h' := congrArg Subtype.val h
  rw [f.mapSections_coe, f.mapSections_coe, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (h₀ h'.1) (h₁ h'.2))

/-- **Global sections are left exact.** -/
theorem Hom.exact_mapSections (i : Hom G G') (p : Hom G' G'')
    (hi : Function.Injective i.f₀₁) (h₀ : Function.Exact i.f₀ p.f₀)
    (h₁ : Function.Exact i.f₁ p.f₁) : Function.Exact i.mapSections p.mapSections := by
  intro s
  constructor
  · intro hs
    have hs' := congrArg Subtype.val hs
    rw [p.mapSections_coe] at hs'
    obtain ⟨a₀, ha₀⟩ := (h₀ s.1.1).1 (congrArg Prod.fst hs')
    obtain ⟨a₁, ha₁⟩ := (h₁ s.1.2).1 (congrArg Prod.snd hs')
    have hmem : (a₀, a₁) ∈ G.sections := by
      rw [mem_sections]
      apply hi
      rw [i.comm₀, i.comm₁, ha₀, ha₁]
      exact (G'.mem_sections _).1 s.2
    exact ⟨⟨(a₀, a₁), hmem⟩, Subtype.ext (Prod.ext ha₀ ha₁)⟩
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    rw [p.mapSections_coe, i.mapSections_coe]
    exact Prod.ext ((h₀ _).2 ⟨_, rfl⟩) ((h₁ _).2 ⟨_, rfl⟩)

/-- Isomorphic sheaves have isomorphic global sections. -/
def Iso.sections (e : Iso G G') : G.sections ≃ₗ[k] G'.sections :=
  sectionsCongr (e.e₀.restrictScalars k) (e.e₁.restrictScalars k) (e.e₀₁.restrictScalars k)
    e.comm₀ e.comm₁

/-- Isomorphic sheaves have isomorphic first cohomology. -/
def Iso.H1 (e : Iso G G') : G.H1 ≃ₗ[k] G'.H1 :=
  H1Congr (e.e₀.restrictScalars k) (e.e₁.restrictScalars k) (e.e₀₁.restrictScalars k)
    e.comm₀ e.comm₁

end Sections

section SectionsField

variable {k : Type*} [Field k]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
  [Module k M₀] [IsScalarTower k k[X] M₀] [Module k M₁] [IsScalarTower k k[X] M₁]
  [Module k M₀₁] [IsScalarTower k k[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]
  [Module k N₀] [IsScalarTower k k[X] N₀] [Module k N₁] [IsScalarTower k k[X] N₁]
  [Module k N₀₁] [IsScalarTower k k[T;T⁻¹] N₀₁]
variable {P₀ P₁ P₀₁ : Type*} [AddCommGroup P₀] [Module k[X] P₀]
  [AddCommGroup P₁] [Module k[X] P₁] [AddCommGroup P₀₁] [Module k[T;T⁻¹] P₀₁]
  [Module k P₀] [IsScalarTower k k[X] P₀] [Module k P₁] [IsScalarTower k k[X] P₁]
  [Module k P₀₁] [IsScalarTower k k[T;T⁻¹] P₀₁]
variable {G : LineGluing k M₀ M₁ M₀₁} {G' : LineGluing k N₀ N₁ N₀₁}
  {G'' : LineGluing k P₀ P₁ P₀₁}

/-- In `0 → G → G' → G''`, the sections of the middle term are finite-dimensional if those of
the two ends are. -/
theorem Hom.finite_sections (i : Hom G G') (p : Hom G' G'')
    (hi : Function.Injective i.f₀₁) (h₀ : Function.Exact i.f₀ p.f₀)
    (h₁ : Function.Exact i.f₁ p.f₁) [Module.Finite k G.sections]
    [Module.Finite k G''.sections] : Module.Finite k G'.sections := by
  have hex := LinearMap.exact_iff.1 (i.exact_mapSections p hi h₀ h₁)
  have : Module.Finite k (LinearMap.ker p.mapSections) := by
    rw [hex]
    infer_instance
  have : Module.Finite k (G'.sections ⧸ LinearMap.ker p.mapSections) :=
    Module.Finite.equiv p.mapSections.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker p.mapSections)

/-- `h⁰(G') ≤ h⁰(G) + h⁰(G'')` for `0 → G → G' → G''` exact on the charts. -/
theorem Hom.finrank_sections_le (i : Hom G G') (p : Hom G' G'')
    (hi : Function.Injective i.f₀₁) (h₀ : Function.Exact i.f₀ p.f₀)
    (h₁ : Function.Exact i.f₁ p.f₁) [Module.Finite k G.sections]
    [Module.Finite k G''.sections] :
    finrank k G'.sections ≤ finrank k G.sections + finrank k G''.sections := by
  have := i.finite_sections p hi h₀ h₁
  have hex := LinearMap.exact_iff.1 (i.exact_mapSections p hi h₀ h₁)
  rw [← LinearMap.finrank_range_add_finrank_ker p.mapSections, hex, add_comm]
  exact Nat.add_le_add (LinearMap.finrank_range_le _) (Submodule.finrank_le _)

end SectionsField

/-! ### Constant sheaves and the pencil `a - l b` -/

section Tensor

variable {k : Type*} [CommRing k] {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A ring homomorphism compatible with the structure maps, as a `k`-linear map. -/
def ringHomLinear (σ : A →+* B) (hσ : ∀ c : k, σ (algebraMap k A c) = algebraMap k B c) :
    A →ₗ[k] B where
  toFun := σ
  map_add' := map_add σ
  map_smul' c x := by
    rw [Algebra.smul_def, map_mul, hσ, RingHom.id_apply, Algebra.smul_def]

variable (V) in
/-- Extension of scalars `A ⊗ V → B ⊗ V` along `σ : A → B`, as a `σ`-semilinear map. -/
def tensorRes (σ : A →+* B) (hσ : ∀ c : k, σ (algebraMap k A c) = algebraMap k B c) :
    A ⊗[k] V →ₛₗ[σ] B ⊗[k] V where
  toFun := LinearMap.rTensor V (ringHomLinear σ hσ)
  map_add' := map_add _
  map_smul' r x := by
    induction x with
    | tmul p v =>
      rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul']
      congr 1
      exact map_mul σ r p
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

@[simp] theorem tensorRes_tmul (σ : A →+* B)
    (hσ : ∀ c : k, σ (algebraMap k A c) = algebraMap k B c) (p : A) (v : V) :
    tensorRes V σ hσ (p ⊗ₜ[k] v) = σ p ⊗ₜ[k] v := rfl

variable (A) in
/-- The map `a - u b : A ⊗ V → A ⊗ W`, for `a, b : V → W` and `u ∈ A`. On the chart `l` of the
line it is `a - l b` (`A = k[l]`, `u = l`); on the chart at `∞` it is `b - l' a`. -/
def pencilMap (u : A) (a b : V →ₗ[k] W) : A ⊗[k] V →ₗ[A] A ⊗[k] W :=
  a.baseChange A - u • b.baseChange A

@[simp] theorem pencilMap_tmul (u : A) (a b : V →ₗ[k] W) (p : A) (v : V) :
    pencilMap A u a b (p ⊗ₜ[k] v) = p ⊗ₜ[k] a v - (u * p) ⊗ₜ[k] b v := by
  rw [pencilMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]

theorem tensorRes_pencilMap (σ : A →+* B)
    (hσ : ∀ c : k, σ (algebraMap k A c) = algebraMap k B c) (u : A) (a b : V →ₗ[k] W)
    (x : A ⊗[k] V) :
    tensorRes W σ hσ (pencilMap A u a b x) = pencilMap B (σ u) a b (tensorRes V σ hσ x) := by
  induction x with
  | tmul p v =>
    rw [pencilMap_tmul, map_sub, tensorRes_tmul, tensorRes_tmul, tensorRes_tmul,
      pencilMap_tmul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `a - u b = -u (b - u⁻¹ a)`: over the overlap the two charts have the same kernel. -/
theorem pencilMap_swap {u v : A} (huv : u * v = 1) (a b : V →ₗ[k] W) :
    pencilMap A u a b = -(u • pencilMap A v b a) := by
  rw [pencilMap, pencilMap, smul_sub, smul_smul, huv, one_smul, neg_sub]

theorem ker_pencilMap_swap {u v : A} (huv : u * v = 1) (a b : V →ₗ[k] W) :
    LinearMap.ker (pencilMap A v b a) = LinearMap.ker (pencilMap A u a b) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, pencilMap_swap huv, LinearMap.neg_apply,
    LinearMap.smul_apply, neg_eq_zero]
  constructor
  · intro h
    rw [h, smul_zero]
  · intro h
    have h2 := congrArg (fun z => v • z) h
    simpa only [smul_smul, mul_comm v u, huv, one_smul, smul_zero] using h2

variable (k V) in
/-- The constant sheaf `V ⊗ 𝒪` on the line. -/
def const : LineGluing k (k[X] ⊗[k] V) (k[X] ⊗[k] V) (k[T;T⁻¹] ⊗[k] V) where
  res₀ := tensorRes V (chartZero k) chartZero_algebraMap
  res₁ := tensorRes V (chartInf k) chartInf_algebraMap

@[simp] theorem const_res₀_tmul (p : k[X]) (v : V) :
    (const k V).res₀ (p ⊗ₜ[k] v) = chartZero k p ⊗ₜ[k] v := rfl

@[simp] theorem const_res₁_tmul (p : k[X]) (v : V) :
    (const k V).res₁ (p ⊗ₜ[k] v) = chartInf k p ⊗ₜ[k] v := rfl

theorem T_one_mul_T_neg_one : (T 1 * T (-1) : k[T;T⁻¹]) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

/-- **The kernel of `a - l b : V ⊗ 𝒪 → W ⊗ 𝒪(1)`**, by charts: `ker(a - l b)` on the chart `l`,
`ker(b - l' a)` on the chart `l' = 1/l`, `ker(a - T b)` on the overlap, and the restrictions of
the constant sheaf `V ⊗ 𝒪`. -/
def kerGluing (a b : V →ₗ[k] W) :
    LineGluing k (LinearMap.ker (pencilMap k[X] Polynomial.X a b))
      (LinearMap.ker (pencilMap k[X] Polynomial.X b a))
      (LinearMap.ker (pencilMap k[T;T⁻¹] (T 1) a b)) where
  res₀ := ((const k V).res₀.domRestrict _).codRestrict _ (fun x => by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ← chartZero_X]
    change pencilMap _ _ a b (tensorRes V (chartZero k) chartZero_algebraMap x.1) = 0
    rw [← tensorRes_pencilMap, LinearMap.mem_ker.1 x.2, map_zero])
  res₁ := ((const k V).res₁.domRestrict _).codRestrict _ (fun x => by
    rw [← ker_pencilMap_swap T_one_mul_T_neg_one, LinearMap.mem_ker,
      LinearMap.domRestrict_apply, ← chartInf_X]
    change pencilMap _ _ b a (tensorRes V (chartInf k) chartInf_algebraMap x.1) = 0
    rw [← tensorRes_pencilMap, LinearMap.mem_ker.1 x.2, map_zero])

theorem kerGluing_res₀_coe (a b : V →ₗ[k] W)
    (x : LinearMap.ker (pencilMap k[X] Polynomial.X a b)) :
    ((kerGluing a b).res₀ x : k[T;T⁻¹] ⊗[k] V) = (const k V).res₀ x.1 := rfl

theorem kerGluing_res₁_coe (a b : V →ₗ[k] W)
    (x : LinearMap.ker (pencilMap k[X] Polynomial.X b a)) :
    ((kerGluing a b).res₁ x : k[T;T⁻¹] ⊗[k] V) = (const k V).res₁ x.1 := rfl

/-- The inclusion of the kernel in the constant sheaf. -/
def kerGluingι (a b : V →ₗ[k] W) : Hom (kerGluing a b) (const k V) where
  f₀ := Submodule.subtype _
  f₁ := Submodule.subtype _
  f₀₁ := Submodule.subtype _
  comm₀ _ := rfl
  comm₁ _ := rfl

/-- If `W = 0` the kernel is the constant sheaf. -/
def kerGluingIsoConst [Subsingleton W] (a b : V →ₗ[k] W) : Iso (kerGluing a b) (const k V) where
  e₀ := LinearEquiv.ofTop _ (LinearMap.ker_eq_top.2 (Subsingleton.elim _ _))
  e₁ := LinearEquiv.ofTop _ (LinearMap.ker_eq_top.2 (Subsingleton.elim _ _))
  e₀₁ := LinearEquiv.ofTop _ (LinearMap.ker_eq_top.2 (Subsingleton.elim _ _))
  comm₀ _ := rfl
  comm₁ _ := rfl

end Tensor

/-! ### Rank two: the constant sheaf and the kernel of two independent functionals -/

section Basis

variable {k : Type*} [CommRing k] {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable (A) in
/-- `A² ≅ A ⊗ V` in a basis of `V`: `(p, r) ↦ p ⊗ e₀ + r ⊗ e₁`. -/
def constEquiv (bV : Basis (Fin 2) k V) : (A × A) ≃ₗ[A] A ⊗[k] V :=
  ((Algebra.TensorProduct.basis A bV).equivFun.trans (LinearEquiv.piFinTwo A fun _ => A)).symm

theorem constEquiv_apply (bV : Basis (Fin 2) k V) (x : A × A) :
    constEquiv A bV x = x.1 ⊗ₜ[k] bV 0 + x.2 ⊗ₜ[k] bV 1 := by
  rw [constEquiv, LinearEquiv.symm_trans_apply, Basis.equivFun_symm_apply, Fin.sum_univ_two,
    Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply, smul_tmul',
    smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rfl

/-- The constant sheaf on a plane is `𝒪 ⊕ 𝒪`. -/
def constIso (bV : Basis (Fin 2) k V) : Iso ((unit k).prod (unit k)) (const k V) where
  e₀ := constEquiv k[X] bV
  e₁ := constEquiv k[X] bV
  e₀₁ := constEquiv k[T;T⁻¹] bV
  comm₀ x := by
    rw [constEquiv_apply, constEquiv_apply, map_add, const_res₀_tmul, const_res₀_tmul]
    rfl
  comm₁ x := by
    rw [constEquiv_apply, constEquiv_apply, map_add, const_res₁_tmul, const_res₁_tmul]
    rfl

variable (A) in
/-- The generator `u ⊗ e₀ + 1 ⊗ e₁` of `ker(a - u b)`, when `a = (1, 0)` and `b = (0, 1)` in the
basis `e₀, e₁`. -/
def kerGen (u : A) (bV : Basis (Fin 2) k V) : A ⊗[k] V := u ⊗ₜ[k] bV 0 + 1 ⊗ₜ[k] bV 1

section

variable (u : A) (bV : Basis (Fin 2) k V) (bW : Basis (Fin 1) k W) {a b : V →ₗ[k] W}
  (ha₀ : a (bV 0) = bW 0) (hb₀ : b (bV 0) = 0) (ha₁ : a (bV 1) = 0) (hb₁ : b (bV 1) = bW 0)

include ha₀ hb₀ ha₁ hb₁ in
theorem pencilMap_kerGen : pencilMap A u a b (kerGen A u bV) = 0 := by
  rw [kerGen, map_add, pencilMap_tmul, pencilMap_tmul, ha₀, hb₀, ha₁, hb₁, tmul_zero, tmul_zero,
    sub_zero, zero_sub, mul_one, add_neg_cancel]

theorem smul_kerGen_injective : Function.Injective fun r : A => r • kerGen A u bV := by
  intro r r' h
  have h2 := congrArg (fun z => (Algebra.TensorProduct.basis A bV).repr z 1) h
  simpa [kerGen, smul_tmul', Algebra.TensorProduct.basis_repr_tmul] using h2

include ha₀ hb₀ ha₁ hb₁ in
theorem exists_smul_kerGen {x : A ⊗[k] V} (hx : pencilMap A u a b x = 0) :
    ∃ r : A, r • kerGen A u bV = x := by
  obtain ⟨y, rfl⟩ := (constEquiv A bV).surjective x
  rw [constEquiv_apply, map_add, pencilMap_tmul, pencilMap_tmul, ha₀, hb₀, ha₁, hb₁, tmul_zero,
    tmul_zero, sub_zero, zero_sub, ← sub_eq_add_neg, ← sub_tmul] at hx
  have h2 := congrArg (fun z => (Algebra.TensorProduct.basis A bW).repr z 0) hx
  have h3 : y.1 = u * y.2 := by
    simpa [Algebra.TensorProduct.basis_repr_tmul, sub_eq_zero] using h2
  refine ⟨y.2, ?_⟩
  rw [constEquiv_apply, kerGen, smul_add, smul_tmul', smul_tmul', h3, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]

include ha₀ hb₀ ha₁ hb₁ in
/-- `ker(a - u b)` is free of rank one, on `u ⊗ e₀ + 1 ⊗ e₁`. -/
def kerEquiv : A ≃ₗ[A] LinearMap.ker (pencilMap A u a b) :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton A _ (kerGen A u bV)).codRestrict _ (fun r => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, map_smul,
        pencilMap_kerGen u bV bW ha₀ hb₀ ha₁ hb₁, smul_zero]))
    ⟨fun r r' h => smul_kerGen_injective u bV (congrArg Subtype.val h), fun x => by
      obtain ⟨r, hr⟩ := exists_smul_kerGen u bV bW ha₀ hb₀ ha₁ hb₁ (LinearMap.mem_ker.1 x.2)
      exact ⟨r, Subtype.ext hr⟩⟩

theorem kerEquiv_coe (r : A) :
    (kerEquiv u bV bW ha₀ hb₀ ha₁ hb₁ r : A ⊗[k] V) = r • kerGen A u bV := rfl

include ha₀ hb₀ in
/-- `a - u b` is onto. -/
theorem pencilMap_surjective : Function.Surjective (pencilMap A u a b) := by
  intro z
  obtain ⟨c, rfl⟩ := (Algebra.TensorProduct.basis A bW).repr.symm.surjective z
  refine ⟨(c 0) ⊗ₜ[k] bV 0, ?_⟩
  rw [pencilMap_tmul, ha₀, hb₀, tmul_zero, sub_zero]
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Algebra.TensorProduct.basis_apply,
    smul_tmul']

end

end Basis

section Field

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- Two functionals `a, b` on a plane, with values in a line, such that every `a - l b` and `b`
are onto (that is, linearly independent), are the coordinates of a basis. -/
theorem exists_dual_bases (hV : finrank k V = 2) (hW : finrank k W = 1) (a b : V →ₗ[k] W)
    (ha : ∀ l : k, Function.Surjective (a - l • b)) (hb : Function.Surjective b) :
    ∃ (bV : Basis (Fin 2) k V) (bW : Basis (Fin 1) k W), a (bV 0) = bW 0 ∧ b (bV 0) = 0 ∧
      a (bV 1) = 0 ∧ b (bV 1) = bW 0 := by
  have : Module.Finite k W := Module.finite_of_finrank_eq_succ hW
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hspan := (finrank_eq_one_iff_of_nonzero' w hw).1 hW
  obtain ⟨v, hv⟩ := hb w
  obtain ⟨c, hc⟩ := hspan (a v)
  obtain ⟨u, hu⟩ := ha c w
  obtain ⟨s, hs⟩ := hspan (b u)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, ← hs, sub_eq_iff_eq_add] at hu
  have ha₀ : a (u - s • v) = w := by
    rw [map_sub, map_smul, hu, ← hc, smul_smul, smul_smul, mul_comm, add_sub_cancel_right]
  have hb₀ : b (u - s • v) = 0 := by
    rw [map_sub, map_smul, hv, hs, sub_self]
  have ha₁ : a (v - c • (u - s • v)) = 0 := by
    rw [map_sub, map_smul, ha₀, hc, sub_self]
  have hb₁ : b (v - c • (u - s • v)) = w := by
    rw [map_sub, map_smul, hb₀, smul_zero, sub_zero, hv]
  have hli : LinearIndependent k ![u - s • v, v - c • (u - s • v)] := by
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have h1 := congrArg a hxy
    have h2 := congrArg b hxy
    rw [map_add, map_smul, map_smul, ha₀, ha₁, smul_zero, add_zero, map_zero] at h1
    rw [map_add, map_smul, map_smul, hb₀, hb₁, smul_zero, zero_add, map_zero] at h2
    exact ⟨(smul_eq_zero.1 h1).resolve_right hw, (smul_eq_zero.1 h2).resolve_right hw⟩
  have hliW : LinearIndependent k fun _ : Fin 1 => w :=
    (linearIndependent_unique_iff (v := fun _ : Fin 1 => w)).2 hw
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by rw [hV, Fintype.card_fin]),
    basisOfLinearIndependentOfCardEqFinrank hliW (by rw [hW, Fintype.card_fin]), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨ha₀, hb₀, ha₁, hb₁⟩

/-- **The kernel of `a - l b : V ⊗ 𝒪 → W ⊗ 𝒪(1)` for two independent functionals on a plane is
`𝒪(-1)`**, in a basis of `V` in which `a = (1, 0)` and `b = (0, 1)`. -/
def kerGluingIso (bV : Basis (Fin 2) k V) (bW : Basis (Fin 1) k W) {a b : V →ₗ[k] W}
    (ha₀ : a (bV 0) = bW 0) (hb₀ : b (bV 0) = 0) (ha₁ : a (bV 1) = 0) (hb₁ : b (bV 1) = bW 0) :
    Iso (O k (-1)) (kerGluing a b) where
  e₀ := kerEquiv (A := k[X]) Polynomial.X bV bW ha₀ hb₀ ha₁ hb₁
  e₁ := kerEquiv (A := k[X]) (a := b) (b := a) Polynomial.X
    (bV.reindex (Equiv.swap (0 : Fin 2) 1)) bW
    (by rw [Basis.reindex_apply]; exact hb₁) (by rw [Basis.reindex_apply]; exact ha₁)
    (by rw [Basis.reindex_apply]; exact hb₀) (by rw [Basis.reindex_apply]; exact ha₀)
  e₀₁ := kerEquiv (A := k[T;T⁻¹]) (T 1) bV bW ha₀ hb₀ ha₁ hb₁
  comm₀ r := by
    apply Subtype.ext
    rw [kerGluing_res₀_coe, kerEquiv_coe, kerEquiv_coe, map_smulₛₗ, kerGen, kerGen, map_add,
      const_res₀_tmul, const_res₀_tmul, chartZero_X, map_one (chartZero k)]
    rfl
  comm₁ r := by
    apply Subtype.ext
    rw [kerGluing_res₁_coe, kerEquiv_coe, kerEquiv_coe, map_smulₛₗ, kerGen, kerGen, map_add,
      const_res₁_tmul, const_res₁_tmul, chartInf_X, map_one (chartInf k), Basis.reindex_apply,
      Basis.reindex_apply]
    change ((T (-1) : k[T;T⁻¹]) * chartInf k r) • _ = _
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, smul_add,
      smul_tmul', smul_eq_mul, mul_one]
    rw [mul_right_comm, ← T_add, neg_add_cancel, T_zero, one_mul, mul_comm, add_comm]

/-- `h⁰` of the twists of the kernel of two independent functionals on a plane: that of
`𝒪(d - 1)`. -/
theorem finrank_sections_kerGluing (hV : finrank k V = 2) (hW : finrank k W = 1)
    (a b : V →ₗ[k] W) (ha : ∀ l : k, Function.Surjective (a - l • b))
    (hb : Function.Surjective b) (d : ℤ) :
    finrank k ((kerGluing a b).twist d).sections = d.toNat := by
  obtain ⟨bV, bW, ha₀, hb₀, ha₁, hb₁⟩ := exists_dual_bases hV hW a b ha hb
  rw [← ((kerGluingIso bV bW ha₀ hb₀ ha₁ hb₁).twist d).sections.finrank_eq, twist_twist,
    finrank_sections_O]
  congr 1
  ring

/-- `h¹` of the twists of the kernel of two independent functionals on a plane: that of
`𝒪(d - 1)`. -/
theorem finrank_H1_kerGluing (hV : finrank k V = 2) (hW : finrank k W = 1)
    (a b : V →ₗ[k] W) (ha : ∀ l : k, Function.Surjective (a - l • b))
    (hb : Function.Surjective b) (d : ℤ) :
    finrank k ((kerGluing a b).twist d).H1 = (-d).toNat := by
  obtain ⟨bV, bW, ha₀, hb₀, ha₁, hb₁⟩ := exists_dual_bases hV hW a b ha hb
  rw [← ((kerGluingIso bV bW ha₀ hb₀ ha₁ hb₁).twist d).H1.finrank_eq, twist_twist,
    finrank_H1_O]
  congr 1
  ring

/-- The kernel of two independent functionals on a plane is a quasi-coherent sheaf, its three
modules are free of rank one, and `a - l b`, `b - l' a` are onto on the charts. -/
theorem kerGluing_isLocalizing (hV : finrank k V = 2) (hW : finrank k W = 1)
    (a b : V →ₗ[k] W) (ha : ∀ l : k, Function.Surjective (a - l • b))
    (hb : Function.Surjective b) :
    (kerGluing a b).IsLocalizing ∧
      Nonempty (k[X] ≃ₗ[k[X]] LinearMap.ker (pencilMap k[X] Polynomial.X a b)) ∧
      Nonempty (k[X] ≃ₗ[k[X]] LinearMap.ker (pencilMap k[X] Polynomial.X b a)) ∧
      Function.Surjective (pencilMap k[X] Polynomial.X a b) ∧
      Function.Surjective (pencilMap k[X] Polynomial.X b a) := by
  obtain ⟨bV, bW, ha₀, hb₀, ha₁, hb₁⟩ := exists_dual_bases hV hW a b ha hb
  have e := kerGluingIso bV bW ha₀ hb₀ ha₁ hb₁
  refine ⟨IsLocalizing.of_iso e (unit_isLocalizing.twist (-1)), ⟨e.e₀⟩, ⟨e.e₁⟩,
    pencilMap_surjective _ bV bW ha₀ hb₀, ?_⟩
  exact pencilMap_surjective (a := b) (b := a) _ (bV.reindex (Equiv.swap (0 : Fin 2) 1)) bW
    (by rw [Basis.reindex_apply]; exact hb₁) (by rw [Basis.reindex_apply]; exact ha₁)

/-- `h⁰` of the twists of the constant sheaf on a plane: twice that of `𝒪(d)`. -/
theorem finrank_sections_const (hV : finrank k V = 2) (d : ℤ) :
    finrank k ((const k V).twist d).sections = 2 * (d + 1).toNat := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have bV : Basis (Fin 2) k V := Module.finBasisOfFinrankEq k V hV
  rw [← ((constIso bV).twist d).sections.finrank_eq, prod_twist,
    (sectionsProd _ _).finrank_eq, Module.finrank_prod, finrank_sections_O, two_mul]

/-- `h¹` of the twists of the constant sheaf on a plane: twice that of `𝒪(d)`. -/
theorem finrank_H1_const (hV : finrank k V = 2) (d : ℤ) :
    finrank k ((const k V).twist d).H1 = 2 * (-d - 1).toNat := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have bV : Basis (Fin 2) k V := Module.finBasisOfFinrankEq k V hV
  rw [← ((constIso bV).twist d).H1.finrank_eq, prod_twist,
    (H1Prod _ _).finrank_eq, Module.finrank_prod, finrank_H1_O, two_mul]

/-- If `W = 0`, the kernel of `a - l b` is the constant sheaf: `h⁰` of its twists. -/
theorem finrank_sections_kerGluing_of_subsingleton [Subsingleton W] (hV : finrank k V = 2)
    (a b : V →ₗ[k] W) (d : ℤ) :
    finrank k ((kerGluing a b).twist d).sections = 2 * (d + 1).toNat := by
  rw [((kerGluingIsoConst a b).twist d).sections.finrank_eq, finrank_sections_const hV]

/-- If `W = 0`, the kernel of `a - l b` is the constant sheaf: `h¹` of its twists. -/
theorem finrank_H1_kerGluing_of_subsingleton [Subsingleton W] (hV : finrank k V = 2)
    (a b : V →ₗ[k] W) (d : ℤ) :
    finrank k ((kerGluing a b).twist d).H1 = 2 * (-d - 1).toNat := by
  rw [((kerGluingIsoConst a b).twist d).H1.finrank_eq, finrank_H1_const hV]


/-! ### The two isomorphism types of C2, through `h⁰` of the twists -/

section C2

variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
  [Module k M₀] [IsScalarTower k k[X] M₀] [Module k M₁] [IsScalarTower k k[X] M₁]
  [Module k M₀₁] [IsScalarTower k k[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]
  [Module k N₀] [IsScalarTower k k[X] N₀] [Module k N₁] [IsScalarTower k k[X] N₁]
  [Module k N₀₁] [IsScalarTower k k[T;T⁻¹] N₀₁]

/-- **C2, off the curve, numerically.** A sheaf isomorphic to the constant sheaf on a plane has
`h⁰(G(d)) = 2 (d + 1)`; in particular `h⁰(G(-1)) = 0`. -/
theorem finrank_sections_twist_of_iso_const {G : LineGluing k M₀ M₁ M₀₁}
    (e : Iso (const k V) G) (hV : finrank k V = 2) (d : ℤ) :
    finrank k (G.twist d).sections = 2 * (d + 1).toNat := by
  rw [← (e.twist d).sections.finrank_eq, finrank_sections_const hV]

/-- **C2, on the curve, numerically.** `0 → L → G → K → 0` with `L ≅ 𝒪(1)` and `K` the kernel
of `a - l b : V ⊗ 𝒪 → W ⊗ 𝒪(1)` for two independent functionals on a plane (`K ≅ 𝒪(-1)`). Then
`h⁰(G(d)) = d + 2` for `d ≤ 0`; in particular `h⁰(G(-1)) = 1`. Only exactness on the left and in
the middle is used. -/
theorem finrank_sections_twist_of_exact {G : LineGluing k M₀ M₁ M₀₁}
    {L : LineGluing k N₀ N₁ N₀₁} (eL : Iso (O k 1) L) {a b : V →ₗ[k] W} (i : Hom L G)
    (p : Hom G (kerGluing a b)) (hi₀ : Function.Injective i.f₀) (hi₁ : Function.Injective i.f₁)
    (hi₀₁ : Function.Injective i.f₀₁) (h₀ : Function.Exact i.f₀ p.f₀)
    (h₁ : Function.Exact i.f₁ p.f₁) (hV : finrank k V = 2) (hW : finrank k W = 1)
    (ha : ∀ l : k, Function.Surjective (a - l • b)) (hb : Function.Surjective b) {d : ℤ}
    (hd : d ≤ 0) : finrank k (G.twist d).sections = (d + 2).toNat := by
  obtain ⟨bV, bW, ha₀, hb₀, ha₁, hb₁⟩ := exists_dual_bases hV hW a b ha hb
  have hO : ∀ e : ℤ, Module.Finite k ((O k e).twist d).sections := fun e => by
    rw [twist_twist]
    infer_instance
  have hLfin : Module.Finite k (L.twist d).sections :=
    Module.Finite.equiv (eL.twist d).sections
  have hKfin : Module.Finite k ((kerGluing a b).twist d).sections :=
    Module.Finite.equiv ((kerGluingIso bV bW ha₀ hb₀ ha₁ hb₁).twist d).sections
  have hL : finrank k (L.twist d).sections = (1 + d + 1).toNat := by
    rw [← (eL.twist d).sections.finrank_eq, twist_twist, finrank_sections_O]
  have hK := finrank_sections_kerGluing hV hW a b ha hb d
  have hle := (i.twist d).finrank_sections_le (p.twist d) hi₀₁ h₀ h₁
  have := (i.twist d).finite_sections (p.twist d) hi₀₁ h₀ h₁
  have hge := LinearMap.finrank_le_finrank_of_injective
    ((i.twist d).mapSections_injective hi₀ hi₁)
  rw [hL] at hle hge
  rw [hK] at hle
  lia

end C2

end Field

end LineGluing

end AbelianPetri.Spectral
