/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.FibreLineOff

/-!
# The curve through `H¹` on the lines `{x} × ℙ¹` (H4, step 7): the criterion in `H¹` form

For a `ℂ`-point `x` of `X`, `FibreLine.fibreGluing φ q x hx hQ h h'` is the restriction of the
family of kernels of `φ - l q` to the line `{x} × ℙ¹`, by charts. The criterion is
`x ∈ C ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0`.

## Proved

* `LineGluing.subsingleton_H1_const_twist`, `LineGluing.finrank_H1_const_twist_of_le`:
  `H¹(V ⊗ 𝒪(d)) = 0` for `d ≥ -1`, for any vector space `V` over a field.
* `LineGluing.Hom.mapH1`, `LineGluing.Hom.mapH1_surjective`, `LineGluing.Hom.nontrivial_H1`:
  `H¹` is right exact on two charts (a morphism onto on the overlap is onto on `H¹`).
* (off the curve) `subsingleton_H1_fibreGluing_twist`, `finrank_H1_fibreGluing_twist`: if `Q`
  vanishes on an open neighbourhood of `x`, `H¹(F|_{x × ℙ¹}(d)) = 0` for every `d ≥ -1`; no
  hypothesis on `dim E(x)`.
* (on the curve, conditionally) `nontrivial_H1_fibreGluing_twist_of_hom`: if there is a
  morphism by charts `fibreGluing → kerGluing a b`, onto on the overlap, with `a, b : V → W`,
  `dim V = 2`, `dim W = 1`, `a - l b` and `b` onto, then `H¹(F|_{x × ℙ¹}(-1)) ≠ 0`
  (it surjects onto `H¹(kerGluing a b (-1)) = H¹(𝒪(-2))`, of dimension one).
* `nontrivial_H1_iff`: the criterion `P ⟺ Nontrivial H¹(F|_{x × ℙ¹}(-1))` for any proposition
  `P` ("`x ∈ C`") such that `¬ P` gives the neighbourhood and `P` gives the morphism.

## Not proved

* (M4) The morphism of the conditional statement for `a = fibreMap x φ`, `b = fibreMap x q`
  (the maps of fibres `E(x) → Q(x)`, defined here), its surjectivity on the overlap (right
  exactness of the pull-back of `0 → F → p^*E → p^*Q → 0` to the line), `dim Q(x) = 1` at the
  points of `C`, and the surjectivity of `a - l b` and of `b`.
* That `x^* Q = 0` gives an open neighbourhood of `x` on which `Q` vanishes.
* The criterion with `finrank ℂ H¹ ≠ 0`: on the curve this needs `H¹(F|_{x × ℙ¹}(-1))` finite
  dimensional, which is not proved; `Nontrivial` is what is proved (off the curve
  `finrank = 0` is proved).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AbelianPetri.Spectral

namespace LineGluing

open Polynomial LaurentPolynomial Module TensorProduct

section ConstH1

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- On a constant sheaf twisted by `𝒪(d)`, `d ≥ -1`, the Čech differential is onto. -/
theorem range_cech_const_twist {d : ℤ} (hd : -1 ≤ d) :
    LinearMap.range ((const k V).twist d).cech = ⊤ := by
  have hsub : Subsingleton (O k d).H1 := by
    rw [← Module.finrank_zero_iff (R := k), finrank_H1_O]
    lia
  rw [eq_top_iff]
  rintro z -
  induction z with
  | tmul p v =>
    have hp : p ∈ LinearMap.range (O k d).cech :=
      (Submodule.Quotient.mk_eq_zero _).1 (Subsingleton.elim _ _)
    obtain ⟨⟨a, b⟩, hab⟩ := hp
    refine ⟨(a ⊗ₜ[k] v, b ⊗ₜ[k] v), ?_⟩
    rw [cech_apply, twist_res₀, twist_res₁_apply, const_res₀_tmul, const_res₁_tmul, smul_tmul',
      ← sub_tmul]
    exact congrArg (· ⊗ₜ[k] v) hab
  | add z z' hz hz' => exact Submodule.add_mem _ hz hz'

/-- **`H¹(V ⊗ 𝒪(d)) = 0` for `d ≥ -1`**, for any vector space `V`. -/
theorem subsingleton_H1_const_twist {d : ℤ} (hd : -1 ≤ d) :
    Subsingleton ((const k V).twist d).H1 := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine (Submodule.Quotient.eq _).2 ?_
  rw [range_cech_const_twist hd]
  trivial

theorem finrank_H1_const_twist_of_le {d : ℤ} (hd : -1 ≤ d) :
    finrank k ((const k V).twist d).H1 = 0 :=
  have := subsingleton_H1_const_twist (k := k) (V := V) hd
  Module.finrank_zero_of_subsingleton

end ConstH1

section RightExact

variable {k : Type*} [CommRing k]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
  [Module k M₀] [IsScalarTower k k[X] M₀] [Module k M₁] [IsScalarTower k k[X] M₁]
  [Module k M₀₁] [IsScalarTower k k[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]
  [Module k N₀] [IsScalarTower k k[X] N₀] [Module k N₁] [IsScalarTower k k[X] N₁]
  [Module k N₀₁] [IsScalarTower k k[T;T⁻¹] N₀₁]
variable {G : LineGluing k M₀ M₁ M₀₁} {G' : LineGluing k N₀ N₁ N₀₁}

theorem Hom.cech_comm (f : Hom G G') (x : M₀ × M₁) :
    f.f₀₁ (G.cech x) = G'.cech (f.f₀ x.1, f.f₁ x.2) := by
  rw [cech_apply, cech_apply, map_sub, f.comm₀, f.comm₁]

/-- The map on first cohomology. -/
noncomputable def Hom.mapH1 (f : Hom G G') : G.H1 →ₗ[k] G'.H1 :=
  Submodule.mapQ _ _ (f.f₀₁.restrictScalars k) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨(f.f₀ x.1, f.f₁ x.2), (f.cech_comm x).symm⟩)

/-- **`H¹` is right exact on two charts**: a morphism that is onto on the overlap is onto on
`H¹`. -/
theorem Hom.mapH1_surjective (f : Hom G G') (h : Function.Surjective f.f₀₁) :
    Function.Surjective f.mapH1 := by
  intro z
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨w, rfl⟩ := h y
  exact ⟨Submodule.Quotient.mk w, rfl⟩

theorem Hom.nontrivial_H1 (f : Hom G G') (h : Function.Surjective f.f₀₁)
    [Nontrivial G'.H1] : Nontrivial G.H1 :=
  (f.mapH1_surjective h).nontrivial

end RightExact

end LineGluing

namespace FibreLine

open PencilFamily PencilChart LaurentPolynomial Scheme.Modules Module

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _)

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
/-- The map of fibres `E(x) → Q(x)` of a morphism of sheaves. -/
noncomputable def fibreMap (u : E ⟶ Q) : fibreAt x E →ₗ[ℂ] fibreAt x Q :=
  gammaMap ((Scheme.Modules.pullback x).map u)

section Off

variable (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
  (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q))

include hxU hU in
/-- **`H¹(F|_{x × ℙ¹}(d)) = 0` for `d ≥ -1`, off the curve.** -/
theorem subsingleton_H1_fibreGluing_twist (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) {d : ℤ} (hd : -1 ≤ d) :
    Subsingleton ((fibreGluing φ q x hx hQ h h').twist d).H1 :=
  have := LineGluing.subsingleton_H1_const_twist (k := ℂ) (V := fibreAt x E) hd
  ((constIsoFibreGluing φ q x hx U hxU hU hQ h h').twist d).H1.symm.subsingleton

include hxU hU in
theorem finrank_H1_fibreGluing_twist (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) {d : ℤ} (hd : -1 ≤ d) :
    finrank ℂ ((fibreGluing φ q x hx hQ h h').twist d).H1 = 0 :=
  have := subsingleton_H1_fibreGluing_twist φ q x hx U hxU hU hQ h h' hd
  Module.finrank_zero_of_subsingleton

end Off

section On

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- **`H¹(F|_{x × ℙ¹}(-1)) ≠ 0` on the curve**, given the surjection by charts onto the kernel
of `a - l b`. -/
theorem nontrivial_H1_fibreGluing_twist_of_hom (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (hV : finrank ℂ V = 2) (hW : finrank ℂ W = 1) (a b : V →ₗ[ℂ] W)
    (ha : ∀ l : ℂ, Function.Surjective (a - l • b)) (hb : Function.Surjective b)
    (f : LineGluing.Hom (fibreGluing φ q x hx hQ h h') (LineGluing.kerGluing a b))
    (hf : Function.Surjective f.f₀₁) :
    Nontrivial ((fibreGluing φ q x hx hQ h h').twist (-1)).H1 := by
  have h1 : finrank ℂ ((LineGluing.kerGluing a b).twist (-1)).H1 = 1 := by
    rw [LineGluing.finrank_H1_kerGluing hV hW a b ha hb]
    rfl
  have : Nontrivial ((LineGluing.kerGluing a b).twist (-1)).H1 :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [h1]; exact one_pos)
  exact (f.twist (-1)).nontrivial_H1 hf

/-- **The criterion, in `H¹` form**, for a proposition `P` standing for "`x ∈ C`". -/
theorem nontrivial_H1_iff (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) (P : Prop)
    (hoff : ¬ P → ∃ U : X.left.Opens, Set.range x.base ⊆ U ∧
      IsZero ((Scheme.Modules.pullback U.ι).obj Q))
    (hV : finrank ℂ V = 2) (hW : finrank ℂ W = 1) (a b : V →ₗ[ℂ] W)
    (hon : P → (∀ l : ℂ, Function.Surjective (a - l • b)) ∧ Function.Surjective b ∧
      ∃ f : LineGluing.Hom (fibreGluing φ q x hx hQ h h') (LineGluing.kerGluing a b),
        Function.Surjective f.f₀₁) :
    P ↔ Nontrivial ((fibreGluing φ q x hx hQ h h').twist (-1)).H1 := by
  constructor
  · intro hP
    obtain ⟨ha, hb, f, hf⟩ := hon hP
    exact nontrivial_H1_fibreGluing_twist_of_hom φ q x hx hQ h h' hV hW a b ha hb f hf
  · intro hN
    by_contra hP
    obtain ⟨U, hxU, hU⟩ := hoff hP
    have := subsingleton_H1_fibreGluing_twist φ q x hx U hxU hU hQ h h' (d := -1) le_rfl
    exact not_subsingleton _ this

end On

end FibreLine

end AbelianPetri.Spectral
