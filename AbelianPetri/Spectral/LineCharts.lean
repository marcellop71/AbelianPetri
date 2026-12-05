/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Sheaves on the projective line, by charts

The project has no projective line as a scheme. This file gives the vocabulary in which the
files of `Spectral/` speak of quasi-coherent sheaves on `ℙ¹` over a field `k`: by the two
standard charts `Spec k[l]` (`l ≠ ∞`) and `Spec k[l']` (`l ≠ 0`, `l' = 1/l`) and the overlap
`Spec k[T, T⁻¹]`.

## Definitions

* `chartZero k`, `chartInf k : k[X] →+* k[T;T⁻¹]`: `l ↦ T` and `l' ↦ T⁻¹`.
* `LineGluing k M₀ M₁ M₀₁`: a module on each chart, a module on the overlap and the two
  restriction maps `res₀`, `res₁`, semilinear along `chartZero`, `chartInf`.
  `LineGluing.IsLocalizing`: the restrictions are localisations (`M₀₁ = M₀[l⁻¹] = M₁[l'⁻¹]`),
  i.e. the datum is a quasi-coherent sheaf. A pair of modules with a gluing isomorphism
  `φ : M₁[l'⁻¹] ≃ M₀[l⁻¹]` is the case `M₀₁ = M₀[l⁻¹]`, `res₁ = φ ∘ (localisation)`.
* `LineGluing.twist G d`: the twist by `𝒪(d)`, `res₁` multiplied by `T ^ d`.
* `LineGluing.cech`, `LineGluing.sections` (the equaliser of the two restrictions, a
  `k`-subspace of `M₀ × M₁`), `LineGluing.H1` (the cokernel of the Čech differential),
  `LineGluing.chi`.
* `LineGluing.prod` (direct sum), `LineGluing.unit k` (the structure sheaf), `LineGluing.O k d`.

## Results

* `twist_zero`, `twist_twist`, `IsLocalizing.twist`, `unit_isLocalizing`.
* `sectionsProd`, `H1Prod`: sections and `H¹` of a direct sum; `sectionsCongr`, `H1Congr`:
  invariance under an isomorphism given on the three modules.
* `mem_range_cech_O_iff`, `sectionsOEquiv`, `H1OEquiv`, and
  `finrank_sections_O : h⁰(𝒪(d)) = (d + 1).toNat`, `finrank_H1_O : h¹(𝒪(d)) = (-d - 1).toNat`,
  `chi_O : χ(𝒪(d)) = d + 1`.

## Not proved here

* No comparison with a scheme: `sections` and `H1` are the Čech groups of the cover by the two
  charts by definition, and it is not proved that they are the cohomology of a sheaf on a glued
  scheme (Stacks' `AlgebraicGeometry.projectiveLine` is glued from the same two charts by the
  same inversion, but it is not used).
* No morphisms of `LineGluing` beyond the isomorphisms of `sectionsCongr` / `H1Congr`, no tensor
  product, no classification of locally free sheaves (Grothendieck's splitting).
-/

noncomputable section

namespace AbelianPetri.Spectral

open Polynomial LaurentPolynomial Module

section Coeff

variable {k : Type*} [CommRing k]

theorem coeff_toLaurent_natCast (a : k[X]) (n : ℕ) :
    (toLaurent a).coeff (n : ℤ) = a.coeff n := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
  | monomial m r =>
    rw [← C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_C_mul, coeff_X_pow]
    simp [eq_comm]

theorem coeff_toLaurent_neg (a : k[X]) {j : ℤ} (hj : j < 0) :
    (toLaurent a).coeff j = 0 := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial m r =>
    rw [← C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
    intro h
    lia

theorem coeff_T_mul (d j : ℤ) (q : k[T;T⁻¹]) : (T d * q).coeff j = q.coeff (j - d) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

theorem coeff_C_mul_T (r : k) (n j : ℤ) :
    (LaurentPolynomial.C r * T n).coeff j = if n = j then r else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]


theorem coeff_sum_C_mul_T (s : Finset ℤ) (g : s → k) (i : s) :
    (∑ j : s, LaurentPolynomial.C (g j) * T (j : ℤ)).coeff (i : ℤ) = g i := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_C_mul_T]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hj
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The coefficient of `T ^ j`, as a linear form. -/
def lcoeffZ (j : ℤ) : k[T;T⁻¹] →ₗ[k] k where
  toFun p := p.coeff j
  map_add' p q := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c p := by rw [AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply]

@[simp] theorem lcoeffZ_apply (j : ℤ) (p : k[T;T⁻¹]) : lcoeffZ j p = p.coeff j := rfl

end Coeff

section Defs

variable (k : Type*) [CommRing k]

/-- The chart at `0` of the line: the coordinate `l` of `k[l]` goes to `T`. -/
def chartZero : k[X] →+* k[T;T⁻¹] := Polynomial.toLaurent

/-- The chart at `∞` of the line: the coordinate `l'` of `k[l']` goes to `T⁻¹`. -/
def chartInf : k[X] →+* k[T;T⁻¹] :=
  ((invert : k[T;T⁻¹] ≃ₐ[k] k[T;T⁻¹]) : k[T;T⁻¹] →+* k[T;T⁻¹]).comp Polynomial.toLaurent

variable {k}

@[simp] theorem chartZero_apply (p : k[X]) : chartZero k p = toLaurent p := rfl

@[simp] theorem chartInf_apply (p : k[X]) : chartInf k p = invert (toLaurent p) := rfl

theorem chartZero_X : chartZero k Polynomial.X = T 1 := by simp

theorem chartInf_X : chartInf k Polynomial.X = T (-1) := by simp

theorem chartZero_algebraMap (c : k) :
    chartZero k (algebraMap k k[X] c) = algebraMap k k[T;T⁻¹] c := by
  rw [← Polynomial.C_eq_algebraMap, chartZero_apply, toLaurent_C, LaurentPolynomial.C_eq_algebraMap]

theorem chartInf_algebraMap (c : k) :
    chartInf k (algebraMap k k[X] c) = algebraMap k k[T;T⁻¹] c := by
  rw [← Polynomial.C_eq_algebraMap, chartInf_apply, toLaurent_C, invert_C,
    LaurentPolynomial.C_eq_algebraMap]

variable (k)

/-- A sheaf of modules on the projective line over `k`, by charts: a module `M₀` over `k[l]`
(the chart at `0`), a module `M₁` over `k[l']` (the chart at `∞`), a module `M₀₁` over
`k[T, T⁻¹]` (the overlap), and the two restriction maps, semilinear along `l ↦ T` and
`l' ↦ T⁻¹`. The sheaf is quasi-coherent when both restrictions are localisations
(`LineGluing.IsLocalizing`). -/
structure LineGluing (M₀ M₁ M₀₁ : Type*) [AddCommGroup M₀] [Module k[X] M₀]
    [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁] where
  /-- Restriction from the chart at `0` to the overlap. -/
  res₀ : M₀ →ₛₗ[chartZero k] M₀₁
  /-- Restriction from the chart at `∞` to the overlap. -/
  res₁ : M₁ →ₛₗ[chartInf k] M₀₁

end Defs

namespace LineGluing

section Basic

variable {k : Type*} [CommRing k]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]

/-- The two restrictions are localisations: the overlap module is `M₀[l⁻¹]` and `M₁[l'⁻¹]`. -/
structure IsLocalizing (G : LineGluing k M₀ M₁ M₀₁) : Prop where
  exists_res₀ : ∀ z : M₀₁, ∃ (n : ℕ) (a : M₀), G.res₀ a = (T (n : ℤ) : k[T;T⁻¹]) • z
  eq_zero₀ : ∀ a : M₀, G.res₀ a = 0 → ∃ n : ℕ, (Polynomial.X ^ n : k[X]) • a = 0
  exists_res₁ : ∀ z : M₀₁, ∃ (n : ℕ) (b : M₁), G.res₁ b = (T (-(n : ℤ)) : k[T;T⁻¹]) • z
  eq_zero₁ : ∀ b : M₁, G.res₁ b = 0 → ∃ n : ℕ, (Polynomial.X ^ n : k[X]) • b = 0

/-- The twist by `𝒪(d)`: the gluing is multiplied by `T ^ d`. A section of the twist is a pair
`(a, b)` with `a = T ^ d • b` on the overlap. -/
def twist (G : LineGluing k M₀ M₁ M₀₁) (d : ℤ) : LineGluing k M₀ M₁ M₀₁ where
  res₀ := G.res₀
  res₁ := (T d : k[T;T⁻¹]) • G.res₁

@[simp] theorem twist_res₀ (G : LineGluing k M₀ M₁ M₀₁) (d : ℤ) : (G.twist d).res₀ = G.res₀ := rfl

@[simp] theorem twist_res₁_apply (G : LineGluing k M₀ M₁ M₀₁) (d : ℤ) (b : M₁) :
    (G.twist d).res₁ b = (T d : k[T;T⁻¹]) • G.res₁ b := rfl

@[ext] theorem ext {G G' : LineGluing k M₀ M₁ M₀₁} (h₀ : ∀ a, G.res₀ a = G'.res₀ a)
    (h₁ : ∀ b, G.res₁ b = G'.res₁ b) : G = G' := by
  cases G; cases G'
  congr
  · exact LinearMap.ext h₀
  · exact LinearMap.ext h₁

@[simp] theorem twist_zero (G : LineGluing k M₀ M₁ M₀₁) : G.twist 0 = G := by
  ext a
  · rfl
  · rw [twist_res₁_apply, T_zero, one_smul]

theorem twist_twist (G : LineGluing k M₀ M₁ M₀₁) (d e : ℤ) :
    (G.twist d).twist e = G.twist (d + e) := by
  ext a
  · rfl
  · rw [twist_res₁_apply, twist_res₁_apply, twist_res₁_apply, smul_smul, ← T_add, add_comm]

theorem IsLocalizing.twist {G : LineGluing k M₀ M₁ M₀₁} (hG : G.IsLocalizing) (d : ℤ) :
    (G.twist d).IsLocalizing where
  exists_res₀ := hG.exists_res₀
  eq_zero₀ := hG.eq_zero₀
  exists_res₁ z := by
    obtain ⟨n, b, hb⟩ := hG.exists_res₁ ((T (-d) : k[T;T⁻¹]) • z)
    refine ⟨n, b, ?_⟩
    rw [twist_res₁_apply, hb, smul_smul, smul_smul, ← T_add, ← T_add]
    congr 2
    ring
  eq_zero₁ b hb := by
    refine hG.eq_zero₁ b ?_
    rw [twist_res₁_apply] at hb
    have h : (T (-d) : k[T;T⁻¹]) • ((T d : k[T;T⁻¹]) • G.res₁ b) = (T (-d) : k[T;T⁻¹]) • 0 :=
      congrArg _ hb
    rwa [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul, smul_zero] at h

/-- The direct sum of two sheaves on the line. -/
def prod (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁) :
    LineGluing k (M₀ × N₀) (M₁ × N₁) (M₀₁ × N₀₁) where
  res₀ :=
    { toFun := fun x => (G.res₀ x.1, G'.res₀ x.2)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp }
  res₁ :=
    { toFun := fun x => (G.res₁ x.1, G'.res₁ x.2)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp }

@[simp] theorem prod_res₀_apply (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁)
    (x : M₀ × N₀) : (G.prod G').res₀ x = (G.res₀ x.1, G'.res₀ x.2) := rfl

@[simp] theorem prod_res₁_apply (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁)
    (x : M₁ × N₁) : (G.prod G').res₁ x = (G.res₁ x.1, G'.res₁ x.2) := rfl

end Basic

section Cech

variable {k : Type*} [CommRing k]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module k[X] M₀]
  [AddCommGroup M₁] [Module k[X] M₁] [AddCommGroup M₀₁] [Module k[T;T⁻¹] M₀₁]
  [Module k M₀] [IsScalarTower k k[X] M₀] [Module k M₁] [IsScalarTower k k[X] M₁]
  [Module k M₀₁] [IsScalarTower k k[T;T⁻¹] M₀₁]
variable {N₀ N₁ N₀₁ : Type*} [AddCommGroup N₀] [Module k[X] N₀]
  [AddCommGroup N₁] [Module k[X] N₁] [AddCommGroup N₀₁] [Module k[T;T⁻¹] N₀₁]
  [Module k N₀] [IsScalarTower k k[X] N₀] [Module k N₁] [IsScalarTower k k[X] N₁]
  [Module k N₀₁] [IsScalarTower k k[T;T⁻¹] N₀₁]

omit [Module k M₁] [IsScalarTower k k[X] M₁] in
theorem res₀_smul (G : LineGluing k M₀ M₁ M₀₁) (c : k) (a : M₀) :
    G.res₀ (c • a) = c • G.res₀ a := by
  rw [← algebraMap_smul k[X] c a, map_smulₛₗ, chartZero_algebraMap, algebraMap_smul]

omit [Module k M₀] [IsScalarTower k k[X] M₀] in
theorem res₁_smul (G : LineGluing k M₀ M₁ M₀₁) (c : k) (b : M₁) :
    G.res₁ (c • b) = c • G.res₁ b := by
  rw [← algebraMap_smul k[X] c b, map_smulₛₗ, chartInf_algebraMap, algebraMap_smul]

/-- The Čech differential of the cover by the two charts: `(a, b) ↦ a - b` on the overlap. -/
def cech (G : LineGluing k M₀ M₁ M₀₁) : (M₀ × M₁) →ₗ[k] M₀₁ where
  toFun x := G.res₀ x.1 - G.res₁ x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, res₀_smul, res₁_smul]

@[simp] theorem cech_apply (G : LineGluing k M₀ M₁ M₀₁) (x : M₀ × M₁) :
    G.cech x = G.res₀ x.1 - G.res₁ x.2 := rfl

/-- Global sections: the pairs of sections on the charts that agree on the overlap. -/
def sections (G : LineGluing k M₀ M₁ M₀₁) : Submodule k (M₀ × M₁) := LinearMap.ker G.cech

theorem mem_sections (G : LineGluing k M₀ M₁ M₀₁) (x : M₀ × M₁) :
    x ∈ G.sections ↔ G.res₀ x.1 = G.res₁ x.2 := by
  rw [sections, LinearMap.mem_ker, cech_apply, sub_eq_zero]

/-- The first cohomology, by the Čech complex of the two charts: the cokernel of `cech`. -/
abbrev H1 (G : LineGluing k M₀ M₁ M₀₁) : Type _ := M₀₁ ⧸ LinearMap.range G.cech

/-- The Euler characteristic `h⁰ - h¹` (meaningful when both are finite). -/
noncomputable def chi (G : LineGluing k M₀ M₁ M₀₁) : ℤ :=
  (finrank k G.sections : ℤ) - finrank k G.H1

/-- Global sections of a direct sum. -/
def sectionsProd (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁) :
    (G.prod G').sections ≃ₗ[k] G.sections × G'.sections where
  toFun s :=
    (⟨(s.1.1.1, s.1.2.1), (G.mem_sections _).2
        (congrArg Prod.fst (((G.prod G').mem_sections _).1 s.2))⟩,
      ⟨(s.1.1.2, s.1.2.2), (G'.mem_sections _).2
        (congrArg Prod.snd (((G.prod G').mem_sections _).1 s.2))⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun s :=
    ⟨((s.1.1.1, s.2.1.1), (s.1.1.2, s.2.1.2)), ((G.prod G').mem_sections _).2
      (Prod.ext ((G.mem_sections _).1 s.1.2) ((G'.mem_sections _).1 s.2.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem range_cech_prod (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁) :
    LinearMap.range (G.prod G').cech =
      (LinearMap.range G.cech).prod (LinearMap.range G'.cech) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x.1.1, x.2.1), rfl⟩, ⟨(x.1.2, x.2.2), rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨((x.1, y.1), (x.2, y.2)), Prod.ext hx hy⟩

/-- The first cohomology of a direct sum. -/
noncomputable def H1Prod (G : LineGluing k M₀ M₁ M₀₁) (G' : LineGluing k N₀ N₁ N₀₁) :
    (G.prod G').H1 ≃ₗ[k] G.H1 × G'.H1 :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [range_cech_prod, LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ])).trans
    (LinearMap.quotKerEquivOfSurjective
      ((LinearMap.range G.cech).mkQ.prodMap (LinearMap.range G'.cech).mkQ)
      (fun z => by
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ z.1
        obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ z.2
        exact ⟨(x, y), Prod.ext hx hy⟩))

section Congr

variable {G : LineGluing k M₀ M₁ M₀₁} {G' : LineGluing k N₀ N₁ N₀₁}
  (e₀ : M₀ ≃ₗ[k] N₀) (e₁ : M₁ ≃ₗ[k] N₁) (e₀₁ : M₀₁ ≃ₗ[k] N₀₁)
  (h₀ : ∀ a, e₀₁ (G.res₀ a) = G'.res₀ (e₀ a)) (h₁ : ∀ b, e₀₁ (G.res₁ b) = G'.res₁ (e₁ b))

include h₀ h₁ in
theorem cech_comp_congr :
    G'.cech ∘ₗ (e₀.prodCongr e₁ : (M₀ × M₁) →ₗ[k] N₀ × N₁) = (e₀₁ : M₀₁ →ₗ[k] N₀₁) ∘ₗ G.cech := by
  ext x <;> simp [h₀, h₁]

/-- Isomorphic sheaves have isomorphic global sections. The isomorphism is given on the three
modules, `k`-linearly, compatibly with the restrictions. -/
noncomputable def sectionsCongr : G.sections ≃ₗ[k] G'.sections :=
  (LinearEquiv.ofEq _ _ (by
    ext x
    rw [Submodule.mem_comap, mem_sections, mem_sections, ← e₀₁.injective.eq_iff, h₀, h₁]
    rfl)).trans
    (LinearEquiv.ofSubmodule' (e₀.prodCongr e₁) G'.sections)

include h₀ h₁ in
/-- Isomorphic sheaves have isomorphic first cohomology. -/
def H1Congr : G.H1 ≃ₗ[k] G'.H1 :=
  Submodule.Quotient.equiv _ _ e₀₁ (by
    rw [← LinearMap.range_comp, ← cech_comp_congr e₀ e₁ e₀₁ h₀ h₁, LinearMap.range_comp,
      LinearEquiv.range, Submodule.map_top])

end Congr

end Cech

section StructureSheaf

variable (k : Type*) [CommRing k]

/-- The structure sheaf of the line. -/
def unit : LineGluing k k[X] k[X] k[T;T⁻¹] where
  res₀ :=
    { toFun := chartZero k
      map_add' := map_add _
      map_smul' := fun r x => by rw [smul_eq_mul, map_mul, smul_eq_mul] }
  res₁ :=
    { toFun := chartInf k
      map_add' := map_add _
      map_smul' := fun r x => by rw [smul_eq_mul, map_mul, smul_eq_mul] }

/-- The sheaf `𝒪(d)` on the line. -/
abbrev O (d : ℤ) : LineGluing k k[X] k[X] k[T;T⁻¹] := (unit k).twist d

variable {k}

theorem cech_O_apply (d : ℤ) (x : k[X] × k[X]) :
    (O k d).cech x = toLaurent x.1 - T d * invert (toLaurent x.2) := rfl

theorem coeff_cech_O (d j : ℤ) (x : k[X] × k[X]) :
    ((O k d).cech x).coeff j = (toLaurent x.1).coeff j - (toLaurent x.2).coeff (d - j) := by
  have h : (O k d).cech x + T d * invert (toLaurent x.2) = toLaurent x.1 := by
    rw [cech_O_apply, sub_add_cancel]
  have h2 := congrArg (fun p : k[T;T⁻¹] => p.coeff j) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul, invert_apply,
    neg_sub] at h2
  rw [← h2, add_sub_cancel_right]

theorem unit_isLocalizing : (unit k).IsLocalizing where
  exists_res₀ z := by
    obtain ⟨n, f, hf⟩ := exists_T_pow z
    exact ⟨n, f, by rw [smul_eq_mul, mul_comm]; exact hf⟩
  eq_zero₀ a ha := ⟨0, by
    rw [pow_zero, one_smul]; exact toLaurent_injective (ha.trans (map_zero _).symm)⟩
  exists_res₁ z := by
    obtain ⟨n, f, hf⟩ := exists_T_pow (invert z)
    refine ⟨n, f, ?_⟩
    change invert (toLaurent f) = _
    rw [hf, map_mul, invert_T, smul_eq_mul, mul_comm]
    congr 1
    exact involutive_invert z
  eq_zero₁ b hb := ⟨0, by
    rw [pow_zero, one_smul]
    exact toLaurent_injective (invert.injective (hb.trans (by simp)))⟩

end StructureSheaf

section Cohomology

variable {k : Type*} [Field k]

/-- The image of the Čech differential of `𝒪(d)`: the Laurent polynomials without monomials
`T ^ j`, `d < j < 0`. -/
theorem mem_range_cech_O_iff (d : ℤ) (p : k[T;T⁻¹]) :
    p ∈ LinearMap.range (O k d).cech ↔ ∀ j : ℤ, d < j → j < 0 → p.coeff j = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ j hdj hj
    rw [coeff_cech_O, coeff_toLaurent_neg _ hj, coeff_toLaurent_neg _ (by lia), sub_zero]
  · intro h
    rw [← AddMonoidAlgebra.sum_coeff_single p]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hpj : p.coeff j ≠ 0 := Finsupp.mem_support_iff.1 hj
    rcases le_or_gt 0 j with h0 | h0
    · refine ⟨(Polynomial.C (p.coeff j) * Polynomial.X ^ j.toNat, 0), ?_⟩
      rw [cech_O_apply, map_zero, map_zero, mul_zero, sub_zero, toLaurent_C_mul_X_pow,
        Int.toNat_of_nonneg h0, single_eq_C_mul_T]
    · have hjd : j ≤ d := by
        by_contra hcon
        exact hpj (h j (by lia) h0)
      refine ⟨(0, -(Polynomial.C (p.coeff j) * Polynomial.X ^ (d - j).toNat)), ?_⟩
      rw [cech_O_apply, map_zero, zero_sub, map_neg, map_neg, mul_neg, neg_neg,
        toLaurent_C_mul_X_pow, map_mul, invert_C, invert_T, mul_left_comm, ← T_add,
        Int.toNat_of_nonneg (by lia), single_eq_C_mul_T]
      congr 2
      ring

/-- The coefficients `0, …, d` of the first component of a section of `𝒪(d)`. -/
def sectionsOCoeff (d : ℤ) : (O k d).sections →ₗ[k] (Finset.Icc (0 : ℤ) d → k) :=
  LinearMap.pi fun j => lcoeffZ (j : ℤ) ∘ₗ (toLaurentAlg (R := k)).toLinearMap ∘ₗ
    LinearMap.fst k k[X] k[X] ∘ₗ (O k d).sections.subtype

theorem sectionsOCoeff_apply (d : ℤ) (s : (O k d).sections) (j : Finset.Icc (0 : ℤ) d) :
    sectionsOCoeff d s j = (toLaurent s.1.1).coeff (j : ℤ) := rfl

theorem sectionsOCoeff_bijective (d : ℤ) : Function.Bijective (sectionsOCoeff (k := k) d) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨a, b⟩, hs⟩ h0
    have hab : toLaurent a = T d * invert (toLaurent b) := ((O k d).mem_sections _).1 hs
    have ha : a = 0 := by
      ext n
      rw [← coeff_toLaurent_natCast, Polynomial.coeff_zero]
      by_cases hn : (n : ℤ) ≤ d
      · exact congrFun h0 ⟨(n : ℤ), Finset.mem_Icc.2 ⟨by lia, hn⟩⟩
      · rw [hab, coeff_T_mul, invert_apply, coeff_toLaurent_neg _ (by lia)]
    have hb : b = 0 := by
      rw [ha, map_zero] at hab
      have h1 : invert (toLaurent b) = 0 := by
        have h2 := congrArg (fun z => T (-d) * z) hab
        simp only [mul_zero, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul] at h2
        exact h2.symm
      exact toLaurent_injective (invert.injective (h1.trans (map_zero _).symm))
    exact Subtype.ext (Prod.ext ha hb)
  · intro g
    have hmem : ((∑ j : Finset.Icc (0 : ℤ) d,
          Polynomial.C (g j) * Polynomial.X ^ (j : ℤ).toNat,
        ∑ j : Finset.Icc (0 : ℤ) d,
          Polynomial.C (g j) * Polynomial.X ^ (d - (j : ℤ)).toNat) : k[X] × k[X]) ∈
        (O k d).sections := by
      rw [mem_sections]
      change toLaurent _ = T d * invert (toLaurent _)
      rw [map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := Finset.mem_Icc.1 j.2
      rw [toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, map_mul, invert_C, invert_T,
        mul_left_comm, ← T_add, Int.toNat_of_nonneg hj.1, Int.toNat_of_nonneg (by lia)]
      congr 2
      ring
    refine ⟨⟨_, hmem⟩, funext fun i => ?_⟩
    rw [sectionsOCoeff_apply, map_sum]
    have hi := coeff_sum_C_mul_T (Finset.Icc (0 : ℤ) d) g i
    rw [← hi]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toLaurent_C_mul_X_pow, Int.toNat_of_nonneg (Finset.mem_Icc.1 j.2).1]

/-- Global sections of `𝒪(d)`: polynomials of degree at most `d`, by their coefficients. -/
def sectionsOEquiv (d : ℤ) : (O k d).sections ≃ₗ[k] (Finset.Icc (0 : ℤ) d → k) :=
  LinearEquiv.ofBijective (sectionsOCoeff d) (sectionsOCoeff_bijective d)

/-- The coefficients of `T ^ j`, `d < j < 0`. -/
def gapCoeff (d : ℤ) : k[T;T⁻¹] →ₗ[k] (Finset.Ioo d (0 : ℤ) → k) :=
  LinearMap.pi fun j => lcoeffZ (j : ℤ)

theorem ker_gapCoeff (d : ℤ) :
    LinearMap.ker (gapCoeff (k := k) d) = LinearMap.range (O k d).cech := by
  ext p
  rw [mem_range_cech_O_iff, LinearMap.mem_ker]
  constructor
  · intro h j hdj hj
    exact congrFun h ⟨j, Finset.mem_Ioo.2 ⟨hdj, hj⟩⟩
  · intro h
    funext j
    exact h j (Finset.mem_Ioo.1 j.2).1 (Finset.mem_Ioo.1 j.2).2

theorem gapCoeff_surjective (d : ℤ) : Function.Surjective (gapCoeff (k := k) d) := fun g =>
  ⟨∑ j : Finset.Ioo d (0 : ℤ), LaurentPolynomial.C (g j) * T (j : ℤ),
    funext fun i => coeff_sum_C_mul_T _ g i⟩

/-- `H¹(𝒪(d))`: the monomials `T ^ j`, `d < j < 0`. -/
def H1OEquiv (d : ℤ) : (O k d).H1 ≃ₗ[k] (Finset.Ioo d (0 : ℤ) → k) :=
  (Submodule.quotEquivOfEq _ _ (ker_gapCoeff d).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (gapCoeff_surjective d))

instance (d : ℤ) : Module.Finite k (O k d).sections :=
  Module.Finite.equiv (sectionsOEquiv d).symm

instance (d : ℤ) : Module.Finite k (O k d).H1 :=
  Module.Finite.equiv (H1OEquiv d).symm

/-- `h⁰(𝒪(d)) = d + 1` for `d ≥ -1`, and `0` otherwise. -/
theorem finrank_sections_O (d : ℤ) : finrank k (O k d).sections = (d + 1).toNat := by
  rw [(sectionsOEquiv d).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Int.card_Icc, sub_zero]

/-- `h¹(𝒪(d)) = -d - 1` for `d ≤ -1`, and `0` otherwise. -/
theorem finrank_H1_O (d : ℤ) : finrank k (O k d).H1 = (-d - 1).toNat := by
  rw [(H1OEquiv d).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Int.card_Ioo, zero_sub]

/-- `χ(𝒪(d)) = d + 1`. -/
theorem chi_O (d : ℤ) : (O k d).chi = d + 1 := by
  rw [chi, finrank_sections_O, finrank_H1_O]
  lia

end Cohomology

end LineGluing

end AbelianPetri.Spectral
