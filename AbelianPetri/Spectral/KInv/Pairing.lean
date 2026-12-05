/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.TranslateUnique
import AbelianPetri.Spectral.AlternatingPairing
import AbelianPetri.CharZeroBertini
import AbelianPetri.SardBaseChange

/-!
# The commutator pairing `e_M` on `K(M)` (route 1E, step T0)

`X` an abelian variety over `ℂ`, `M` an invertible module with `H⁰(X, M) ≠ 0`, `H` a subgroup of
`K(M) = IncidenceAction.klSubgroup X M`. The pairing is defined on `H⁰(X, M)`, not in the function
field and not with Weil divisors: for `x ∈ K(M)` an isomorphism `t_x^* M ≅ M` gives an operator
`U_x` on `H⁰(X, M)` with `Z(U_x s) = t_x⁻¹ Z(s)` (`transOp`, `translates_transOp`), any two
operators with that property differ by a constant (`Translates.exists_eq_smul`: sections with the
same zero scheme are proportional and `Γ(X, 𝒪_X) = ℂ`), so `U_x U_y = c(x, y) U_{x + y}` and
`U_y U_x = e_M(x, y) U_x U_y`. No coherence between `t_x^* t_y^*` and `t_{x + y}^*` is used: the
only property of `U_x` that enters is the equation on zero schemes (`Translates`).

## Three layers

* **Groups** (`ProjSystem`): `φ : K → G` multiplicative up to scalars `ι u`, `u ∈ ℂˣ`, gives
  the alternating bimultiplicative pairing `ProjSystem.pairing : AltPairing K` with
  `φ y * φ x = ι (e x y) * (φ x * φ y)`; it does not depend on the scalars
  (`pairing_eq_of_scalar`) and is carried by homomorphisms (`pairing_eq_of_hom`).
* **Linear** (`LinSystem`): injective operators `U x` on a `ℂ`-vector space `V ≠ 0` with
  `U x ∘ U y = c • U (x + y)`. `LinSystem.pairing`, `pairing_apply`, `pairing_unique` (one nonzero
  vector decides), `pairing_eq_one_of_eigen` (P4), `pairing_eq_of_intertwine` (P3),
  `pairing_eq_mul_of_bilinear` (products), and `exists_eq_smul_of_forall` (rigidity).
* **Rational functions** (`FieldAction`, `DivSystem`): nonzero `f_x` in a field `F ⊇ ℂ` with
  `τ_y(f_x) f_y / f_{x + y}` constant; `DivSystem.pairing` with
  `τ_y(f_x) f_y = e(x, y) τ_x(f_y) f_x` (`pairing_spec`), `pairing_mul` (`e_{D₁ + D₂}`),
  `pairing_pow` (`e_{kD}`), `pairing_twist` (`D + div g`), `pairing_map` (`t_z^* D`),
  `pairing_eq_one_of_const` (P4). This is the formulation of `design-delta` §2 T0; it is proved
  here as algebra and is NOT connected to `X` (see below).

## On the abelian variety

* `H0 X M`: `H⁰(X, M)` as a `ℂ`-vector space (`Stacks.Bertini.globalSections`; its elements are
  the elements of `Γ(M, ⊤)`), `zeroIdeal s` the zero scheme of `s`.
* `Translates x A`: `Z(A s) = (translate X x)⁻¹ Z(s)` for all `s`; such `A` is injective, they
  compose, and two of them differ by a constant.
* `TransSystem X M H`, `nonempty_transSystem` (exists for `H ≤ K(M)`), `TransSystem.pairing`,
  `TransSystem.pairing_eq` (independent of the system).
* `commPairing M hH : AltPairing (Additive H)`, `klPairing X M` on all of `K(M)`;
  `commPairing_inclusion` (restriction to a smaller subgroup).
* P3 `commPairing_congr` (`N ≅ M`), `commPairing_pullback` (`t_z^* M`, with
  `le_klSubgroup_pullback`); P4 `commPairing_eq_one_of_invariant`;
  `commPairing_tens`: `e_{M₁ ⊗ M₂} = e_{M₁} e_{M₂}` on `K(M₁) ∩ K(M₂)` (with
  `le_klSubgroup_tens`); P2 `commPairing_tensNat`: `e_{M^{⊗ (k + 1)}} = e_M ^ (k + 1)` (with
  `tensNat`, `cls_tensNat`, `le_klSubgroup_tensNat`).

* `commPairing_pow_eq_one_of_invariant`, `commPairing_eq_one_of_invariant_pullback`: the pairing
  half of T2: if `N ≅ M^{⊗ (k + 1)} ⊗ t_w^* M` (resp. `N ≅ t_w^* M`) has a nonzero section with
  `H`-invariant zero scheme, then `e_M ^ (k + 2) = 1` (resp. `e_M = 1`) on `H`.

## Not proved here

* The bridge from `X` to `DivSystem`: no `f_x` in the function field of `X` is constructed (it
  would be the ratio `U_x s / s`), and no statement with Weil divisors is made. Nothing after
  T0 needs it: T1 to T6 are stated with sections and zero schemes.
* `e_{M^k}(x, y) = e_M(x, k y)` for `y ∈ K(M^k)` outside `K(M)`: not stated (not used by the
  plan).
* Non-degeneracy, the order of isotropic subgroups: later files.
-/

namespace AbelianPetri.Spectral.KInv

/-- A **projective system**: a map `φ` from an additive commutative group `K` to a monoid `G`
which is multiplicative up to the scalars `ι u`, `u ∈ ℂˣ`. -/
structure ProjSystem (K : Type*) [AddCommGroup K] {G : Type*} [Monoid G] (ι : ℂˣ →* G) where
  /-- The element `φ x`. -/
  toFun : K → G
  /-- Scalars commute with the `φ x`. -/
  comm : ∀ u x, ι u * toFun x = toFun x * ι u
  /-- `φ x * φ y` and `φ (x + y)` differ by a scalar. -/
  defect : ∀ x y, ∃ u : ℂˣ, toFun x * toFun y = ι u * toFun (x + y)
  /-- A scalar is determined by its product with `φ x`. -/
  faithful : ∀ u v x, ι u * toFun x = ι v * toFun x → u = v

namespace ProjSystem

variable {K : Type*} [AddCommGroup K] {G : Type*} [Monoid G] {ι : ℂˣ →* G} (S : ProjSystem K ι)

instance : CoeFun (ProjSystem K ι) (fun _ => K → G) := ⟨toFun⟩

/-- The scalar `c x y` with `φ x * φ y = c x y * φ (x + y)`. -/
noncomputable def cocycle (x y : K) : ℂˣ := (S.defect x y).choose

theorem mul_eq (x y : K) : S x * S y = ι (S.cocycle x y) * S (x + y) :=
  (S.defect x y).choose_spec

theorem scalar_mul (u v : ℂˣ) (z : G) : ι u * (ι v * z) = ι (u * v) * z := by
  rw [← mul_assoc, ← map_mul]

theorem mul_scalar (u : ℂˣ) (x : K) (z : G) : S x * (ι u * z) = ι u * (S x * z) := by
  rw [← mul_assoc, ← S.comm, mul_assoc]

/-- The commutator `e x y = c y x / c x y`. -/
noncomputable def comm₂ (x y : K) : ℂˣ := S.cocycle y x / S.cocycle x y

/-- `φ y * φ x = e x y * (φ x * φ y)`. -/
theorem swap_mul (x y : K) : S y * S x = ι (S.comm₂ x y) * (S x * S y) := by
  rw [S.mul_eq y x, S.mul_eq x y, add_comm y x, scalar_mul, comm₂, div_mul_cancel]

/-- The commutator is the only scalar with `φ y * φ x = u * (φ x * φ y)`. -/
theorem eq_of_swap_mul {x y : K} {u : ℂˣ} (h : S y * S x = ι u * (S x * S y)) :
    u = S.comm₂ x y := by
  have h' := h.symm.trans (S.swap_mul x y)
  rw [S.mul_eq x y, scalar_mul, scalar_mul] at h'
  exact mul_right_cancel (S.faithful _ _ _ h')

theorem comm₂_add_left (x x' y : K) : S.comm₂ (x + x') y = S.comm₂ x y * S.comm₂ x' y := by
  symm
  apply S.eq_of_swap_mul
  have hc : S (x + x') = ι (S.cocycle x x')⁻¹ * (S x * S x') := by
    rw [S.mul_eq, scalar_mul, inv_mul_cancel, map_one, one_mul]
  rw [hc, S.mul_scalar, ← mul_assoc (S y), S.swap_mul x y, mul_assoc (ι _), mul_assoc (S x),
    S.swap_mul x' y, S.mul_scalar, mul_assoc (ι (S.cocycle x x')⁻¹), ← mul_assoc (S x)]
  simp only [scalar_mul]
  rw [mul_comm (S.comm₂ x y * S.comm₂ x' y), mul_assoc]

theorem comm₂_self (x : K) : S.comm₂ x x = 1 :=
  (S.eq_of_swap_mul (by rw [map_one, one_mul])).symm

theorem comm₂_swap (x y : K) : S.comm₂ y x = (S.comm₂ x y)⁻¹ := by
  symm
  apply S.eq_of_swap_mul
  rw [S.swap_mul x y, scalar_mul, inv_mul_cancel, map_one, one_mul]

/-- **The commutator pairing of a projective system.** -/
noncomputable def pairing : AltPairing K where
  toFun := S.comm₂
  map_add_left x y z := S.comm₂_add_left x y z
  map_add_right x y z := by
    rw [S.comm₂_swap (y + z) x, S.comm₂_add_left, S.comm₂_swap x y, S.comm₂_swap x z, mul_inv,
      inv_inv, inv_inv]
  alt := S.comm₂_self

/-- `φ y * φ x = e x y * (φ x * φ y)`. -/
theorem pairing_spec (x y : K) : S y * S x = ι (S.pairing x y) * (S x * S y) := S.swap_mul x y

theorem pairing_unique {x y : K} {u : ℂˣ} (h : S y * S x = ι u * (S x * S y)) :
    S.pairing x y = u := (S.eq_of_swap_mul h).symm

/-- The pairing is trivial exactly on the commuting pairs. -/
theorem pairing_eq_one_iff (x y : K) : S.pairing x y = 1 ↔ S y * S x = S x * S y := by
  constructor
  · intro h
    rw [S.pairing_spec, h, map_one, one_mul]
  · intro h
    exact S.pairing_unique (by rw [map_one, one_mul, h])

/-- **The pairing does not depend on the scalars**: two systems that differ by scalars have the
same pairing. -/
theorem pairing_eq_of_scalar (S' : ProjSystem K ι) (h : ∀ x, ∃ u : ℂˣ, S' x = ι u * S x)
    (x y : K) : S'.pairing x y = S.pairing x y := by
  obtain ⟨u, hu⟩ := h x
  obtain ⟨v, hv⟩ := h y
  refine S'.pairing_unique ?_
  rw [hu, hv]
  simp only [mul_assoc, S.mul_scalar, scalar_mul]
  rw [S.pairing_spec x y, scalar_mul, mul_comm v u, mul_comm]

/-- **The pairing is carried by homomorphisms.** -/
theorem pairing_eq_of_hom {G' : Type*} [Monoid G'] {ι' : ℂˣ →* G'} (S' : ProjSystem K ι')
    (ρ : G →* G') (hρ : ∀ u, ρ (ι u) = ι' u) (h : ∀ x, S' x = ρ (S x)) (x y : K) :
    S'.pairing x y = S.pairing x y := by
  refine S'.pairing_unique ?_
  rw [h, h, ← map_mul, S.pairing_spec, map_mul, map_mul, hρ]

end ProjSystem

/-! ### Linear systems -/

section Linear

variable {K : Type*} [AddCommGroup K]

/-- The scalars of `End V`, as a homomorphism from `ℂˣ`. -/
noncomputable def scalarHom (V : Type*) [AddCommGroup V] [Module ℂ V] : ℂˣ →* Module.End ℂ V :=
  ((algebraMap ℂ (Module.End ℂ V) : ℂ →+* Module.End ℂ V) : ℂ →* Module.End ℂ V).comp
    (Units.coeHom ℂ)

theorem scalarHom_mul {V : Type*} [AddCommGroup V] [Module ℂ V] (u : ℂˣ) (A : Module.End ℂ V) :
    scalarHom V u * A = (u : ℂ) • A := by
  change algebraMap ℂ (Module.End ℂ V) (u : ℂ) * A = (u : ℂ) • A
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- **A linear projective system**: injective endomorphisms `U x` of a `ℂ`-vector space with
`U x ∘ U y` a nonzero multiple of `U (x + y)`. -/
structure LinSystem (K : Type*) [AddCommGroup K] (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The operator `U x`. -/
  toFun : K → Module.End ℂ V
  /-- Each `U x` is injective. -/
  injective : ∀ x, Function.Injective (toFun x)
  /-- `U x ∘ U y` and `U (x + y)` differ by a nonzero scalar. -/
  defect : ∀ x y, ∃ u : ℂˣ, ∀ s, toFun x (toFun y s) = (u : ℂ) • toFun (x + y) s

namespace LinSystem

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (S : LinSystem K V)

instance : CoeFun (LinSystem K V) (fun _ => K → Module.End ℂ V) := ⟨toFun⟩

theorem apply_ne_zero (x : K) {s : V} (hs : s ≠ 0) : S x s ≠ 0 :=
  fun h => hs (S.injective x (by rw [h, map_zero]))

/-- A linear projective system as a projective system in `End V`. -/
noncomputable def toProj [Nontrivial V] : ProjSystem K (scalarHom V) where
  toFun := S.toFun
  comm u x := Algebra.commutes (R := ℂ) (A := Module.End ℂ V) (u : ℂ) (S x)
  defect x y := by
    obtain ⟨u, hu⟩ := S.defect x y
    refine ⟨u, ?_⟩
    rw [scalarHom_mul]
    ext s
    exact hu s
  faithful u v x h := by
    obtain ⟨s, hs⟩ := exists_ne (0 : V)
    rw [scalarHom_mul, scalarHom_mul] at h
    have h1 : (u : ℂ) • S x s = (v : ℂ) • S x s := LinearMap.congr_fun h s
    have h2 : ((u : ℂ) - v) • S x s = 0 := by rw [sub_smul, sub_eq_zero]; exact h1
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact Units.ext (sub_eq_zero.1 h3)
    · exact absurd h3 (S.apply_ne_zero x hs)

/-- **The commutator pairing of a linear projective system.** -/
noncomputable def pairing [Nontrivial V] : AltPairing K := S.toProj.pairing

/-- `U y ∘ U x = e x y • U x ∘ U y`. -/
theorem pairing_apply [Nontrivial V] (x y : K) (s : V) :
    S y (S x s) = ((S.pairing x y : ℂˣ) : ℂ) • S x (S y s) := by
  have h := S.toProj.pairing_spec x y
  rw [scalarHom_mul] at h
  exact LinearMap.congr_fun h s

/-- One nonzero vector determines the value of the pairing. -/
theorem pairing_unique [Nontrivial V] {x y : K} {u : ℂˣ} {s : V} (hs : s ≠ 0)
    (h : S y (S x s) = (u : ℂ) • S x (S y s)) : S.pairing x y = u := by
  rw [S.pairing_apply] at h
  have h2 : (((S.pairing x y : ℂˣ) : ℂ) - u) • S x (S y s) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact h
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Units.ext (sub_eq_zero.1 h3)
  · exact absurd h3 (S.apply_ne_zero x (S.apply_ne_zero y hs))

theorem pairing_eq_one_iff [Nontrivial V] (x y : K) :
    S.pairing x y = 1 ↔ ∀ s, S y (S x s) = S x (S y s) := by
  constructor
  · intro h s
    rw [S.pairing_apply, h, Units.val_one, one_smul]
  · intro h
    obtain ⟨s, hs⟩ := exists_ne (0 : V)
    exact S.pairing_unique hs (by rw [Units.val_one, one_smul, h])

/-- **Systems that differ by scalars have the same pairing.** -/
theorem pairing_eq_of_scalar [Nontrivial V] (S' : LinSystem K V)
    (h : ∀ x, ∃ c : ℂ, ∀ s, S' x s = c • S x s) (x y : K) : S'.pairing x y = S.pairing x y := by
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h y
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  refine S'.pairing_unique hs ?_
  rw [ha, hb, ha, hb, map_smul, map_smul, S.pairing_apply, smul_comm a, smul_comm a,
    smul_comm b]

/-- **A common eigenvector makes the pairing trivial.** -/
theorem pairing_eq_one_of_eigen [Nontrivial V] {x y : K} {s : V} (hs : s ≠ 0)
    (hx : ∃ c : ℂ, S x s = c • s) (hy : ∃ c : ℂ, S y s = c • s) : S.pairing x y = 1 := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine S.pairing_unique hs ?_
  rw [ha, hb, map_smul, map_smul, ha, hb, Units.val_one, one_smul, smul_comm]

/-- **Intertwining.** If an injective linear map `T` carries the system `S` to the system `S'`
up to scalars, the two pairings agree. -/
theorem pairing_eq_of_intertwine [Nontrivial V] {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    [Nontrivial V'] (S' : LinSystem K V') (T : V →ₗ[ℂ] V') (hT : Function.Injective T)
    (h : ∀ x, ∃ c : ℂ, ∀ s, S' x (T s) = c • T (S x s)) (x y : K) :
    S'.pairing x y = S.pairing x y := by
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h y
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  have hTs : T s ≠ 0 := fun h0 => hs (hT (by rw [h0, map_zero]))
  refine S'.pairing_unique hTs ?_
  rw [ha, hb, map_smul, map_smul, ha, hb, S.pairing_apply, map_smul, smul_comm a,
    smul_comm a, smul_comm b]

/-- **Products.** If a bilinear map `μ`, not identically zero, carries the pair of systems
`(S₁, S₂)` to the system `S` up to scalars, the pairing of `S` is the product of the pairings
of `S₁` and `S₂`. -/
theorem pairing_eq_mul_of_bilinear {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [Nontrivial V₁] [Nontrivial V₂] [Nontrivial V]
    (S₁ : LinSystem K V₁) (S₂ : LinSystem K V₂) (μ : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] V)
    (hμ : ∀ s₁ s₂, μ s₁ s₂ = 0 → s₁ = 0 ∨ s₂ = 0)
    (h : ∀ x, ∃ c : ℂ, ∀ s₁ s₂, S x (μ s₁ s₂) = c • μ (S₁ x s₁) (S₂ x s₂)) (x y : K) :
    S.pairing x y = S₁.pairing x y * S₂.pairing x y := by
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h y
  obtain ⟨s₁, hs₁⟩ := exists_ne (0 : V₁)
  obtain ⟨s₂, hs₂⟩ := exists_ne (0 : V₂)
  have hne : μ s₁ s₂ ≠ 0 := fun h0 => (hμ s₁ s₂ h0).elim hs₁ hs₂
  refine S.pairing_unique hne ?_
  rw [ha, hb, map_smul, map_smul, ha, hb, S₁.pairing_apply, S₂.pairing_apply, map_smul,
    LinearMap.map_smul₂, Units.val_mul]
  simp only [smul_smul]
  congr 1
  ring

end LinSystem

/-- **Rigidity.** If `A s` is a multiple of `B s` for every `s` and `B` is injective, then `A`
is a multiple of `B`. -/
theorem exists_eq_smul_of_forall {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (A B : V →ₗ[ℂ] W) (hB : Function.Injective B)
    (h : ∀ s, ∃ c : ℂ, A s = c • B s) : ∃ c : ℂ, ∀ s, A s = c • B s := by
  by_cases hV : ∀ s : V, s = 0
  · exact ⟨1, fun s => by rw [hV s, map_zero, map_zero, smul_zero]⟩
  obtain ⟨s₀, hs₀⟩ := not_forall.1 hV
  obtain ⟨c₀, hc₀⟩ := h s₀
  refine ⟨c₀, fun s => ?_⟩
  obtain ⟨c, hc⟩ := h s
  obtain ⟨d, hd⟩ := h (s + s₀)
  have hB0 : ∀ v : V, B v = 0 → v = 0 := fun v hv => hB (by rw [hv, map_zero])
  have key : (d - c) • s + (d - c₀) • s₀ = 0 := by
    apply hB0
    rw [map_add, map_smul, map_smul, sub_smul, sub_smul, ← hc, ← hc₀]
    rw [map_add, map_add, smul_add] at hd
    rw [sub_add_sub_comm, ← hd, sub_self]
  by_cases hcc : c = c₀
  · rw [← hcc, hc]
  by_cases hdc : d = c₀
  · rw [hdc, sub_self, zero_smul, add_zero] at key
    rcases smul_eq_zero.1 key with h1 | h1
    · exact absurd (sub_eq_zero.1 h1).symm hcc
    · rw [h1, map_zero, map_zero, smul_zero]
  · exfalso
    have hs₀' : s₀ = (-(d - c) / (d - c₀)) • s := by
      have h1 : (d - c₀) • s₀ = -((d - c) • s) := eq_neg_of_add_eq_zero_right key
      rw [div_eq_inv_mul, mul_smul, neg_smul, ← h1, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.2 hdc), one_smul]
    have h2 : A s₀ = c • B s₀ := by
      rw [hs₀', map_smul, map_smul, hc, smul_comm]
    rw [hc₀] at h2
    have h3 : (c₀ - c) • B s₀ = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact hcc (sub_eq_zero.1 h4).symm
    · exact hs₀ (hB0 _ h4)

end Linear

/-! ### Systems of rational functions with constant defects -/

section Field

variable {K : Type*} [AddCommGroup K] {F : Type*} [Field F] [Algebra ℂ F]

/-- An action of `K` on a field `F` over `ℂ` by endomorphisms fixing the constants
(`τ_x` = pull-back of rational functions by the translation `t_x`). -/
structure FieldAction (K : Type*) [AddCommGroup K] (F : Type*) [Field F] [Algebra ℂ F] where
  /-- The endomorphism `τ_x`. -/
  toFun : K → F →+* F
  /-- `τ_{x + y} = τ_x ∘ τ_y`. -/
  map_add : ∀ x y g, toFun (x + y) g = toFun x (toFun y g)
  /-- `τ_x` fixes the constants. -/
  map_const : ∀ x (c : ℂ), toFun x (algebraMap ℂ F c) = algebraMap ℂ F c

instance : CoeFun (FieldAction K F) (fun _ => K → F →+* F) := ⟨FieldAction.toFun⟩

/-- **A divisor-like system**: nonzero functions `f_x` with
`τ_y(f_x) f_y = c(x, y) f_{x + y}` for constants `c(x, y)`. (For a divisor `D` and
`div f_x = t_x^* D - D` the quotient has trivial divisor, hence is constant.) -/
structure DivSystem (τ : FieldAction K F) where
  /-- The function `f_x`. -/
  toFun : K → F
  /-- `f_x ≠ 0`. -/
  ne_zero : ∀ x, toFun x ≠ 0
  /-- The defect `τ_y(f_x) f_y / f_{x + y}` is a nonzero constant. -/
  defect : ∀ x y, ∃ u : ℂˣ, τ y (toFun x) * toFun y = algebraMap ℂ F u * toFun (x + y)

namespace DivSystem

variable {τ : FieldAction K F} (D : DivSystem τ)

instance : CoeFun (DivSystem τ) (fun _ => K → F) := ⟨toFun⟩

/-- The operator `g ↦ τ_x(g) f_x` on `F`. -/
noncomputable def op (x : K) : Module.End ℂ F where
  toFun g := τ x g * D x
  map_add' g h := by rw [map_add, add_mul]
  map_smul' c g := by
    rw [Algebra.smul_def, map_mul, τ.map_const, RingHom.id_apply, Algebra.smul_def, mul_assoc]

theorem op_apply (x : K) (g : F) : D.op x g = τ x g * D x := rfl

/-- The operators `g ↦ τ_x(g) f_x` form a linear projective system. -/
noncomputable def toLin : LinSystem K F where
  toFun := D.op
  injective x := by
    intro g h hgh
    exact (τ x).injective (mul_right_cancel₀ (D.ne_zero x) hgh)
  defect x y := by
    obtain ⟨u, hu⟩ := D.defect y x
    refine ⟨u, fun s => ?_⟩
    rw [op_apply, op_apply, op_apply, map_mul, ← τ.map_add, mul_assoc, hu, add_comm y x,
      Algebra.smul_def]
    ring

/-- **The commutator pairing** `e(x, y) = τ_y(f_x) f_y / (τ_x(f_y) f_x)`. -/
noncomputable def pairing : AltPairing K := D.toLin.pairing

theorem pairing_spec (x y : K) :
    τ y (D x) * D y = algebraMap ℂ F ((D.pairing x y : ℂˣ) : ℂ) * (τ x (D y) * D x) := by
  have h := D.toLin.pairing_apply x y 1
  change D.op y (D.op x 1) = ((D.pairing x y : ℂˣ) : ℂ) • D.op x (D.op y 1) at h
  rw [op_apply, op_apply, op_apply, op_apply, map_one, one_mul, map_one, one_mul,
    Algebra.smul_def] at h
  exact h

theorem pairing_unique {x y : K} {u : ℂˣ}
    (h : τ y (D x) * D y = algebraMap ℂ F (u : ℂ) * (τ x (D y) * D x)) : D.pairing x y = u := by
  rw [D.pairing_spec] at h
  have hne : τ x (D y) * D x ≠ 0 := mul_ne_zero ((map_ne_zero _).2 (D.ne_zero y)) (D.ne_zero x)
  exact Units.ext ((algebraMap ℂ F).injective (mul_right_cancel₀ hne h))

/-- **(P4.)** If every `f_x` is constant, the pairing is trivial. -/
theorem pairing_eq_one_of_const (h : ∀ x, ∃ c : ℂ, D x = algebraMap ℂ F c) (x y : K) :
    D.pairing x y = 1 := by
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h y
  refine D.pairing_unique ?_
  rw [ha, hb, τ.map_const, τ.map_const, Units.val_one, map_one, one_mul, mul_comm]

/-- The product of two systems (the system of `D₁ + D₂`). -/
noncomputable def mul (D' : DivSystem τ) : DivSystem τ where
  toFun x := D x * D' x
  ne_zero x := mul_ne_zero (D.ne_zero x) (D'.ne_zero x)
  defect x y := by
    obtain ⟨u, hu⟩ := D.defect x y
    obtain ⟨v, hv⟩ := D'.defect x y
    refine ⟨u * v, ?_⟩
    rw [map_mul, Units.val_mul, map_mul]
    linear_combination (τ y (D' x) * D' y) * hu + (algebraMap ℂ F u * D (x + y)) * hv

/-- **`e_{D₁ + D₂} = e_{D₁} · e_{D₂}`.** -/
theorem pairing_mul (D' : DivSystem τ) (x y : K) :
    (D.mul D').pairing x y = D.pairing x y * D'.pairing x y := by
  refine (D.mul D').pairing_unique ?_
  have h1 := D.pairing_spec x y
  have h2 := D'.pairing_spec x y
  change τ y (D x * D' x) * (D y * D' y) = _ * (τ x (D y * D' y) * (D x * D' x))
  rw [map_mul, map_mul, Units.val_mul, map_mul]
  linear_combination (τ y (D' x) * D' y) * h1 +
    (algebraMap ℂ F ((D.pairing x y : ℂˣ) : ℂ) * (τ x (D y) * D x)) * h2

/-- The `k`-th power of a system (the system of `k D`). -/
noncomputable def pow (k : ℕ) : DivSystem τ where
  toFun x := D x ^ k
  ne_zero x := pow_ne_zero k (D.ne_zero x)
  defect x y := by
    obtain ⟨u, hu⟩ := D.defect x y
    refine ⟨u ^ k, ?_⟩
    rw [map_pow, ← mul_pow, hu, mul_pow, Units.val_pow_eq_pow_val, map_pow]

/-- **`e_{k D} = e_D ^ k`.** -/
theorem pairing_pow (k : ℕ) (x y : K) : (D.pow k).pairing x y = D.pairing x y ^ k := by
  refine (D.pow k).pairing_unique ?_
  change τ y (D x ^ k) * D y ^ k = _ * (τ x (D y ^ k) * D x ^ k)
  rw [map_pow, map_pow, ← mul_pow, ← mul_pow, D.pairing_spec, mul_pow, Units.val_pow_eq_pow_val,
    map_pow]

/-- The system of `D + div g`: `f_x ↦ f_x τ_x(g) / g`. -/
noncomputable def twist (g : F) (hg : g ≠ 0) : DivSystem τ where
  toFun x := D x * (τ x g / g)
  ne_zero x := mul_ne_zero (D.ne_zero x) (div_ne_zero ((map_ne_zero _).2 hg) hg)
  defect x y := by
    obtain ⟨u, hu⟩ := D.defect x y
    refine ⟨u, ?_⟩
    have hy : τ y g ≠ 0 := (map_ne_zero _).2 hg
    rw [map_mul, map_div₀, ← τ.map_add, add_comm y x]
    field_simp
    linear_combination (τ (x + y) g) * hu

/-- **`e_{D + div g} = e_D`.** -/
theorem pairing_twist (g : F) (hg : g ≠ 0) (x y : K) :
    (D.twist g hg).pairing x y = D.pairing x y := by
  refine (D.twist g hg).pairing_unique ?_
  have h1 := D.pairing_spec x y
  have hy : τ y g ≠ 0 := (map_ne_zero _).2 hg
  have hx : τ x g ≠ 0 := (map_ne_zero _).2 hg
  change τ y (D x * (τ x g / g)) * (D y * (τ y g / g)) =
    _ * (τ x (D y * (τ y g / g)) * (D x * (τ x g / g)))
  rw [map_mul, map_div₀, ← τ.map_add, map_mul, map_div₀, ← τ.map_add, add_comm y x]
  field_simp
  linear_combination (τ (x + y) g) * h1

/-- The image of a system under an endomorphism of `F` that fixes the constants and commutes
with the action (the system of `t_z^* D`, for `σ = τ_z`). -/
noncomputable def map (σ : F →+* F) (hσ : ∀ x g, σ (τ x g) = τ x (σ g)) (hc : ∀ c : ℂ,
    σ (algebraMap ℂ F c) = algebraMap ℂ F c) : DivSystem τ where
  toFun x := σ (D x)
  ne_zero x := (map_ne_zero _).2 (D.ne_zero x)
  defect x y := by
    obtain ⟨u, hu⟩ := D.defect x y
    refine ⟨u, ?_⟩
    rw [← hσ, ← map_mul, hu, map_mul, hc]

/-- **`e_{t_z^* D} = e_D`.** -/
theorem pairing_map (σ : F →+* F) (hσ : ∀ x g, σ (τ x g) = τ x (σ g))
    (hc : ∀ c : ℂ, σ (algebraMap ℂ F c) = algebraMap ℂ F c) (x y : K) :
    (D.map σ hσ hc).pairing x y = D.pairing x y := by
  refine (D.map σ hσ hc).pairing_unique ?_
  change τ y (σ (D x)) * σ (D y) = _ * (τ x (σ (D y)) * σ (D x))
  rw [← hσ, ← hσ, ← map_mul, ← map_mul, D.pairing_spec, map_mul, hc]

end DivSystem

end Field

/-! ### Translation operators on `H⁰` -/

section Geometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.MonObj


/-- The tensor product of two isomorphisms of modules. -/
noncomputable def tensCongr {Y : Scheme.{0}} {A B A' B' : Y.Modules} (e₁ : A ≅ A')
    (e₂ : B ≅ B') : tens Y A B ≅ tens Y A' B' :=
  (Stacks.SheafOfModules.Invertible.tensorProductBifunctor Y.sheaf.obj
    Y.ringCatSheaf.property).mapIso (Iso.prod e₁ e₂)

theorem tensCongr_hom_app {Y : Scheme.{0}} {A B A' B' : Y.Modules} (e₁ : A ≅ A') (e₂ : B ≅ B')
    (a : Γ(A, ⊤)) (b : Γ(B, ⊤)) :
    (tensCongr e₁ e₂).hom.app ⊤ (Stacks.SheafOfModules.tensorSectionsAt Y.sheaf.obj
      Y.ringCatSheaf.property (Opposite.op ⊤) A B a b) =
    Stacks.SheafOfModules.tensorSectionsAt Y.sheaf.obj Y.ringCatSheaf.property (Opposite.op ⊤)
      A' B' (e₁.hom.app ⊤ a) (e₂.hom.app ⊤ b) :=
  Stacks.SheafOfModules.tensorSections_tensorMapAt Y.sheaf.obj Y.ringCatSheaf.property
    (Opposite.op ⊤) A A' B B' e₁.hom e₂.hom a b

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- The group of `ℂ`-points of an abelian variety is commutative. -/
noncomputable scoped instance pointsCommGroup : CommGroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :=
  have : IsCommMonObj X := isCommMonObj_of_isProper_of_geometricallyIntegral X
  inferInstance

/-- `H⁰(X, M)` as a `ℂ`-vector space (its elements are the elements of `Γ(M, ⊤)`). -/
abbrev H0 (M : X.left.Modules) : Type := Stacks.Bertini.globalSections ℂ X.hom M

variable {X}

/-- The zero scheme of an element of `H⁰(X, M)`. -/
noncomputable def zeroIdeal {M : X.left.Modules} (s : H0 X M) : X.left.IdealSheafData :=
  Stacks.RegularSectionSequence.zeroScheme X.left M (show Γ(M, ⊤) from s)

omit [GrpObj X] [IsAbelianVariety ℂ X] in
theorem smul_def' {M : X.left.Modules} (c : ℂ) (s : H0 X M) :
    c • s = (show H0 X M from scalars X c • (show Γ(M, ⊤) from s)) := rfl

omit [IsAbelianVariety ℂ X] in
/-- A translation of `X` fixes the constants. -/
theorem appTop_translate_scalars (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (c : ℂ) :
    (translate X a).left.appTop (scalars X c) = scalars X c := by
  have h : (translate X a).left ≫ X.hom = X.hom := Over.w (translate X a)
  have h2 := congrArg (fun f => f.appTop) h
  simp only [Scheme.Hom.comp_appTop] at h2
  change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ (translate X a).left.appTop) c = _
  rw [h2]
  rfl

omit [GrpObj X] [IsAbelianVariety ℂ X] in
theorem zeroIdeal_smul {M : X.left.Modules} {c : ℂ} (hc : c ≠ 0) (s : H0 X M) :
    zeroIdeal (c • s) = zeroIdeal s :=
  Sard.zeroScheme_unit_smul M ((isUnit_iff_ne_zero.2 hc).map (scalars X)) s

variable {M N P : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left M]
  [Stacks.Ample.IsInvertibleModule X.left N] [Stacks.Ample.IsInvertibleModule X.left P]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
theorem zeroIdeal_zero : zeroIdeal (0 : H0 X M) = ⊥ :=
  @AlgebraicGeometry.zeroScheme_zero X.left M
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 ‹_›)

theorem eq_zero_of_zeroIdeal_eq_bot {s : H0 X M} (h : zeroIdeal s = ⊥) : s = 0 :=
  have : IsIntegral X.left := inferInstance
  TranslateUnique.eq_zero_of_zeroScheme_eq_bot M h

/-- Two sections with the same zero scheme differ by a constant. -/
theorem exists_eq_smul_of_zeroIdeal_eq {s t : H0 X M} (h : zeroIdeal s = zeroIdeal t) :
    ∃ c : ℂ, s = c • t := by
  have : IsIntegral X.left := inferInstance
  obtain ⟨r, hr⟩ := TranslateUnique.exists_eq_smul_of_zeroScheme_le M (a := s) (t := t) h.le
  obtain ⟨c, rfl⟩ := TranslateUnique.exists_scalars_eq X r
  exact ⟨c, hr⟩

/-- **`A` covers the translation by `x`**: the zero scheme of `A s` is the inverse image of the
zero scheme of `s` under `translate X x`. -/
def Translates (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (A : H0 X M →ₗ[ℂ] H0 X N) : Prop :=
  ∀ s : H0 X M, zeroIdeal (A s) = (zeroIdeal s).comap (translate X x).left

namespace Translates

variable {x y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {A : H0 X M →ₗ[ℂ] H0 X N}

theorem injective (hA : Translates x A) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply eq_zero_of_zeroIdeal_eq_bot
  have h1 := hA s
  rw [hs, zeroIdeal_zero, ← Scheme.IdealSheafData.comap_bot (translate X x).left] at h1
  exact (Scheme.IdealSheafData.comap_injective (translate X x).left h1).symm

omit [Stacks.Ample.IsInvertibleModule X.left M] [Stacks.Ample.IsInvertibleModule X.left N]
  [Stacks.Ample.IsInvertibleModule X.left P] in
theorem comp (hA : Translates x A) {B : H0 X N →ₗ[ℂ] H0 X P} (hB : Translates y B) :
    Translates (x * y) (B ∘ₗ A) := by
  intro s
  rw [LinearMap.comp_apply, hB, hA, ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left,
    KL.translate_comp_translate, mul_comm]

/-- **Uniqueness up to a constant.** -/
theorem exists_eq_smul (hA : Translates x A) {B : H0 X M →ₗ[ℂ] H0 X N} (hB : Translates x B) :
    ∃ c : ℂ, ∀ s, A s = c • B s :=
  exists_eq_smul_of_forall A B hB.injective fun s =>
    exists_eq_smul_of_zeroIdeal_eq ((hA s).trans (hB s).symm)

end Translates

/-- The operator `s ↦ e (t_x^* s)` attached to an isomorphism `e : t_x^* M ≅ N`. -/
noncomputable def transOp (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (e : (Scheme.Modules.pullback (translate X x).left).obj M ≅ N) : H0 X M →ₗ[ℂ] H0 X N where
  toFun s := e.hom.app ⊤ (pullbackGlobalSections (translate X x).left M (show Γ(M, ⊤) from s))
  map_add' s t := by
    change e.hom.app ⊤ (pullbackGlobalSections (translate X x).left M
      ((show Γ(M, ⊤) from s) + (show Γ(M, ⊤) from t))) = _
    rw [map_add, map_add]
    rfl
  map_smul' c s := by
    change e.hom.app ⊤ (pullbackGlobalSections (translate X x).left M
      (scalars X c • (show Γ(M, ⊤) from s))) = scalars X c •
        e.hom.app ⊤ (pullbackGlobalSections (translate X x).left M (show Γ(M, ⊤) from s))
    rw [SectionsEqualizer.pullbackGlobalSections_smul, appTop_translate_scalars,
      Scheme.Modules.Hom.app_smul]

omit [IsAbelianVariety ℂ X] in
theorem translates_transOp (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (e : (Scheme.Modules.pullback (translate X x).left).obj M ≅ N) :
    Translates x (transOp x e) := by
  intro s
  have hM : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property M :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ M)
  have hN : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property N :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ N)
  have hP : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X x).left).obj M) := isInvertible_pullbackObj _ M
  exact (Stacks.Divisors.zeroScheme_congr_iso e _).trans
    (Stacks.Divisors.zeroScheme_pullback (translate X x).left M (show Γ(M, ⊤) from s))

/-- The operator induced on `H⁰` by an isomorphism `M ≅ N`. -/
noncomputable def isoOp (e : M ≅ N) : H0 X M →ₗ[ℂ] H0 X N where
  toFun s := e.hom.app ⊤ (show Γ(M, ⊤) from s)
  map_add' s t := by
    change e.hom.app ⊤ ((show Γ(M, ⊤) from s) + (show Γ(M, ⊤) from t)) = _
    rw [map_add]
    rfl
  map_smul' c s := by
    change e.hom.app ⊤ (scalars X c • (show Γ(M, ⊤) from s)) =
      scalars X c • e.hom.app ⊤ (show Γ(M, ⊤) from s)
    rw [Scheme.Modules.Hom.app_smul]

theorem translates_isoOp (e : M ≅ N) : Translates 1 (isoOp e) := by
  intro s
  have hM : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property M :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ M)
  have hN : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property N :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ N)
  rw [KL.translate_one, Over.id_left, Scheme.IdealSheafData.comap_id]
  exact Stacks.Divisors.zeroScheme_congr_iso e (show Γ(M, ⊤) from s)

/-! ### Translation systems and the pairing -/

variable (X) in
/-- **A translation system** on `M` over a subgroup `H` of the `ℂ`-points: for every `x ∈ H` an
endomorphism of `H⁰(X, M)` covering the translation by `x`. -/
structure TransSystem (M : X.left.Modules) (H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) where
  /-- The operator `U x`. -/
  toFun : H → Module.End ℂ (H0 X M)
  /-- `U x` covers the translation by `x`. -/
  translates : ∀ x : H, Translates (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (toFun x)

variable {H : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)}

/-- **Existence.** Over a subgroup of `K(M)` there is a translation system. -/
theorem nonempty_transSystem (hH : H ≤ IncidenceAction.klSubgroup X M) :
    Nonempty (TransSystem X M H) := by
  have : ∀ x : H, ∃ A : Module.End ℂ (H0 X M),
      Translates (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) A := fun x => by
    obtain ⟨e⟩ := (hH x.2 : (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) ∈ KL.kernelSet X M)
    exact ⟨transOp _ e, translates_transOp _ e⟩
  choose U hU using this
  exact ⟨⟨U, hU⟩⟩

namespace TransSystem

variable (S : TransSystem X M H)

/-- A translation system is a linear projective system. -/
noncomputable def toLin : LinSystem (Additive H) (H0 X M) where
  toFun a := S.toFun a.toMul
  injective a := (S.translates _).injective
  defect a b := by
    have h1 := (S.translates b.toMul).comp (S.translates a.toMul)
    have h2 := S.translates (a + b).toMul
    have he : ((b.toMul : H) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) * (a.toMul : H) =
        ((a + b).toMul : H) := by
      rw [toMul_add, Subgroup.coe_mul, mul_comm]
    rw [he] at h1
    obtain ⟨c, hc⟩ := h1.exists_eq_smul h2
    by_cases hc0 : c = 0
    · refine ⟨1, fun s => ?_⟩
      have hs : s = 0 := h1.injective (by rw [hc, hc0, zero_smul, map_zero])
      rw [hs, map_zero, map_zero, map_zero, smul_zero]
    · exact ⟨Units.mk0 c hc0, hc⟩

variable [Nontrivial (H0 X M)]

/-- **The commutator pairing of a translation system.** -/
noncomputable def pairing : AltPairing (Additive H) := S.toLin.pairing

/-- `U y ∘ U x = e(x, y) • U x ∘ U y`. -/
theorem pairing_apply (x y : H) (s : H0 X M) :
    S.toFun y (S.toFun x s) =
      ((S.pairing (Additive.ofMul x) (Additive.ofMul y) : ℂˣ) : ℂ) • S.toFun x (S.toFun y s) :=
  S.toLin.pairing_apply (Additive.ofMul x) (Additive.ofMul y) s

/-- **The pairing does not depend on the translation system.** -/
theorem pairing_eq (S' : TransSystem X M H) (a b : Additive H) :
    S'.pairing a b = S.pairing a b :=
  S.toLin.pairing_eq_of_scalar S'.toLin
    (fun a => (S'.translates a.toMul).exists_eq_smul (S.translates a.toMul)) a b

/-- **(P4.)** If the zero scheme of a nonzero section is invariant under `x` and `y`, then
`e(x, y) = 1`. -/
theorem pairing_eq_one_of_invariant {s : H0 X M} (hs : s ≠ 0) {x y : H}
    (hx : (zeroIdeal s).comap (translate X (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left = zeroIdeal s)
    (hy : (zeroIdeal s).comap (translate X (y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left = zeroIdeal s) :
    S.pairing (Additive.ofMul x) (Additive.ofMul y) = 1 :=
  S.toLin.pairing_eq_one_of_eigen hs
    (exists_eq_smul_of_zeroIdeal_eq ((S.translates x s).trans hx))
    (exists_eq_smul_of_zeroIdeal_eq ((S.translates y s).trans hy))

/-- **(P3.)** If some linear map `H⁰(M) → H⁰(N)` covers a translation (for instance
`N ≅ M`, or `N ≅ t_z^* M`), translation systems on `M` and on `N` have the same pairing. -/
theorem pairing_eq_of_translates [Nontrivial (H0 X N)] (S' : TransSystem X N H)
    {z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {T : H0 X M →ₗ[ℂ] H0 X N} (hT : Translates z T)
    (a b : Additive H) : S'.pairing a b = S.pairing a b :=
  S.toLin.pairing_eq_of_intertwine S'.toLin T hT.injective (fun a => by
    have h1 := hT.comp (S'.translates a.toMul)
    have h2 := (S.translates a.toMul).comp hT
    rw [mul_comm] at h2
    exact h1.exists_eq_smul h2) a b

end TransSystem

variable (M) in
/-- **The commutator pairing `e_M`** on a subgroup `H` of `K(M)`, when `H⁰(X, M) ≠ 0`:
`U_y U_x = e_M(x, y) U_x U_y` for operators `U_x` on `H⁰(X, M)` covering the translations. -/
noncomputable def commPairing [Nontrivial (H0 X M)] (hH : H ≤ IncidenceAction.klSubgroup X M) :
    AltPairing (Additive H) :=
  (Classical.choice (nonempty_transSystem hH)).pairing

theorem commPairing_eq [Nontrivial (H0 X M)] (hH : H ≤ IncidenceAction.klSubgroup X M)
    (S : TransSystem X M H) (a b : Additive H) : commPairing M hH a b = S.pairing a b :=
  S.pairing_eq _ a b

/-! ### Tensor products -/

section Tensor

open Opposite

variable {M₁ M₂ : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left M₁]
  [Stacks.Ample.IsInvertibleModule X.left M₂]

/-- The product of sections, `H⁰(M₁) × H⁰(M₂) → H⁰(M₁ ⊗ M₂)`. -/
noncomputable def mulSec : H0 X M₁ →ₗ[ℂ] H0 X M₂ →ₗ[ℂ] H0 X (tens X.left M₁ M₂) :=
  LinearMap.mk₂ ℂ (fun s t => Stacks.SheafOfModules.tensorSectionsAt X.left.sheaf.obj
      X.left.ringCatSheaf.property (op ⊤) M₁ M₂ (show Γ(M₁, ⊤) from s) (show Γ(M₂, ⊤) from t))
    (fun _ _ _ => Stacks.SheafOfModules.TwistAction.tensorSectionsAt_add_left _ _ _ _ _ _ _ _)
    (fun c _ _ => Stacks.AlgebraicGeometry.GradedAlgebraTwist.tensorSectionsAt_smul_left _ _ _ _ _
      (scalars X c) _ _)
    (fun _ _ _ => Stacks.SheafOfModules.TwistAction.tensorSectionsAt_add_right _ _ _ _ _ _ _ _)
    (fun c _ _ => Stacks.AlgebraicGeometry.GradedAlgebraTwist.tensorSectionsAt_smul_right _ _ _ _ _
      (scalars X c) _ _)

theorem nonvanishingLocus_nonempty {s : H0 X M} (hs : s ≠ 0) :
    (Stacks.Ample.nonvanishingLocus M (show Γ(M, ⊤) from s)).Nonempty := by
  have hM : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property M :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ M)
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  apply hs
  apply eq_zero_of_zeroIdeal_eq_bot
  have : IsIntegral X.left := inferInstance
  refine Scheme.IdealSheafData.support_eq_top_iff.1 (top_le_iff.1 fun x _ => ?_)
  by_contra hx
  have : x ∈ Stacks.Ample.nonvanishingLocus M (show Γ(M, ⊤) from s) :=
    (AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M _ x).2 hx
  rw [hne] at this
  exact this

/-- The product of two nonzero sections is nonzero. -/
theorem mulSec_eq_zero {s : H0 X M₁} {t : H0 X M₂} (h : mulSec s t = 0) : s = 0 ∨ t = 0 := by
  by_contra hne
  rw [not_or] at hne
  have : IsIntegral X.left := inferInstance
  have h1 := Stacks.SectionProduct.nonvanishingLocus_tensorSectionsAt M₁ M₂
    (show Γ(M₁, ⊤) from s) (show Γ(M₂, ⊤) from t)
  have h2 : Stacks.Ample.nonvanishingLocus (tens X.left M₁ M₂)
      (show Γ(tens X.left M₁ M₂, ⊤) from mulSec s t) = ∅ := by
    rw [h]
    exact Stacks.Ample.nonvanishingLocus_zero _
  have h3 := nonempty_preirreducible_inter
    (Stacks.NonvanishingOpen.nonvanishingOpen X.left M₁ (show Γ(M₁, ⊤) from s)).isOpen
    (Stacks.NonvanishingOpen.nonvanishingOpen X.left M₂ (show Γ(M₂, ⊤) from t)).isOpen
    (nonvanishingLocus_nonempty hne.1) (nonvanishingLocus_nonempty hne.2)
  have h4 : Stacks.Ample.nonvanishingLocus M₁ (show Γ(M₁, ⊤) from s) ∩
      Stacks.Ample.nonvanishingLocus M₂ (show Γ(M₂, ⊤) from t) = ∅ := h1.symm.trans h2
  rw [Set.nonempty_iff_ne_empty] at h3
  exact h3 h4

instance nontrivial_H0_tens [Nontrivial (H0 X M₁)] [Nontrivial (H0 X M₂)] :
    Nontrivial (H0 X (tens X.left M₁ M₂)) := by
  obtain ⟨s, hs⟩ := exists_ne (0 : H0 X M₁)
  obtain ⟨t, ht⟩ := exists_ne (0 : H0 X M₂)
  exact ⟨⟨mulSec s t, 0, fun h => (mulSec_eq_zero h).elim hs ht⟩⟩

/-- The isomorphism `t_x^*(M₁ ⊗ M₂) ≅ M₁ ⊗ M₂` built from `t_x^* M₁ ≅ M₁` and
`t_x^* M₂ ≅ M₂`. -/
noncomputable def tensIso (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (e₁ : (Scheme.Modules.pullback (translate X x).left).obj M₁ ≅ M₁)
    (e₂ : (Scheme.Modules.pullback (translate X x).left).obj M₂ ≅ M₂) :
    (Scheme.Modules.pullback (translate X x).left).obj (tens X.left M₁ M₂) ≅ tens X.left M₁ M₂ :=
  Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (translate X x).left M₁ M₂ ≪≫
    tensCongr e₁ e₂

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left M₁]
  [Stacks.Ample.IsInvertibleModule X.left M₂] in
theorem transOp_tensIso (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (e₁ : (Scheme.Modules.pullback (translate X x).left).obj M₁ ≅ M₁)
    (e₂ : (Scheme.Modules.pullback (translate X x).left).obj M₂ ≅ M₂) (s : H0 X M₁)
    (t : H0 X M₂) :
    transOp x (tensIso x e₁ e₂) (mulSec s t) = mulSec (transOp x e₁ s) (transOp x e₂ t) := by
  have h1 := Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt
    (translate X x).left M₁ M₂ (show Γ(M₁, ⊤) from s) (show Γ(M₂, ⊤) from t)
  have h2 := tensCongr_hom_app e₁ e₂
    (pullbackGlobalSections (translate X x).left M₁ (show Γ(M₁, ⊤) from s))
    (pullbackGlobalSections (translate X x).left M₂ (show Γ(M₂, ⊤) from t))
  exact (congrArg _ h1).trans h2

/-- `K(M₁) ∩ K(M₂) ⊆ K(M₁ ⊗ M₂)`. -/
theorem le_klSubgroup_tens (h₁ : H ≤ IncidenceAction.klSubgroup X M₁)
    (h₂ : H ≤ IncidenceAction.klSubgroup X M₂) :
    H ≤ IncidenceAction.klSubgroup X (tens X.left M₁ M₂) := by
  intro x hx
  obtain ⟨e₁⟩ := (h₁ hx : x ∈ KL.kernelSet X M₁)
  obtain ⟨e₂⟩ := (h₂ hx : x ∈ KL.kernelSet X M₂)
  exact ⟨tensIso x e₁ e₂⟩

/-- **`e_{M₁ ⊗ M₂} = e_{M₁} · e_{M₂}`** on a subgroup of `K(M₁) ∩ K(M₂)`. -/
theorem TransSystem.pairing_tens [Nontrivial (H0 X M₁)] [Nontrivial (H0 X M₂)]
    (h₁ : H ≤ IncidenceAction.klSubgroup X M₁) (h₂ : H ≤ IncidenceAction.klSubgroup X M₂)
    (S₁ : TransSystem X M₁ H) (S₂ : TransSystem X M₂ H)
    (S : TransSystem X (tens X.left M₁ M₂) H) (a b : Additive H) :
    S.pairing a b = S₁.pairing a b * S₂.pairing a b :=
  LinSystem.pairing_eq_mul_of_bilinear S.toLin S₁.toLin S₂.toLin mulSec
    (fun _ _ => mulSec_eq_zero) (fun a => by
      obtain ⟨e₁⟩ := (h₁ a.toMul.2 : (a.toMul : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) ∈ KL.kernelSet X M₁)
      obtain ⟨e₂⟩ := (h₂ a.toMul.2 : (a.toMul : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) ∈ KL.kernelSet X M₂)
      obtain ⟨c, hc⟩ := (S.translates a.toMul).exists_eq_smul
        (translates_transOp _ (tensIso _ e₁ e₂))
      obtain ⟨d₁, hd₁⟩ := (translates_transOp _ e₁).exists_eq_smul (S₁.translates a.toMul)
      obtain ⟨d₂, hd₂⟩ := (translates_transOp _ e₂).exists_eq_smul (S₂.translates a.toMul)
      refine ⟨c * d₁ * d₂, fun s₁ s₂ => ?_⟩
      change S.toFun a.toMul (mulSec s₁ s₂) =
        (c * d₁ * d₂) • mulSec (S₁.toFun a.toMul s₁) (S₂.toFun a.toMul s₂)
      rw [hc, transOp_tensIso, hd₁, hd₂, LinearMap.map_smul₂, map_smul, smul_smul, smul_smul,
        mul_assoc]) a b

end Tensor

/-! ### The pairing `e_M`: invariance, products, powers -/

section Properties

variable {M₁ M₂ : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left M₁]
  [Stacks.Ample.IsInvertibleModule X.left M₂]

/-- A space of sections receiving an operator that covers a translation is nonzero. -/
theorem Translates.nontrivial [Nontrivial (H0 X M)] {z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X}
    {T : H0 X M →ₗ[ℂ] H0 X N} (hT : Translates z T) : Nontrivial (H0 X N) := by
  obtain ⟨s, hs⟩ := exists_ne (0 : H0 X M)
  exact ⟨⟨T s, 0, fun h => hs (hT.injective (by rw [h, map_zero]))⟩⟩

/-- **(P3.)** `e_N = e_M` when some linear map `H⁰(M) → H⁰(N)` covers a translation: for
`N ≅ M` (`translates_isoOp`) and for `N ≅ t_z^* M` (`translates_transOp`). -/
theorem commPairing_eq_of_translates [Nontrivial (H0 X M)] [Nontrivial (H0 X N)]
    (hM : H ≤ IncidenceAction.klSubgroup X M) (hN : H ≤ IncidenceAction.klSubgroup X N)
    {z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {T : H0 X M →ₗ[ℂ] H0 X N} (hT : Translates z T)
    (a b : Additive H) : commPairing N hN a b = commPairing M hM a b :=
  TransSystem.pairing_eq_of_translates _ _ hT a b

/-- **(P4.)** If the zero scheme of a nonzero section of `M` is invariant under the
translations by `x` and `y`, then `e_M(x, y) = 1`. -/
theorem commPairing_eq_one_of_invariant [Nontrivial (H0 X M)]
    (hM : H ≤ IncidenceAction.klSubgroup X M) {s : H0 X M} (hs : s ≠ 0) {x y : H}
    (hx : (zeroIdeal s).comap (translate X (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left = zeroIdeal s)
    (hy : (zeroIdeal s).comap (translate X (y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left = zeroIdeal s) :
    commPairing M hM (Additive.ofMul x) (Additive.ofMul y) = 1 :=
  TransSystem.pairing_eq_one_of_invariant _ hs hx hy

/-- **`e_{M₁ ⊗ M₂} = e_{M₁} · e_{M₂}`** on a subgroup of `K(M₁) ∩ K(M₂)`. -/
theorem commPairing_tens [Nontrivial (H0 X M₁)] [Nontrivial (H0 X M₂)]
    (h₁ : H ≤ IncidenceAction.klSubgroup X M₁) (h₂ : H ≤ IncidenceAction.klSubgroup X M₂)
    (a b : Additive H) :
    commPairing (tens X.left M₁ M₂) (le_klSubgroup_tens h₁ h₂) a b =
      commPairing M₁ h₁ a b * commPairing M₂ h₂ a b :=
  TransSystem.pairing_tens h₁ h₂ _ _ _ a b

/-- `M^{⊗ (k + 1)}`, by iterated tensor products. -/
noncomputable def tensNat (M : X.left.Modules) : ℕ → X.left.Modules
  | 0 => M
  | k + 1 => tens X.left (tensNat M k) M

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left M] in
theorem tensNat_zero : tensNat M 0 = M := rfl

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left M] in
theorem tensNat_succ (k : ℕ) : tensNat M (k + 1) = tens X.left (tensNat M k) M := rfl

instance isInvertibleModule_tensNat (k : ℕ) :
    Stacks.Ample.IsInvertibleModule X.left (tensNat M k) := by
  induction k with
  | zero => exact ‹Stacks.Ample.IsInvertibleModule X.left M›
  | succ k ih => exact KernelsDet.isInvertibleModule_tens _ _

instance nontrivial_H0_tensNat [Nontrivial (H0 X M)] (k : ℕ) :
    Nontrivial (H0 X (tensNat M k)) := by
  induction k with
  | zero => exact ‹Nontrivial (H0 X M)›
  | succ k ih => exact nontrivial_H0_tens

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `[M^{⊗ (k + 1)}] = (k + 1) [M]`. -/
theorem cls_tensNat (k : ℕ) :
    ExceptionalCurveContraction.cls (tensNat M k) =
      (k + 1) • ExceptionalCurveContraction.cls M := by
  induction k with
  | zero => rw [zero_add, one_smul]; rfl
  | succ k ih =>
    refine (KernelsDet.cls_tens (tensNat M k) M).trans ?_
    rw [ih]
    exact (succ_nsmul _ _).symm

/-- `K(M) ⊆ K(M^{⊗ (k + 1)})`. -/
theorem le_klSubgroup_tensNat (h : H ≤ IncidenceAction.klSubgroup X M) (k : ℕ) :
    H ≤ IncidenceAction.klSubgroup X (tensNat M k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact le_klSubgroup_tens ih h

/-- **(P2.) `e_{M^{⊗ (k + 1)}} = e_M ^ (k + 1)`** on a subgroup of `K(M)`. -/
theorem commPairing_tensNat [Nontrivial (H0 X M)] (h : H ≤ IncidenceAction.klSubgroup X M)
    (k : ℕ) (a b : Additive H) :
    commPairing (tensNat M k) (le_klSubgroup_tensNat h k) a b = commPairing M h a b ^ (k + 1) := by
  induction k with
  | zero => rw [zero_add, pow_one]; rfl
  | succ k ih =>
    rw [pow_succ, ← ih]
    exact commPairing_tens (le_klSubgroup_tensNat h k) h a b

/-- `K(M) ⊆ K(t_z^* M)`: translations commute. -/
theorem le_klSubgroup_pullback (h : H ≤ IncidenceAction.klSubgroup X M)
    (z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    [Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X z).left).obj M)] :
    H ≤ IncidenceAction.klSubgroup X ((Scheme.Modules.pullback (translate X z).left).obj M) := by
  intro x hx
  obtain ⟨e⟩ := (h hx : x ∈ KL.kernelSet X M)
  have hcomm : (translate X x).left ≫ (translate X z).left =
      (translate X z).left ≫ (translate X x).left := by
    rw [← Over.comp_left, ← Over.comp_left, KL.translate_comp_translate,
      KL.translate_comp_translate, mul_comm]
  exact ⟨(Scheme.Modules.pullbackComp (translate X x).left (translate X z).left).app M ≪≫
    eqToIso (by rw [hcomm]) ≪≫
    ((Scheme.Modules.pullbackComp (translate X z).left (translate X x).left).app M).symm ≪≫
    (Scheme.Modules.pullback (translate X z).left).mapIso e⟩

/-- **(P3, translation.) `e_{t_z^* M} = e_M`** on a subgroup of `K(M)`. -/
theorem commPairing_pullback [Nontrivial (H0 X M)] (h : H ≤ IncidenceAction.klSubgroup X M)
    (z : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    [Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X z).left).obj M)]
    [Nontrivial (H0 X ((Scheme.Modules.pullback (translate X z).left).obj M))]
    (a b : Additive H) :
    commPairing ((Scheme.Modules.pullback (translate X z).left).obj M)
      (le_klSubgroup_pullback h z) a b = commPairing M h a b :=
  commPairing_eq_of_translates h _ (translates_transOp z (Iso.refl _)) a b

/-- **(P3, isomorphism.) `e_N = e_M`** for `N ≅ M`. -/
theorem commPairing_congr [Nontrivial (H0 X M)] [Nontrivial (H0 X N)] (e : M ≅ N)
    (hM : H ≤ IncidenceAction.klSubgroup X M) (hN : H ≤ IncidenceAction.klSubgroup X N)
    (a b : Additive H) : commPairing N hN a b = commPairing M hM a b :=
  commPairing_eq_of_translates hM hN (translates_isoOp e) a b

end Properties

/-! ### Restriction to a smaller subgroup, and the pairing on `K(M)` -/

section Restrict

variable {H' : Subgroup (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)}

/-- The restriction of a translation system to a smaller subgroup. -/
noncomputable def TransSystem.restrict (S : TransSystem X M H') (h : H ≤ H') :
    TransSystem X M H where
  toFun x := S.toFun (Subgroup.inclusion h x)
  translates x := S.translates (Subgroup.inclusion h x)

theorem TransSystem.pairing_restrict [Nontrivial (H0 X M)] (S : TransSystem X M H')
    (h : H ≤ H') (a b : Additive H) :
    (S.restrict h).pairing a b = S.pairing (Additive.ofMul (Subgroup.inclusion h a.toMul))
      (Additive.ofMul (Subgroup.inclusion h b.toMul)) := by
  obtain ⟨s, hs⟩ := exists_ne (0 : H0 X M)
  exact (S.restrict h).toLin.pairing_unique hs (S.pairing_apply _ _ s)

/-- **`e_M` on a smaller subgroup is the restriction of `e_M`.** -/
theorem commPairing_inclusion [Nontrivial (H0 X M)] (h : H ≤ H')
    (hH' : H' ≤ IncidenceAction.klSubgroup X M) (a b : Additive H) :
    commPairing M (h.trans hH') a b =
      commPairing M hH' (Additive.ofMul (Subgroup.inclusion h a.toMul))
        (Additive.ofMul (Subgroup.inclusion h b.toMul)) := by
  obtain ⟨S⟩ := nonempty_transSystem hH'
  rw [commPairing_eq (h.trans hH') (S.restrict h), commPairing_eq hH' S]
  exact S.pairing_restrict h a b

variable (X M) in
/-- **The commutator pairing on `K(M)`**, for `H⁰(X, M) ≠ 0`. -/
noncomputable abbrev klPairing [Nontrivial (H0 X M)] :
    AltPairing (Additive (IncidenceAction.klSubgroup X M)) :=
  commPairing M (le_refl (IncidenceAction.klSubgroup X M))

end Restrict

/-! ### The form used in T2 -/

section Invariant

/-- `K(M) ⊆ K(N)` for `N ≅ M`. -/
theorem le_klSubgroup_congr (e : M ≅ N) (h : H ≤ IncidenceAction.klSubgroup X M) :
    H ≤ IncidenceAction.klSubgroup X N := by
  intro x hx
  obtain ⟨e'⟩ := (h hx : x ∈ KL.kernelSet X M)
  exact ⟨(Scheme.Modules.pullback (translate X x).left).mapIso e.symm ≪≫ e' ≪≫ e⟩

/-- **(T2, the case `k′ = 1`.)** If `N ≅ t_w^* M` has a nonzero section with `H`-invariant zero
scheme, then `e_M = 1` on `H`. -/
theorem commPairing_eq_one_of_invariant_pullback [Nontrivial (H0 X M)]
    (hH : H ≤ IncidenceAction.klSubgroup X M) (w : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (e : (Scheme.Modules.pullback (translate X w).left).obj M ≅ N) {s : H0 X N} (hs : s ≠ 0)
    (hinv : ∀ x : H,
      (zeroIdeal s).comap (translate X (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left = zeroIdeal s)
    (a b : Additive H) : commPairing M hH a b = 1 := by
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X w).left).obj M) := isInvertible_pullbackObj _ M
  have : Nontrivial (H0 X N) := ⟨⟨s, 0, hs⟩⟩
  have hN : H ≤ IncidenceAction.klSubgroup X N :=
    le_klSubgroup_congr e (le_klSubgroup_pullback hH w)
  rw [← commPairing_eq_of_translates hH hN (translates_transOp w e) a b]
  exact commPairing_eq_one_of_invariant hN hs (hinv a.toMul) (hinv b.toMul)

/-- **(T2.)** If `N ≅ M^{⊗ (k + 1)} ⊗ t_w^* M` has a nonzero section whose zero scheme is
invariant under `H ≤ K(M)`, then `e_M ^ (k + 2) = 1` on `H`. -/
theorem commPairing_pow_eq_one_of_invariant [Nontrivial (H0 X M)]
    (hH : H ≤ IncidenceAction.klSubgroup X M) (k : ℕ) (w : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (e : tens X.left (tensNat M k) ((Scheme.Modules.pullback (translate X w).left).obj M) ≅ N)
    {s : H0 X N} (hs : s ≠ 0)
    (hinv : ∀ x : H,
      (zeroIdeal s).comap (translate X (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)).left = zeroIdeal s)
    (a b : Additive H) : commPairing M hH a b ^ (k + 2) = 1 := by
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X w).left).obj M) := isInvertible_pullbackObj _ M
  have : Nontrivial (H0 X ((Scheme.Modules.pullback (translate X w).left).obj M)) :=
    (translates_transOp w (Iso.refl _)).nontrivial
  have : Nontrivial (H0 X N) := ⟨⟨s, 0, hs⟩⟩
  have h12 := le_klSubgroup_tens (le_klSubgroup_tensNat hH k) (le_klSubgroup_pullback hH w)
  have hN : H ≤ IncidenceAction.klSubgroup X N := le_klSubgroup_congr e h12
  have h1 : commPairing N hN a b = 1 :=
    commPairing_eq_one_of_invariant hN hs (hinv a.toMul) (hinv b.toMul)
  rw [commPairing_congr e h12 hN,
    commPairing_tens (le_klSubgroup_tensNat hH k) (le_klSubgroup_pullback hH w),
    commPairing_tensNat hH k, commPairing_pullback hH w] at h1
  rw [pow_succ]
  exact h1

end Invariant

end Geometry

end AbelianPetri.Spectral.KInv
