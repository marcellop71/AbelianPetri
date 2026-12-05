/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.TranslateUnique
import AbelianPetri.Spectral.GenericOver
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections

/-!
# Automorphisms of `ℂ` over a subfield acting on an abelian variety with a linear system

`X` a group object over `ℂ`, `L` a sheaf on `X`, `b` finitely many global sections of `L`.
`GaloisData X L b` is a subfield `k₁` of `ℂ` and, for every `σ ∈ Aut(ℂ/k₁)`, an endomorphism
`Θ σ` of the scheme `X` over `Spec σ` (not over `Spec ℂ`), with `Θ 1 = 𝟙`,
`Θ (σ τ) = Θ σ ≫ Θ τ`, an endomorphism `Θ₂ σ` of `X × X` commuting with the projections and
the group law, `(Θ σ)^* L ≅ L` (existence only), and: `Θ σ` maps the zeros of `∑ σ(cᵢ) bᵢ`
into the zeros of `∑ cᵢ bᵢ`. No model over `k₁`, no sheaf isomorphism as data and no condition
on sections enter the structure. It is constructed in `Spectral/GaloisModel.lean`.

## What is proved, from the structure

* `ΘIso`: `Θ σ` is an isomorphism, with inverse `Θ σ⁻¹`.
* `act`, `mulAction`, `act_one`, `act_mul`: `σ • a = Spec σ ≫ a ≫ Θ σ⁻¹` is a group action of
  `Aut(ℂ/k₁)` on the `ℂ`-points `𝟙_ ⟶ X`; `pointOf_act`: its closed point.
* `act_mul_point`, `act_one_point`, `act_inv_point`, `mulDistribMulAction`, `actEquiv`: the
  action is by automorphisms of the group `X(ℂ)`.
* `mem_support_iff`, `pointOf_act_mem_support_iff`: `σ • Z(∑ cᵢ bᵢ) = Z(∑ σ(cᵢ) bᵢ)`, on all
  points and on `ℂ`-points.
* `translate_act_comp`, `act_comp_translate`: `t_{σ • a} ≫ Θ σ = Θ σ ≫ t_a`, and
  `σ • (x + a) = σ • x + σ • a`.
* `act_mem_kernelSet_iff`, `act_mem_klSubgroup_iff`: `K(L)` is preserved.
* `stab`, `finiteIndex_stab`, `finiteIndex_stab_of_mul_mem`, `finiteIndex_stab_of_invariant`:
  a point whose conjugates lie in a finite set (for instance in `a + K(L)`) has a stabiliser
  of finite index; `isAlgebraic_of_fixed`: a complex number fixed by a subgroup of finite index
  is algebraic over `k₁`.
* `pullbackSections_bijective`, `pullbackSections_smul`, `rank_pullbackSections`,
  `exists_ne_zero_pullbackSections_iff`: for every sheaf `F` on `X`, pull-back of sections
  `Γ(F) ⟶ Γ((Θ σ)^* F)` is a `σ`-semilinear bijection, so `h⁰` is the same.

* `restrict`, `restrict_act`: the same data over a larger subfield `k' ⊇ k₁`, for the subgroup
  `Aut(ℂ/k')`; so `isAlgebraic_of_fixed` applies over `k₁(y₁, …, y_p)` and its closure.

## What is not proved

* That the points of `K(L)` are fixed by `Aut(ℂ/k₁)` when `k₁` is algebraically closed (true;
  it needs coordinates on a model). Only: they have stabilisers of finite index, given that
  `K(L)` is finite.
* `(Θ σ)^* F ≅ F` for sheaves `F` other than `L`: it is not part of the interface.
* `rank_pullbackSections` is stated for the `ℂ`-structure `Module.compHom _ (scalars X)` on
  `Γ(F, ⊤)`, not for `cohomologyOverField ℂ X.hom F 0`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral

/-! ### `Spec` of an automorphism of `ℂ` -/

/-- `Spec σ : Spec ℂ ⟶ Spec ℂ` for a ring endomorphism `σ` of `ℂ`. -/
noncomputable def specRing (σ : ℂ →+* ℂ) : Spec (.of ℂ) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom σ)

/-- `Spec σ` for an automorphism `σ` of `ℂ` over a subfield. -/
noncomputable def specAut {k₁ : Subfield ℂ} (σ : ℂ ≃ₐ[k₁] ℂ) : Spec (.of ℂ) ⟶ Spec (.of ℂ) :=
  specRing (σ : ℂ →+* ℂ)

theorem specAut_one {k₁ : Subfield ℂ} : specAut (1 : ℂ ≃ₐ[k₁] ℂ) = 𝟙 _ :=
  Spec.map_id _

theorem specAut_mul {k₁ : Subfield ℂ} (σ τ : ℂ ≃ₐ[k₁] ℂ) :
    specAut (σ * τ) = specAut σ ≫ specAut τ :=
  Spec.map_comp (CommRingCat.ofHom (τ : ℂ →+* ℂ)) (CommRingCat.ofHom (σ : ℂ →+* ℂ))

theorem specAut_inv_comp {k₁ : Subfield ℂ} (σ : ℂ ≃ₐ[k₁] ℂ) :
    specAut σ⁻¹ ≫ specAut σ = 𝟙 _ := by
  rw [← specAut_mul, inv_mul_cancel, specAut_one]

theorem specAut_comp_inv {k₁ : Subfield ℂ} (σ : ℂ ≃ₐ[k₁] ℂ) :
    specAut σ ≫ specAut σ⁻¹ = 𝟙 _ := by
  rw [← specAut_mul, mul_inv_cancel, specAut_one]

/-- A morphism `θ` of `X` over `Spec σ` acts on the scalars by `σ`. -/
theorem appTop_scalars (X : Over (Spec (.of ℂ))) (θ : X.left ⟶ X.left) (σ : ℂ →+* ℂ)
    (hθ : θ ≫ X.hom = X.hom ≫ specRing σ) (c : ℂ) :
    θ.appTop (scalars X c) = scalars X (σ c) := by
  have h1 : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop ≫ θ.appTop =
      CommRingCat.ofHom σ ≫ (Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, hθ, Scheme.Hom.comp_appTop, specRing,
      ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg (fun f => f.hom c) h1

/-! ### The interface -/

/-- **Galois data** for an abelian variety `X` over `ℂ`, an invertible sheaf `L` and sections
`b` of `L`: a subfield `k₁` of `ℂ` and, for every `σ ∈ Aut(ℂ/k₁)`, an endomorphism `Θ σ` of the
scheme `X` lying over `Spec σ` (it is NOT a morphism over `Spec ℂ`), functorial in `σ`,
compatible with the group law, with `(Θ σ)^* L ≅ L`, and such that `Θ σ` maps the zeros of
`∑ σ(cᵢ) bᵢ` to zeros of `∑ cᵢ bᵢ`. -/
structure GaloisData (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules) {n : ℕ}
    (b : Fin n → Γ(L, ⊤)) where
  /-- The field of definition. -/
  k₁ : Subfield ℂ
  /-- The semilinear automorphism of `X` attached to `σ`. -/
  Θ : (ℂ ≃ₐ[k₁] ℂ) → (X.left ⟶ X.left)
  Θ_hom : ∀ σ, Θ σ ≫ X.hom = X.hom ≫ specAut σ
  Θ_one : Θ 1 = 𝟙 X.left
  Θ_mul : ∀ σ τ, Θ (σ * τ) = Θ σ ≫ Θ τ
  /-- The semilinear automorphism of `X × X` attached to `σ`. -/
  Θ₂ : (ℂ ≃ₐ[k₁] ℂ) → ((X ⊗ X).left ⟶ (X ⊗ X).left)
  Θ₂_fst : ∀ σ, Θ₂ σ ≫ (fst X X).left = (fst X X).left ≫ Θ σ
  Θ₂_snd : ∀ σ, Θ₂ σ ≫ (snd X X).left = (snd X X).left ≫ Θ σ
  Θ₂_mul : ∀ σ, Θ₂ σ ≫ μ[X].left = μ[X].left ≫ Θ σ
  iso : ∀ σ, Nonempty ((Scheme.Modules.pullback (Θ σ)).obj L ≅ L)
  map_support : ∀ (σ : ℂ ≃ₐ[k₁] ℂ) (c : Fin n → ℂ) (x : X.left),
    x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L
      (GenericAlg.comb b fun i => σ (c i))).support →
    Θ σ x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).support

namespace GaloisData

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules} {n : ℕ}
  {b : Fin n → Γ(L, ⊤)} (G : GaloisData X L b)

/-- The group `Aut(ℂ/k₁)`. -/
abbrev Gal : Type := ℂ ≃ₐ[G.k₁] ℂ

theorem Θ_inv_comp (σ : G.Gal) : G.Θ σ⁻¹ ≫ G.Θ σ = 𝟙 _ := by
  rw [← G.Θ_mul, inv_mul_cancel, G.Θ_one]

theorem Θ_comp_inv (σ : G.Gal) : G.Θ σ ≫ G.Θ σ⁻¹ = 𝟙 _ := by
  rw [← G.Θ_mul, mul_inv_cancel, G.Θ_one]

/-- `Θ σ` as an isomorphism of schemes. -/
@[simps]
noncomputable def ΘIso (σ : G.Gal) : X.left ≅ X.left where
  hom := G.Θ σ
  inv := G.Θ σ⁻¹
  hom_inv_id := G.Θ_comp_inv σ
  inv_hom_id := G.Θ_inv_comp σ

instance (σ : G.Gal) : IsIso (G.Θ σ) := (G.ΘIso σ).isIso_hom

theorem Θ_inv_apply (σ : G.Gal) (x : X.left) : G.Θ σ⁻¹ (G.Θ σ x) = x := by
  rw [← Scheme.Hom.comp_apply, G.Θ_comp_inv]
  rfl

theorem Θ_apply_inv (σ : G.Gal) (x : X.left) : G.Θ σ (G.Θ σ⁻¹ x) = x := by
  rw [← Scheme.Hom.comp_apply, G.Θ_inv_comp]
  rfl

/-! ### Zero sets -/

/-- **Zero sets.** `x` is a zero of `∑ σ(cᵢ) bᵢ` iff `Θ σ x` is a zero of `∑ cᵢ bᵢ`. -/
theorem mem_support_iff (σ : G.Gal) (c : Fin n → ℂ) (x : X.left) :
    x ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L
      (GenericAlg.comb b fun i => σ (c i))).support ↔
    G.Θ σ x ∈
      (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).support := by
  refine ⟨G.map_support σ c x, fun h => ?_⟩
  have h2 := G.map_support σ⁻¹ (fun i => σ (c i)) (G.Θ σ x)
  have h3 : (fun i => σ⁻¹ (σ (c i))) = c := funext fun i => σ.symm_apply_apply (c i)
  rw [h3, G.Θ_inv_apply] at h2
  exact h2 h

/-! ### The action on `ℂ`-points -/

/-- **The action on `ℂ`-points**: `σ • a = Spec σ ≫ a ≫ Θ σ⁻¹`. -/
noncomputable def act (σ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    𝟙_ (Over (Spec (.of ℂ))) ⟶ X :=
  Over.homMk (specAut σ ≫ a.left ≫ G.Θ σ⁻¹) (by
    have ha : a.left ≫ X.hom = 𝟙 _ := Over.w a
    change (specAut σ ≫ a.left ≫ G.Θ σ⁻¹) ≫ X.hom = 𝟙 _
    rw [Category.assoc, Category.assoc, G.Θ_hom, reassoc_of% ha, specAut_comp_inv])

@[simp]
theorem act_left (σ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (G.act σ a).left = specAut σ ≫ a.left ≫ G.Θ σ⁻¹ := rfl

theorem act_one (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : G.act 1 a = a := by
  ext
  rw [act_left, inv_one, G.Θ_one, specAut_one, Category.comp_id, Category.id_comp]

theorem act_mul (σ τ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    G.act (σ * τ) a = G.act σ (G.act τ a) := by
  ext
  simp only [act_left, mul_inv_rev, G.Θ_mul, specAut_mul, Category.assoc]

/-- The action of `Aut(ℂ/k₁)` on the `ℂ`-points of `X` is a group action. -/
@[reducible]
noncomputable def mulAction : MulAction G.Gal (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) where
  smul := G.act
  one_smul := G.act_one
  mul_smul := G.act_mul

/-- The closed point of `σ • a` is the image of the closed point of `a` under `Θ σ⁻¹`. -/
theorem pointOf_act (σ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    KLVanish.pointOf X (G.act σ a) = G.Θ σ⁻¹ (KLVanish.pointOf X a) := by
  let p₀ : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
  have hs : specAut σ p₀ = p₀ := @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance _ _
  change (specAut σ ≫ a.left ≫ G.Θ σ⁻¹) p₀ = G.Θ σ⁻¹ (a.left p₀)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hs]

theorem Θ_pointOf_act (σ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    G.Θ σ (KLVanish.pointOf X (G.act σ a)) = KLVanish.pointOf X a := by
  rw [pointOf_act, Θ_apply_inv]

/-- **Zero sets, on `ℂ`-points**: `σ • Z(∑ cᵢ bᵢ) = Z(∑ σ(cᵢ) bᵢ)`. -/
theorem pointOf_act_mem_support_iff (σ : G.Gal) (c : Fin n → ℂ)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    KLVanish.pointOf X (G.act σ a) ∈ (Stacks.RegularSectionSequence.zeroScheme X.left L
      (GenericAlg.comb b fun i => σ (c i))).support ↔
    KLVanish.pointOf X a ∈
      (Stacks.RegularSectionSequence.zeroScheme X.left L (GenericAlg.comb b c)).support := by
  rw [G.mem_support_iff, Θ_pointOf_act]

/-! ### The group law -/

/-- **The action is by group automorphisms**: `σ • (a * a') = σ • a * σ • a'`. -/
theorem act_mul_point (σ : G.Gal) (a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    G.act σ (a * a') = G.act σ a * G.act σ a' := by
  have key : specAut σ ≫ (lift a a').left ≫ G.Θ₂ σ⁻¹ = (lift (G.act σ a) (G.act σ a')).left := by
    apply pullback.hom_ext
    · change (specAut σ ≫ (lift a a').left ≫ G.Θ₂ σ⁻¹) ≫ (fst X X).left =
        (lift (G.act σ a) (G.act σ a')).left ≫ (fst X X).left
      rw [Category.assoc, Category.assoc, G.Θ₂_fst, ← Over.comp_left, lift_fst,
        ← Over.comp_left_assoc, lift_fst, act_left]
    · change (specAut σ ≫ (lift a a').left ≫ G.Θ₂ σ⁻¹) ≫ (snd X X).left =
        (lift (G.act σ a) (G.act σ a')).left ≫ (snd X X).left
      rw [Category.assoc, Category.assoc, G.Θ₂_snd, ← Over.comp_left, lift_snd,
        ← Over.comp_left_assoc, lift_snd, act_left]
  ext
  change specAut σ ≫ (lift a a' ≫ μ[X]).left ≫ G.Θ σ⁻¹ =
    (lift (G.act σ a) (G.act σ a') ≫ μ[X]).left
  rw [Over.comp_left, Over.comp_left, ← key, Category.assoc, Category.assoc, Category.assoc,
    G.Θ₂_mul]

theorem act_one_point (σ : G.Gal) : G.act σ (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) = 1 := by
  have h := G.act_mul_point σ 1 1
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem act_inv_point (σ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    G.act σ a⁻¹ = (G.act σ a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← act_mul_point, inv_mul_cancel, act_one_point]

/-- The action as a `MulDistribMulAction` on the group of `ℂ`-points. -/
@[reducible]
noncomputable def mulDistribMulAction :
    MulDistribMulAction G.Gal (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) where
  toMulAction := G.mulAction
  smul_mul := G.act_mul_point
  smul_one := G.act_one_point

/-- `σ • a` as a group automorphism of `X(ℂ)`. -/
noncomputable def actEquiv (σ : G.Gal) :
    (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) ≃* (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) where
  toFun := G.act σ
  invFun := G.act σ⁻¹
  left_inv a := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv a := by rw [← act_mul, mul_inv_cancel, act_one]
  map_mul' := G.act_mul_point σ

/-! ### Translations -/

/-- **Translations**, on the scheme: `t_{σ • a} ≫ Θ σ = Θ σ ≫ t_a`. -/
theorem translate_act_comp (σ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (translate X (G.act σ a)).left ≫ G.Θ σ = G.Θ σ ≫ (translate X a).left := by
  have key : (lift (𝟙 X) (toUnit X ≫ G.act σ a)).left ≫ G.Θ₂ σ =
      G.Θ σ ≫ (lift (𝟙 X) (toUnit X ≫ a)).left := by
    apply pullback.hom_ext
    · change ((lift (𝟙 X) (toUnit X ≫ G.act σ a)).left ≫ G.Θ₂ σ) ≫ (fst X X).left =
        (G.Θ σ ≫ (lift (𝟙 X) (toUnit X ≫ a)).left) ≫ (fst X X).left
      rw [Category.assoc, G.Θ₂_fst, ← Over.comp_left_assoc, lift_fst, Category.assoc,
        ← Over.comp_left, lift_fst, Over.id_left, Category.id_comp, Category.comp_id]
    · change ((lift (𝟙 X) (toUnit X ≫ G.act σ a)).left ≫ G.Θ₂ σ) ≫ (snd X X).left =
        (G.Θ σ ≫ (lift (𝟙 X) (toUnit X ≫ a)).left) ≫ (snd X X).left
      have hu : (toUnit X).left = X.hom := by
        have h := Over.w (toUnit X)
        rwa [show (𝟙_ (Over (Spec (.of ℂ)))).hom = 𝟙 _ from rfl, Category.comp_id] at h
      rw [Category.assoc, G.Θ₂_snd, ← Over.comp_left_assoc, lift_snd, Category.assoc,
        ← Over.comp_left, lift_snd, Over.comp_left, Over.comp_left, act_left, hu,
        Category.assoc, Category.assoc, Category.assoc, G.Θ_inv_comp, Category.comp_id,
        ← Category.assoc (G.Θ σ), G.Θ_hom, Category.assoc]
  change (lift (𝟙 X) (toUnit X ≫ G.act σ a) ≫ μ[X]).left ≫ G.Θ σ =
    G.Θ σ ≫ (lift (𝟙 X) (toUnit X ≫ a) ≫ μ[X]).left
  rw [Over.comp_left, Over.comp_left, Category.assoc, ← G.Θ₂_mul, reassoc_of% key]

/-- **Translations**, on `ℂ`-points: `σ • (x + a) = σ • x + σ • a`. -/
theorem act_comp_translate (σ : G.Gal) (x a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    G.act σ (x ≫ translate X a) = G.act σ x ≫ translate X (G.act σ a) := by
  rw [KL.comp_translate, KL.comp_translate, act_mul_point]

/-! ### `K(L)` -/

/-- **`K(L)` is preserved**: if `t_a^* L ≅ L` then `t_{σ • a}^* L ≅ L`. -/
theorem act_mem_kernelSet (σ : G.Gal) {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X}
    (ha : a ∈ KL.kernelSet X L) : G.act σ a ∈ KL.kernelSet X L := by
  obtain ⟨f⟩ := ha
  obtain ⟨e⟩ := G.iso σ
  exact ⟨(Scheme.Modules.pullback (translate X (G.act σ a)).left).mapIso e.symm ≪≫
    (Scheme.Modules.pullbackComp (translate X (G.act σ a)).left (G.Θ σ)).app L ≪≫
    (Scheme.Modules.pullbackCongr (G.translate_act_comp σ a)).app L ≪≫
    ((Scheme.Modules.pullbackComp (G.Θ σ) (translate X a).left).app L).symm ≪≫
    (Scheme.Modules.pullback (G.Θ σ)).mapIso f ≪≫ e⟩

theorem act_mem_kernelSet_iff (σ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    G.act σ a ∈ KL.kernelSet X L ↔ a ∈ KL.kernelSet X L := by
  refine ⟨fun h => ?_, G.act_mem_kernelSet σ⟩
  have h2 := G.act_mem_kernelSet σ⁻¹ h
  rwa [← act_mul, inv_mul_cancel, act_one] at h2

/-- **`K(L)` is preserved**, for the subgroup `klSubgroup`. -/
theorem act_mem_klSubgroup_iff [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L]
    (σ : G.Gal) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    G.act σ a ∈ IncidenceAction.klSubgroup X L ↔ a ∈ IncidenceAction.klSubgroup X L :=
  G.act_mem_kernelSet_iff σ a

/-! ### Stabilisers -/

/-- The stabiliser of a `ℂ`-point. -/
noncomputable def stab (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : Subgroup G.Gal :=
  @MulAction.stabilizer G.Gal _ _ G.mulAction a

theorem mem_stab {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {σ : G.Gal} :
    σ ∈ G.stab a ↔ G.act σ a = a := Iff.rfl

/-- **A point whose conjugates lie in a finite set has a stabiliser of finite index.** -/
theorem finiteIndex_stab (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hS : S.Finite) (h : ∀ σ, G.act σ a ∈ S) :
    (G.stab a).FiniteIndex := by
  let _ := G.mulAction
  have hfin : Finite (MulAction.orbit G.Gal a) :=
    (hS.subset (by rintro _ ⟨σ, rfl⟩; exact h σ)).to_subtype
  have : Finite (G.Gal ⧸ MulAction.stabilizer G.Gal a) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G.Gal a)
  exact @Subgroup.finiteIndex_of_finite_quotient _ _ (MulAction.stabilizer G.Gal a) this

/-- **Translates by a finite subgroup.** If every conjugate of `a` differs from `a` by an
element of a finite set `K` (for instance `K(L)`), the stabiliser of `a` has finite index. -/
theorem finiteIndex_stab_of_mul_mem (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (K : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hK : K.Finite)
    (h : ∀ σ, ∃ d ∈ K, G.act σ a = a * d) : (G.stab a).FiniteIndex :=
  G.finiteIndex_stab a ((fun d => a * d) '' K) (hK.image _) fun σ => by
    obtain ⟨d, hd, hσ⟩ := h σ
    exact ⟨d, hd, hσ.symm⟩

/-- The points of a finite invariant set (for instance `K(L)`) have stabilisers of finite
index. -/
theorem finiteIndex_stab_of_invariant (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hS : S.Finite)
    (hinv : ∀ σ, ∀ a ∈ S, G.act σ a ∈ S) {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (ha : a ∈ S) :
    (G.stab a).FiniteIndex :=
  G.finiteIndex_stab a S hS fun σ => hinv σ a ha

end GaloisData

/-- A function on a group that is invariant under right multiplication by a subgroup of finite
index takes finitely many values. -/
theorem finite_range_of_finiteIndex {Γ' β : Type*} [Group Γ'] (H : Subgroup Γ') [H.FiniteIndex]
    (f : Γ' → β) (hf : ∀ g, ∀ h ∈ H, f (g * h) = f g) : (Set.range f).Finite := by
  have : Finite (Γ' ⧸ H) := H.finite_quotient_of_finiteIndex
  refine (Set.finite_range (fun q : Γ' ⧸ H => Quotient.liftOn' q f fun a b hab => ?_)).subset ?_
  · have h1 : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
    have h2 := hf a _ h1
    rw [mul_inv_cancel_left] at h2
    exact h2.symm
  · rintro _ ⟨g, rfl⟩
    exact ⟨(g : Γ' ⧸ H), rfl⟩

namespace GaloisData

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules} {n : ℕ}
  {b : Fin n → Γ(L, ⊤)} (G : GaloisData X L b)

/-- **A complex number fixed by a subgroup of finite index of `Aut(ℂ/k₁)` is algebraic over
`k₁`.** With `H = G.stab a` this is: a number fixed by every `σ` fixing `a` is algebraic over
`k₁` as soon as `a` has finitely many conjugates. -/
theorem isAlgebraic_of_fixed (H : Subgroup G.Gal) [H.FiniteIndex] (u : ℂ)
    (hu : ∀ σ ∈ H, σ u = u) : IsAlgebraic G.k₁ u :=
  isAlgebraic_of_finite_orbit_subfield G.k₁ u
    (finite_range_of_finiteIndex H (fun σ : G.Gal => σ u) fun g h hh => by
      change g (h u) = g u
      rw [hu h hh])

/-! ### Sections under pull-back by `Θ σ` -/

/-- Pulling sections back along `Θ σ` is bijective. -/
theorem pullbackSections_bijective (σ : G.Gal) (F : X.left.Modules) :
    Function.Bijective (pullbackGlobalSections (G.Θ σ) F) :=
  AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_bijective_of_isIso (G.Θ σ) F

/-- Pulling sections back along `Θ σ` is `σ`-semilinear. -/
theorem pullbackSections_smul (σ : G.Gal) (F : X.left.Modules) (c : ℂ) (s : Γ(F, ⊤)) :
    pullbackGlobalSections (G.Θ σ) F (scalars X c • s) =
      scalars X (σ c) • pullbackGlobalSections (G.Θ σ) F s := by
  rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul,
    appTop_scalars X (G.Θ σ) (σ : ℂ →+* ℂ) (G.Θ_hom σ)]
  rfl

/-- **`h⁰` is invariant under pull-back by `Θ σ`**: the spaces of global sections of `F` and of
`(Θ σ)^* F`, as vector spaces over `ℂ` through `scalars X`, have the same dimension. -/
theorem rank_pullbackSections (σ : G.Gal) (F : X.left.Modules) :
    @Module.rank ℂ Γ(F, ⊤) _ _ (Module.compHom _ (scalars X)) =
      @Module.rank ℂ Γ((Scheme.Modules.pullback (G.Θ σ)).obj F, ⊤) _ _
        (Module.compHom _ (scalars X)) := by
  let _ : Module ℂ Γ(F, ⊤) := Module.compHom _ (scalars X)
  let _ : Module ℂ Γ((Scheme.Modules.pullback (G.Θ σ)).obj F, ⊤) := Module.compHom _ (scalars X)
  let j : Γ(F, ⊤) ≃+ Γ((Scheme.Modules.pullback (G.Θ σ)).obj F, ⊤) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (pullbackGlobalSections (G.Θ σ) F) (map_add _))
      (G.pullbackSections_bijective σ F)
  exact rank_eq_of_equiv_equiv (σ : ℂ → ℂ) j σ.bijective fun c s =>
    G.pullbackSections_smul σ F c s

/-- A sheaf has a nonzero section iff its pull-back by `Θ σ` has one. -/
theorem exists_ne_zero_pullbackSections_iff (σ : G.Gal) (F : X.left.Modules) :
    (∃ s : Γ((Scheme.Modules.pullback (G.Θ σ)).obj F, ⊤), s ≠ 0) ↔ ∃ s : Γ(F, ⊤), s ≠ 0 := by
  have hb := G.pullbackSections_bijective σ F
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := hb.2 s
    exact ⟨t, fun h => hs (by rw [h, map_zero])⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, fun h => ht (hb.1 (h.trans (map_zero _).symm))⟩

/-! ### A larger field -/

/-- An automorphism of `ℂ` over a subfield is one over every smaller subfield. -/
noncomputable def resAut {k k' : Subfield ℂ} (h : k ≤ k') : (ℂ ≃ₐ[k'] ℂ) →* (ℂ ≃ₐ[k] ℂ) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => σ.commutes ⟨x.1, h x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem resAut_apply {k k' : Subfield ℂ} (h : k ≤ k') (σ : ℂ ≃ₐ[k'] ℂ) (z : ℂ) :
    resAut h σ z = σ z := rfl

theorem specAut_resAut {k k' : Subfield ℂ} (h : k ≤ k') (σ : ℂ ≃ₐ[k'] ℂ) :
    specAut (resAut h σ) = specAut σ := rfl

/-- **Galois data over a larger field**: the same automorphisms, for the subgroup
`Aut(ℂ/k') ⊆ Aut(ℂ/k₁)`. -/
noncomputable def restrict (k' : Subfield ℂ) (h : G.k₁ ≤ k') : GaloisData X L b where
  k₁ := k'
  Θ σ := G.Θ (resAut h σ)
  Θ_hom σ := G.Θ_hom (resAut h σ)
  Θ_one := by rw [map_one, G.Θ_one]
  Θ_mul σ τ := by rw [map_mul, G.Θ_mul]
  Θ₂ σ := G.Θ₂ (resAut h σ)
  Θ₂_fst σ := G.Θ₂_fst (resAut h σ)
  Θ₂_snd σ := G.Θ₂_snd (resAut h σ)
  Θ₂_mul σ := G.Θ₂_mul (resAut h σ)
  iso σ := G.iso (resAut h σ)
  map_support σ c x := G.map_support (resAut h σ) c x

@[simp]
theorem restrict_k₁ (k' : Subfield ℂ) (h : G.k₁ ≤ k') : (G.restrict k' h).k₁ = k' := rfl

theorem restrict_act (k' : Subfield ℂ) (h : G.k₁ ≤ k') (σ : ℂ ≃ₐ[k'] ℂ)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (G.restrict k' h).act σ a = G.act (resAut h σ) a := rfl

end GaloisData

end AbelianPetri.Spectral
