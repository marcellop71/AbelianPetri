/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.FormsAction
import StacksFrontier.AlgebraicGeometry.GroupScheme.ZPowTangent
import StacksFrontier.AlgebraicGeometry.GroupScheme.ZPowSurjective

/-!
# Translations fix the regular 1-forms of an abelian variety, inversion negates them

`X` is an abelian variety over `ℂ` (`X : Over (Spec (.of ℂ))`, `[GrpObj X]`,
`[IsAbelianVariety ℂ X]`), `K = X.left.functionField` with `functionFieldAlgebra X`. An
automorphism `g` of `X` acts on `K` by `autFF X g = g^*` and on `Ω[K⁄ℂ]` by the unique additive
map `T` with `IsPush (autFF X g) T` (semilinear over `g^*`, commuting with `d`). A regular basis
is a basis `b` of `Ω[K⁄ℂ]` with `IsRegularFrame X b`, the property of `exists_regular_basis`.
The statements hold for **every** regular basis, indexed by any finite type, and in every
dimension; only `exists_invariant_regular_basis` is about surfaces.

## Proved here

* `IsRegularFrame.push_invAut` (**(d)**): the action of `x ↦ x⁻¹` (`IncidenceAction.invAut`)
  on forms is `-1` on a regular basis.
* `IsRegularFrame.push_transAut` (**(c)**): the action of the translation by any `ℂ`-point
  (`IncidenceAction.transAut X a`, every `a`) fixes a regular basis.
* `IsRegularFrame.push_transAut_mul_invAut`: the reflections `t_a ι` negate a regular basis.
* `IsRegularFrame.exists_pushforward_transAut`,
  `IsRegularFrame.exists_pushforward_transAut_mul_invAut`: the same two statements as the
  existence of `T` with the three properties of hypothesis `hH` of
  `no_invariant_regular_pair`, for the field automorphism
  `dominantFunctionFieldMap g.asIso.inv.left` by which `IncidenceAction.ffAction` makes `g` act.
* `exists_invariant_regular_basis`: on an abelian surface, a basis `ω₁, ω₂` of `Ω[K⁄ℂ]`, regular
  everywhere, fixed by the translations and negated by the reflections.

## The proof

* `derivation_invStalk`: the derivative of `x ↦ x⁻¹` at the identity is `-1`, as a statement on
  the derivations of the local ring at the identity into its residue field; from
  `Stacks.Groupoids.tangentArrow_zsmul_val` (Stacks 0BF5: addition of tangent vectors at the
  identity is the group law of the points with values in the dual numbers) with `d = -1`.
* `push_eq_neg_of_derivation` (algebra): the coordinates `δᵢ a` of `d a`, `a ∈ 𝒪`, in a frame
  generating the regular forms at a point give derivations `𝒪 → κ`, and their values span `κⁿ`;
  if the action of `σ` has a constant matrix `C` in the frame and `δ (σ a) ≡ -δ a` modulo the
  maximal ideal, then `C = -1`.
* The matrix is constant by `IsRegularFrame.exists_repr_push` (`FormsAction.lean`).
* Translations: `ι t_c = t_{c⁻¹} ι` and `ρ(ι) = -1` give `ρ(t_c)² = 1`
  (`IsPush.apply_apply_of_neg`), and every point is a square
  (`Stacks.Groupoids.exists_pow_eq_of_isUnit`).

## Not proved here

* Nothing relates these forms on `X` to forms on the incidence curve of `IncidenceAction`
  (a curve in `X × 𝔸¹`, whose function field is the `M` of `no_invariant_regular_pair`): the
  automorphisms here are those of `K = ℂ(X)` induced by `transAut X a`, `invAut X` and their
  products, not yet their restrictions `resAut` to the curve. Pulling `ω₁, ω₂` back to the curve
  and the compatibility of that pullback with the two actions is the business of the
  application.
* That the regular forms restricted to the curve are regular at its places.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  MonoidalCategory

open scoped KaehlerDifferential CategoryTheory.MonObj

namespace AbelianPetri.Rigidity

open IncidenceAction

section Algebra

variable {k O K κ n : Type*} [Field k] [CommRing O] [IsDomain O] [Field K] [Field κ]
  [Algebra k O] [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K]
  [Finite n]

/-- **An endomorphism whose derivative at a point is `-1` acts by `-1` on a frame of forms
regular at that point.** `O ⊆ K` is a local ring of the field `K` over `k`, with residue map
`res : O → κ`; `b` is a basis of `Ω[K⁄k]` whose `O`-span is the `O`-span of the `d g`, `g ∈ O`.
`σ` is an endomorphism of `K` preserving `O`, on which it is `φ`, compatible with `res`, and
such that `d (φ a) = -d a` for every `k`-derivation `d : O → κ` over `res`. If `T`, the action
of `σ` on forms, has constant coefficients `C` in the basis `b`, then `T (b l) = -b l`. -/
theorem push_eq_neg_of_derivation (res : O →+* κ) (b : Module.Basis n K Ω[K⁄k])
    (hb : Submodule.span O (Set.range b) = Submodule.span O
      (Set.range fun g : O => KaehlerDifferential.D k K (algebraMap O K g)))
    {σ : K →+* K} {φ : O →+* O} (hσ : ∀ a : O, σ (algebraMap O K a) = algebraMap O K (φ a))
    (hres : ∀ a, res (φ a) = res a)
    (hφ : ∀ d : O → κ, (∀ a a', d (a + a') = d a + d a') →
      (∀ a a', d (a * a') = res a * d a' + res a' * d a) → (∀ c : k, d (algebraMap k O c) = 0) →
      ∀ a, d (φ a) = -d a)
    {T : Ω[K⁄k] →+ Ω[K⁄k]} (hT : IsPush σ T) (C : n → n → k)
    (hC : ∀ m i, b.repr (T (b m)) i = algebraMap k K (C m i)) (l : n) : T (b l) = -b l := by
  classical
  have := Fintype.ofFinite n
  have hj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hjalg : ∀ c : k, algebraMap O K (algebraMap k O c) = algebraMap k K c := fun c =>
    (IsScalarTower.algebraMap_apply k O K c).symm
  let bO := b.restrictScalars O
  have hmem : ∀ a : O, KaehlerDifferential.D k K (algebraMap O K a) ∈
      Submodule.span O (Set.range b) := fun a => hb.symm ▸ Submodule.subset_span ⟨a, rfl⟩
  let δ : n → O → O := fun i a =>
    bO.repr ⟨KaehlerDifferential.D k K (algebraMap O K a), hmem a⟩ i
  have key : ∀ i a, algebraMap O K (δ i a) =
      b.repr (KaehlerDifferential.D k K (algebraMap O K a)) i := fun i a =>
    Module.Basis.restrictScalars_repr_apply O b _ i
  have dadd : ∀ i a a', δ i (a + a') = δ i a + δ i a' := fun i a a' => hj (by
    simp only [map_add, key, Finsupp.add_apply])
  have dmul : ∀ i a a', δ i (a * a') = a * δ i a' + a' * δ i a := fun i a a' => hj (by
    simp only [map_add, map_mul, key, Derivation.leibniz, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul])
  have dalg : ∀ i (c : k), δ i (algebraMap k O c) = 0 := fun i c => hj (by
    rw [key, hjalg, Derivation.map_algebraMap, map_zero, map_zero, Finsupp.zero_apply])
  have hneg : ∀ i a, res (δ i (φ a)) = -res (δ i a) := fun i a =>
    hφ (fun a => res (δ i a)) (fun a a' => by rw [dadd, map_add])
      (fun a a' => by rw [dmul, map_add, map_mul, map_mul])
      (fun c => by rw [dalg, map_zero]) a
  let cst : k →+* κ := res.comp (algebraMap k O)
  have rel : ∀ i a, δ i (φ a) = ∑ m, φ (δ m a) * algebraMap k O (C m i) := by
    intro i a
    apply hj
    have hsum : KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ m, algebraMap O K (δ m a) • b m := by
      conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K (algebraMap O K a))]
      exact Finset.sum_congr rfl fun m _ => by rw [key]
    rw [key, ← hσ, ← hT.d, hsum]
    simp only [map_sum, hT.smul, hσ, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, hC, map_mul, hjalg]
  have star : ∀ i a, ∑ m, res (δ m a) * (cst (C m i) + if m = i then 1 else 0) = 0 := by
    intro i a
    have h := congrArg res (rel i a)
    rw [hneg, map_sum] at h
    simp only [map_mul, hres] at h
    have h' : ∑ m, res (δ m a) * cst (C m i) = -res (δ i a) := h.symm
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h', neg_add_cancel]
  have span0 : ∀ ω (h : ω ∈ Submodule.span O (Set.range b)) (i : n),
      ∑ m, res (bO.repr ⟨ω, h⟩ m) * (cst (C m i) + if m = i then 1 else 0) = 0 := by
    intro ω h i
    have h' : ω ∈ Submodule.span O
        (Set.range fun g : O => KaehlerDifferential.D k K (algebraMap O K g)) := hb ▸ h
    induction h' using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨a, rfl⟩ := hω
      exact star i a
    | zero =>
      have h0 : (⟨0, h⟩ : Submodule.span O (Set.range b)) = 0 := rfl
      simp [h0]
    | add x y hx hy ihx ihy =>
      have hx' : x ∈ Submodule.span O (Set.range b) := hb.symm ▸ hx
      have hy' : y ∈ Submodule.span O (Set.range b) := hb.symm ▸ hy
      have hxy : (⟨x + y, h⟩ : Submodule.span O (Set.range b)) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [hxy, map_add]
      simp only [Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      rw [ihx hx', ihy hy', add_zero]
    | smul a x hx ihx =>
      have hx' : x ∈ Submodule.span O (Set.range b) := hb.symm ▸ hx
      have hax : (⟨a • x, h⟩ : Submodule.span O (Set.range b)) = a • ⟨x, hx'⟩ := rfl
      rw [hax, map_smul]
      simp only [Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc]
      rw [← Finset.mul_sum, ihx hx', mul_zero]
  have hCval : ∀ m i, cst (C m i) + (if m = i then 1 else 0) = 0 := by
    intro m i
    have h := span0 (b m) (Submodule.subset_span ⟨m, rfl⟩) i
    have hbk : (⟨b m, Submodule.subset_span ⟨m, rfl⟩⟩ : Submodule.span O (Set.range b)) =
        bO m := Subtype.ext (Module.Basis.restrictScalars_apply O b m).symm
    rw [hbk, bO.repr_self] at h
    simpa [Finsupp.single_apply] using h
  have hCeq : ∀ m i, C m i = if m = i then -1 else 0 := by
    intro m i
    apply cst.injective
    have h := hCval m i
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte] at h ⊢
      rw [map_neg, map_one]
      exact eq_neg_of_add_eq_zero_left h
    · simp only [hmi, ↓reduceIte, add_zero] at h ⊢
      rw [map_zero]
      exact h
  apply b.repr.injective
  ext i
  rw [hC, hCeq, map_neg, b.repr_self, Finsupp.neg_apply, Finsupp.single_apply]
  split_ifs <;> simp

end Algebra

section Origin

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

/-- The identity point of `X`. -/
noncomputable def origin : X.left := (η[X]).left (IsLocalRing.closedPoint ℂ)

/-- `x ↦ x⁻¹` fixes the identity point. -/
theorem inv_origin : (invAut X).asIso.hom.left (origin X) = origin X := by
  have hpow : ((𝟙 X : X ⟶ X) ^ (-1 : ℤ)) = (invAut X).asIso.hom := by
    rw [zpow_neg_one, Hom.inv_def, Category.id_comp]
    rfl
  exact hpow ▸ Stacks.Groupoids.zpow_id_fixes_identity X (IsLocalRing.closedPoint ℂ) (-1)

/-- The map induced by `x ↦ x⁻¹` on the local ring at the identity. -/
noncomputable def invStalk :
    X.left.presheaf.stalk (origin X) →+* X.left.presheaf.stalk (origin X) :=
  (inv_origin X ▸ (invAut X).asIso.hom.left.stalkMap (origin X)).hom

/-- **The derivative of `x ↦ x⁻¹` at the identity is `-1`**, on derivations of the local ring:
`D (ι^* a) = -D a`, and `ι^*` induces the identity on the residue field. -/
theorem derivation_invStalk (D : tangentDerivations X.hom (origin X))
    (a : X.left.presheaf.stalk (origin X)) :
    D.1 (invStalk X a) = -D.1 a ∧
      X.left.residue (origin X) (invStalk X a) = X.left.residue (origin X) a := by
  let v := derivationToDotted X.hom (origin X) D
  have h1 := Stacks.Groupoids.tangentArrow_zsmul_val X (IsLocalRing.closedPoint ℂ) v (-1)
  have hL : ((-1 : ℤ) • v) = derivationToDotted X.hom (origin X) (-D) := by
    rw [neg_one_zsmul]
    have h : -v = derivationToDotted X.hom (origin X)
        (-(dottedToDerivation X.hom (origin X) v)) := rfl
    rw [h, dottedToDerivation_derivationToDotted]
  have hR : ((Over.homMk v.val v.property.2 :
      Over.mk (dualNumberBasePoint X.hom (origin X)) ⟶ X) ^ (-1 : ℤ)).left =
      v.val ≫ (invAut X).asIso.hom.left := by
    rw [zpow_neg_one, Hom.inv_def]
    rfl
  replace h1 := h1.trans hR
  have h2 : Spec.map (derivationStalkHom X.hom (origin X) (-D)) ≫
      X.left.fromSpecStalk (origin X) =
      (Spec.map (derivationStalkHom X.hom (origin X) D) ≫ X.left.fromSpecStalk (origin X)) ≫
        (invAut X).asIso.hom.left := (congrArg Subtype.val hL).symm.trans h1
  rw [Category.assoc, ← SpecMap_cast_fromSpecStalk _ _ (inv_origin X), ← Category.assoc,
    ← Spec.map_comp] at h2
  have h3 := Spec.map_inj.mp ((cancel_mono (X.left.fromSpecStalk (origin X))).mp h2)
  have h4 := congrArg (fun g : X.left.presheaf.stalk (origin X) ⟶
    CommRingCat.of (DualNumber (X.left.residueField (origin X))) => g.hom a) h3
  exact ⟨(congrArg TrivSqZeroExt.snd h4).symm, (congrArg TrivSqZeroExt.fst h4).symm⟩

attribute [local instance] stalkAlgebra

omit [GrpObj X] in
/-- The local ring of `Spec ℂ` maps into the constants of the local rings of `X`. -/
theorem stalkMap_mem_range (x : X.left) (t : (Spec (.of ℂ)).presheaf.stalk (X.hom x)) :
    ∃ c : ℂ, (X.hom.stalkMap x).hom t = algebraMap ℂ (X.left.presheaf.stalk x) c := by
  obtain ⟨U, hU, r, rfl⟩ := (Spec (.of ℂ)).presheaf.exists_germ_eq t
  have hU' : U = ⊤ := by
    refine top_unique fun y _ => ?_
    rw [Subsingleton.elim y (X.hom x)]
    exact hU
  subst hU'
  refine ⟨(Scheme.ΓSpecIso (.of ℂ)).hom.hom r, ?_⟩
  have h2 : (X.hom.stalkMap x).hom (((Spec (.of ℂ)).presheaf.germ ⊤ (X.hom x) hU).hom r) =
      (X.left.presheaf.germ (X.hom ⁻¹ᵁ ⊤) x hU).hom ((X.hom.app ⊤).hom r) :=
    Scheme.Hom.germ_stalkMap_apply X.hom ⊤ x hU r
  rw [h2]
  change _ = (X.left.presheaf.germ ⊤ x trivial).hom (X.hom.appTop.hom
    ((Scheme.ΓSpecIso (.of ℂ)).inv.hom ((Scheme.ΓSpecIso (.of ℂ)).hom.hom r)))
  have h3 : (Scheme.ΓSpecIso (.of ℂ)).inv.hom ((Scheme.ΓSpecIso (.of ℂ)).hom.hom r) = r :=
    congrArg (fun g : Γ(Spec (.of ℂ), ⊤) ⟶ Γ(Spec (.of ℂ), ⊤) => g.hom r)
      (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id
  rw [h3]
  rfl

end Origin

section Inversion

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

attribute [local instance] functionFieldAlgebra stalkAlgebra

/-- **`x ↦ x⁻¹` acts by `-1` on a regular basis** of the 1-forms of an abelian variety. -/
theorem IsRegularFrame.push_invAut {n : Type*} [Finite n]
    {b : Module.Basis n X.left.functionField Ω[X.left.functionField⁄ℂ]} (hb : IsRegularFrame X b)
    {T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ]}
    (hT : IsPush (dominantFunctionFieldMap (invAut X).asIso.hom.left) T) (l : n) :
    T (b l) = -b l := by
  have tower := isScalarTower_stalk X (origin X)
  choose C hC using fun m i => hb.exists_repr_push (invAut X).asIso.hom.left hT m i
  refine push_eq_neg_of_derivation (X.left.residue (origin X)).hom b (hb (origin X))
    (φ := invStalk X) (fun a => ffMap_stalkMap_cast _ (origin X) (inv_origin X) a)
    (fun a => (derivation_invStalk X 0 a).2) (fun d hadd hmul halg a => ?_) hT C hC l
  let : Module (X.left.presheaf.stalk (origin X)) (X.left.residueField (origin X)) :=
    Module.compHom _ (X.left.residue (origin X)).hom
  let Dd : Derivation ℤ (X.left.presheaf.stalk (origin X)) (X.left.residueField (origin X)) :=
    { toLinearMap := (AddMonoidHom.mk' d hadd).toIntLinearMap
      map_one_eq_zero' := by
        change d 1 = 0
        rw [← map_one (algebraMap ℂ (X.left.presheaf.stalk (origin X))), halg]
      leibniz' := fun a a' => hmul a a' }
  have hDd : Dd ∈ tangentDerivations X.hom (origin X) := fun t => by
    obtain ⟨c, hc⟩ := stalkMap_mem_range X (origin X) t
    change d ((X.hom.stalkMap (origin X)).hom t) = 0
    rw [hc, halg]
  exact (derivation_invStalk X ⟨Dd, hDd⟩ a).1

end Inversion

section Final

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

attribute [local instance] functionFieldAlgebra

/-- **The action of an automorphism of `X` on the function field**: `g ↦ g^*`, the pullback of
rational functions along `g`. With `Aut`'s multiplication, `autFF X (g * h) = h^* ∘ g^*`
(`autFF_mul`); `IncidenceAction.ffAction` is `h • f = autFF _ h⁻¹ f` (`autFF_inv`). -/
noncomputable def autFF (g : Aut X) : X.left.functionField →+* X.left.functionField :=
  dominantFunctionFieldMap g.asIso.hom.left

/-- The pullback along a product of automorphisms. -/
theorem autFF_mul (g h : Aut X) : autFF X (g * h) = (autFF X h).comp (autFF X g) :=
  Stacks.Chow.dominantFunctionFieldMap_comp h.asIso.hom.left g.asIso.hom.left

/-- The pullback along the identity. -/
theorem autFF_one : autFF X 1 = RingHom.id X.left.functionField :=
  ffMap_id (W := X.left)

/-- The pullback along the inverse of an automorphism. -/
theorem autFF_inv (g : Aut X) : autFF X g⁻¹ = dominantFunctionFieldMap g.asIso.inv.left :=
  rfl

/-- The pullback along an automorphism fixes the constants. -/
theorem autFF_algebraMap (g : Aut X) (c : ℂ) :
    autFF X g (algebraMap ℂ X.left.functionField c) = algebraMap ℂ X.left.functionField c :=
  ffMap_algebraMap X _ (Over.w g.asIso.hom) c

omit [IsAbelianVariety ℂ X] in
/-- `t_a ι` is an involution. -/
theorem transAut_mul_invAut_inv [IsCommMonObj X] (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (transAut X a * invAut X)⁻¹ = transAut X a * invAut X := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (invAut_mul_self X), ← map_inv,
    invAut_mul_transAut, inv_inv]

variable {X} {n : Type*} [Finite n]
  {b : Module.Basis n X.left.functionField Ω[X.left.functionField⁄ℂ]}
  {T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ]}

/-- **(d) `x ↦ x⁻¹` negates the regular 1-forms**: the action of `x ↦ x⁻¹` on forms is `-1` on a
regular basis. -/
theorem IsRegularFrame.push_invAut' (hb : IsRegularFrame X b)
    (hT : IsPush (autFF X (invAut X)) T) (i : n) : T (b i) = -b i :=
  hb.push_invAut hT i

/-- **(c) Translations fix the regular 1-forms**: the action of the translation by any
`ℂ`-point `a` on forms fixes a regular basis. -/
theorem IsRegularFrame.push_transAut (hb : IsRegularFrame X b)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hT : IsPush (autFF X (transAut X a)) T) (i : n) :
    T (b i) = b i := by
  have : IsCommMonObj X := isCommMonObj_of_isProper_of_geometricallyIntegral X
  have sq : ∀ (c : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
      {U : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ]},
      IsPush (autFF X (transAut X c)) U → ∀ i, U (U (b i)) = b i := by
    intro c U hU i
    obtain ⟨Tι, hι⟩ := IsPush.exists (autFF X (invAut X)) (autFF_algebraMap X _)
    obtain ⟨U', hU'⟩ := IsPush.exists (autFF X (transAut X c⁻¹)) (autFF_algebraMap X _)
    refine hι.apply_apply_of_neg hU hU' (autFF_algebraMap X _) ?_ ?_
      (fun i => hb.push_invAut hι i) (fun i => hb.push_mem_span _ hU i) i
    · rw [← autFF_mul, ← autFF_mul, invAut_mul_transAut, inv_inv]
    · rw [← autFF_mul, ← map_mul, inv_mul_cancel, map_one, autFF_one]
  obtain ⟨c, rfl⟩ := Stacks.Groupoids.exists_pow_eq_of_isUnit X 2
    (isUnit_iff_ne_zero.2 (by norm_num)) a
  obtain ⟨U, hU⟩ := IsPush.exists (autFF X (transAut X c)) (autFF_algebraMap X _)
  have hTU : T = U.comp U := hT.ext (by
    have h := hU.comp hU
    rwa [← autFF_mul, ← map_mul, ← pow_two] at h)
  rw [hTU]
  exact sq c hU i

/-- **The reflections `x ↦ x⁻¹ a` negate the regular 1-forms.** -/
theorem IsRegularFrame.push_transAut_mul_invAut (hb : IsRegularFrame X b)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hT : IsPush (autFF X (transAut X a * invAut X)) T) (i : n) : T (b i) = -b i := by
  obtain ⟨Tι, hι⟩ := IsPush.exists (autFF X (invAut X)) (autFF_algebraMap X _)
  obtain ⟨U, hU⟩ := IsPush.exists (autFF X (transAut X a)) (autFF_algebraMap X _)
  have hTU : T = Tι.comp U := hT.ext (by
    have h := hι.comp hU
    rwa [← autFF_mul] at h)
  rw [hTU, AddMonoidHom.comp_apply, hb.push_transAut a hU, hb.push_invAut hι]

/-- **(c), in the form of hypothesis `hH` of `no_invariant_regular_pair`**, for the action
`h • f = (h⁻¹)^* f` of `IncidenceAction.ffAction`: the translation by `a` acts on forms by an
additive map, semilinear and commuting with `d`, which fixes a regular basis. -/
theorem IsRegularFrame.exists_pushforward_transAut (hb : IsRegularFrame X b)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    ∃ T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ],
      (∀ (c : X.left.functionField) (ω : Ω[X.left.functionField⁄ℂ]),
        T (c • ω) = dominantFunctionFieldMap (transAut X a).asIso.inv.left c • T ω) ∧
      (∀ x : X.left.functionField, T (KaehlerDifferential.D ℂ X.left.functionField x) =
        KaehlerDifferential.D ℂ X.left.functionField
          (dominantFunctionFieldMap (transAut X a).asIso.inv.left x)) ∧
      ∀ i, T (b i) = b i := by
  obtain ⟨T, hT⟩ := IsPush.exists (autFF X (transAut X a)⁻¹) (autFF_algebraMap X _)
  refine ⟨T, hT.smul, hT.d, fun i => hb.push_transAut a⁻¹ ?_ i⟩
  rwa [map_inv]

/-- **(d), in the form of hypothesis `hH` of `no_invariant_regular_pair`**, for the action
`h • f = (h⁻¹)^* f` of `IncidenceAction.ffAction`: the reflection `t_a ι` (`x ↦ x⁻¹ a⁻¹`; `ι`
itself for `a = 1`) acts on forms by an additive map, semilinear and commuting with `d`, which
negates a regular basis. -/
theorem IsRegularFrame.exists_pushforward_transAut_mul_invAut (hb : IsRegularFrame X b)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    ∃ T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ],
      (∀ (c : X.left.functionField) (ω : Ω[X.left.functionField⁄ℂ]), T (c • ω) =
        dominantFunctionFieldMap (transAut X a * invAut X).asIso.inv.left c • T ω) ∧
      (∀ x : X.left.functionField, T (KaehlerDifferential.D ℂ X.left.functionField x) =
        KaehlerDifferential.D ℂ X.left.functionField
          (dominantFunctionFieldMap (transAut X a * invAut X).asIso.inv.left x)) ∧
      ∀ i, T (b i) = -b i := by
  have : IsCommMonObj X := isCommMonObj_of_isProper_of_geometricallyIntegral X
  obtain ⟨T, hT⟩ := IsPush.exists (autFF X (transAut X a * invAut X)⁻¹) (autFF_algebraMap X _)
  refine ⟨T, hT.smul, hT.d, fun i => hb.push_transAut_mul_invAut a ?_ i⟩
  rwa [transAut_mul_invAut_inv] at hT

variable (X) in
/-- **Invariant 1-forms on an abelian surface.** There is a basis `ω₁, ω₂` of `Ω[K⁄ℂ]`, regular
at every point of `X` and generating the regular forms there, which is fixed by the action of
every translation and negated by the action of every reflection `t_a ι`, the actions being
those of `IncidenceAction.ffAction` in the form of hypothesis `hH` of
`no_invariant_regular_pair`. -/
theorem exists_invariant_regular_basis (hdim : topologicalKrullDim X.left = 2) :
    ∃ b : Module.Basis (Fin 2) X.left.functionField Ω[X.left.functionField⁄ℂ],
      IsRegularFrame X b ∧ ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
        (∃ T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ],
          (∀ (c : X.left.functionField) (ω : Ω[X.left.functionField⁄ℂ]),
            T (c • ω) = dominantFunctionFieldMap (transAut X a).asIso.inv.left c • T ω) ∧
          (∀ x : X.left.functionField, T (KaehlerDifferential.D ℂ X.left.functionField x) =
            KaehlerDifferential.D ℂ X.left.functionField
              (dominantFunctionFieldMap (transAut X a).asIso.inv.left x)) ∧
          ∀ i, T (b i) = b i) ∧
        ∃ T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ],
          (∀ (c : X.left.functionField) (ω : Ω[X.left.functionField⁄ℂ]), T (c • ω) =
            dominantFunctionFieldMap (transAut X a * invAut X).asIso.inv.left c • T ω) ∧
          (∀ x : X.left.functionField, T (KaehlerDifferential.D ℂ X.left.functionField x) =
            KaehlerDifferential.D ℂ X.left.functionField
              (dominantFunctionFieldMap (transAut X a * invAut X).asIso.inv.left x)) ∧
          ∀ i, T (b i) = -b i := by
  obtain ⟨b, hb⟩ := exists_regular_basis X hdim
  exact ⟨b, hb, fun a => ⟨IsRegularFrame.exists_pushforward_transAut hb a,
    IsRegularFrame.exists_pushforward_transAut_mul_invAut hb a⟩⟩

end Final

end AbelianPetri.Rigidity
