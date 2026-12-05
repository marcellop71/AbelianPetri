/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rigidity.InvariantForms
import AbelianPetri.Rigidity.NoForm
import StacksFrontier.AlgebraicGeometry.FunctionField.SectionsIntersectionStalks
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch

/-!
# The action of an endomorphism of a proper variety on its regular 1-forms

`X` is a scheme over `ℂ` (`X : Over (Spec (.of ℂ))`), integral and proper, `K` its function
field with the `ℂ`-algebra structure `functionFieldAlgebra X`. A dominant endomorphism `f` of `X`
over `ℂ` acts on `K` by `dominantFunctionFieldMap f` and on `Ω[K⁄ℂ]`.

## Proved here

* `IsPush σ T`: the additive map `T` of `Ω[K⁄k]` is semilinear over the ring endomorphism `σ` of
  `K` and commutes with `d` (the shape of hypothesis `hH` of `no_invariant_regular_pair`). Such a
  `T` is unique (`IsPush.ext`), exists when `σ` fixes `k` (`IsPush.exists`), composes
  (`IsPush.comp`), and is `k`-linear when `σ` fixes `k` (`IsPush.smul_base`).
* `IsPush.apply_apply_of_neg`: the group theory of step (4). If `T_ι` is `-1` on a family `b`,
  `T` sends `b` into its `k`-span, `σ_ι σ = σ' σ_ι` and `σ σ' = 1`, then `T (T (b i)) = b i`.
* `IsRegularFrame X b`: the property of the basis of `exists_regular_basis`, for a family `b` of
  forms: at every point `x`, the `𝒪_{X,x}`-span of `b` is the `𝒪_{X,x}`-span of the `d g`,
  `g ∈ 𝒪_{X,x}`.
* `ffMap_stalkMap`: `dominantFunctionFieldMap f` restricted to the local ring at `f x` is the
  stalk map of `f` at `x`. `ffMap_algebraMap`: it fixes `ℂ` when `f` is over `ℂ`.
* `IsRegularFrame.push_mem_span_stalk`: (1) of the plan of `InvariantForms`, the action of `f`
  sends a regular frame into the forms regular at every point.
* `exists_eq_algebraMap_of_forall_stalk`: a rational function lying in every local ring of `X`
  is a constant (`X` proper and integral over `ℂ`).
* `IsRegularFrame.exists_repr_push`, `IsRegularFrame.push_mem_span`: (2) of the plan, the
  coordinates of `T (b k)` in a regular basis `b` are constants; `T (b k)` lies in the `ℂ`-span
  of `b`.

## Not proved here

Nothing about the group law: the values of the constants for translations and for `x ↦ x⁻¹`
are in `FormsInversion.lean`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

open scoped KaehlerDifferential

namespace AbelianPetri.Rigidity

section Push

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `T` is the action on `Ω[K⁄k]` of the ring endomorphism `σ` of `K`: additive, semilinear over
`σ`, commuting with `d`. -/
structure IsPush (σ : K →+* K) (T : Ω[K⁄k] →+ Ω[K⁄k]) : Prop where
  /-- `T` is semilinear over `σ`. -/
  smul : ∀ (a : K) (ω : Ω[K⁄k]), T (a • ω) = σ a • T ω
  /-- `T` commutes with `d`. -/
  d : ∀ x : K, T (KaehlerDifferential.D k K x) = KaehlerDifferential.D k K (σ x)

namespace IsPush

variable {σ τ : K →+* K} {T U : Ω[K⁄k] →+ Ω[K⁄k]}

/-- The action of `σ` on forms is unique. -/
theorem ext (h : IsPush σ T) (h' : IsPush σ U) : T = U := by
  refine AddMonoidHom.ext fun ω => ?_
  induction ω using InvariantForms.kaehler_induction with
  | hD a => rw [h.d, h'.d]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul a x hx => rw [h.smul, h'.smul, hx]

/-- The action of a composite. -/
theorem comp (h : IsPush σ T) (h' : IsPush τ U) : IsPush (σ.comp τ) (T.comp U) :=
  ⟨fun a ω => by rw [AddMonoidHom.comp_apply, h'.smul, h.smul]; rfl,
    fun x => by rw [AddMonoidHom.comp_apply, h'.d, h.d]; rfl⟩

/-- The action of the identity. -/
theorem id : IsPush (RingHom.id K) (AddMonoidHom.id Ω[K⁄k]) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The action on forms of an endomorphism fixing `k` exists. -/
theorem «exists» (σ : K →+* K) (hσ : ∀ c : k, σ (algebraMap k K c) = algebraMap k K c) :
    ∃ T : Ω[K⁄k] →+ Ω[K⁄k], IsPush σ T := by
  obtain ⟨T, h1, h2⟩ := exists_pushforward (k' := k) (M := K) { σ with commutes' := hσ }
  exact ⟨T, h1, h2⟩

/-- The action of an endomorphism fixing `k` is `k`-linear. -/
theorem smul_base (h : IsPush σ T) (hσ : ∀ c : k, σ (algebraMap k K c) = algebraMap k K c)
    (c : k) (ω : Ω[K⁄k]) : T (c • ω) = c • T ω := by
  rw [← algebraMap_smul K c ω, h.smul, hσ, algebraMap_smul]

/-- An action which is `-1` on a family is `-1` on its `k`-span. -/
theorem apply_eq_neg_of_mem_span (h : IsPush σ T)
    (hσ : ∀ c : k, σ (algebraMap k K c) = algebraMap k K c) {ι : Type*} {b : ι → Ω[K⁄k]}
    (hb : ∀ i, T (b i) = -b i) {ω : Ω[K⁄k]} (hω : ω ∈ Submodule.span k (Set.range b)) :
    T ω = -ω := by
  induction hω using Submodule.span_induction with
  | mem ω hω => obtain ⟨i, rfl⟩ := hω; exact hb i
  | zero => rw [map_zero, neg_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
  | smul c x _ hx => rw [h.smul_base hσ, hx, smul_neg]

/-- **The group theory of the invariance.** `T_ι` is `-1` on the family `b`, `T` sends `b` into
its `k`-span, `σ_ι ∘ σ = σ' ∘ σ_ι` and `σ ∘ σ' = 1`: then `T` and `T'` agree on `b`, and `T ∘ T`
fixes `b`. -/
theorem apply_apply_of_neg {σι σ' : K →+* K} {Tι T' : Ω[K⁄k] →+ Ω[K⁄k]} (hι : IsPush σι Tι)
    (h : IsPush σ T) (h' : IsPush σ' T')
    (hσι : ∀ c : k, σι (algebraMap k K c) = algebraMap k K c)
    (hrel : σι.comp σ = σ'.comp σι) (hinv : σ.comp σ' = RingHom.id K) {ι : Type*}
    {b : ι → Ω[K⁄k]} (hneg : ∀ i, Tι (b i) = -b i)
    (hT : ∀ i, T (b i) ∈ Submodule.span k (Set.range b)) (i : ι) : T (T (b i)) = b i := by
  have h1 : Tι.comp T = T'.comp Tι := (hι.comp h).ext (hrel ▸ h'.comp hι)
  have h2 : T.comp T' = AddMonoidHom.id _ := (h.comp h').ext (hinv ▸ IsPush.id)
  have h3 : T (b i) = T' (b i) := by
    have e1 : Tι (T (b i)) = T' (Tι (b i)) := DFunLike.congr_fun h1 (b i)
    rw [hι.apply_eq_neg_of_mem_span hσι hneg (hT i), hneg, map_neg] at e1
    exact neg_injective e1
  rw [h3]
  exact DFunLike.congr_fun h2 (b i)

end IsPush

/-- The coordinates in a basis over `K` of an element of the `R`-span of the basis lie in `R`. -/
theorem repr_mem_range_of_mem_span {R K M ι : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower R K M] (b : Module.Basis ι K M)
    {ω : M} (hω : ω ∈ Submodule.span R (Set.range b)) (i : ι) :
    b.repr ω i ∈ Set.range (algebraMap R K) := by
  classical
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨j, rfl⟩ := hω
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, ha, hc, map_add, Finsupp.add_apply]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨r * a, by
      rw [map_mul, ha, ← algebraMap_smul K r x, map_smul, Finsupp.smul_apply, smul_eq_mul]⟩

end Push

section FunctionField

variable {W : Scheme.{0}} [IsIntegral W]

/-- **The map on function fields restricted to a local ring is the stalk map.** -/
theorem ffMap_stalkMap (f : W ⟶ W) [IsDominant f] (x : W) (s : W.presheaf.stalk (f x)) :
    dominantFunctionFieldMap f (algebraMap _ W.functionField s) =
      algebraMap (W.presheaf.stalk x) W.functionField ((f.stalkMap x).hom s) := by
  obtain ⟨V, hV, t, rfl⟩ := W.presheaf.exists_germ_eq s
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x, hV⟩⟩
  have h1 := dominantFunctionFieldMap_germToFunctionField_of_mem f x V hV (f ⁻¹ᵁ V) hV le_rfl t
  have h2 : (f.stalkMap x).hom ((W.presheaf.germ V (f x) hV).hom t) =
      (W.presheaf.germ (f ⁻¹ᵁ V) x hV).hom ((f.app V).hom t) :=
    Scheme.Hom.germ_stalkMap_apply f V x hV t
  rw [h2]
  refine ((congrArg _ (W.algebraMap_germ_eq_germToFunctionField hV t)).trans h1).trans ?_
  rw [Scheme.Hom.appLE_eq_app]
  exact (W.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ V) (x := x) hV _).symm

/-- `ffMap_stalkMap`, with the stalk map transported along `f x = z`. -/
theorem ffMap_stalkMap_cast (f : W ⟶ W) [IsDominant f] (x : W) {z : W} (h : f x = z)
    (s : W.presheaf.stalk z) :
    dominantFunctionFieldMap f (algebraMap _ W.functionField s) =
      algebraMap (W.presheaf.stalk x) W.functionField ((h ▸ f.stalkMap x).hom s) := by
  cases h
  exact ffMap_stalkMap f x s

end FunctionField

section Geometry

variable (X : Over (Spec (.of ℂ))) [IsIntegral X.left]

attribute [local instance] functionFieldAlgebra

/-- **A regular frame**: a family `b` of rational 1-forms which at every point `x` of `X`
generates, over the local ring `𝒪_{X,x}`, exactly the regular forms at `x` (the `𝒪_{X,x}`-span
of the `d g`, `g ∈ 𝒪_{X,x}`). This is the property of the basis of `exists_regular_basis`. -/
def IsRegularFrame {ι : Type*} (b : ι → Ω[X.left.functionField⁄ℂ]) : Prop :=
  ∀ x : X.left, Submodule.span (X.left.presheaf.stalk x) (Set.range b) =
    Submodule.span (X.left.presheaf.stalk x)
      (Set.range fun g : X.left.presheaf.stalk x =>
        KaehlerDifferential.D ℂ X.left.functionField (algebraMap _ X.left.functionField g))

/-- An endomorphism of `X` over `ℂ` fixes the constants of the function field. -/
theorem ffMap_algebraMap (f : X.left ⟶ X.left) [IsDominant f] (hf : f ≫ X.hom = X.hom) (c : ℂ) :
    dominantFunctionFieldMap f (algebraMap ℂ X.left.functionField c) =
      algebraMap ℂ X.left.functionField c := by
  change dominantFunctionFieldMap f ((X.left.germToFunctionField ⊤).hom
      (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c))) =
    (X.left.germToFunctionField ⊤).hom
      (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c))
  rw [IncidenceAction.ffMap_germ_top]
  congr 1
  conv_rhs => rw [← hf]
  rw [Scheme.Hom.comp_appTop]
  rfl

variable {X}

/-- **The action of an endomorphism preserves regularity**: it sends a regular frame into the
forms regular at every point. -/
theorem IsRegularFrame.push_mem_span_stalk {ι : Type*} {b : ι → Ω[X.left.functionField⁄ℂ]}
    (hb : IsRegularFrame X b) (f : X.left ⟶ X.left) [IsDominant f]
    {T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ]}
    (hT : IsPush (dominantFunctionFieldMap f) T) (k : ι) (x : X.left) :
    T (b k) ∈ Submodule.span (X.left.presheaf.stalk x) (Set.range b) := by
  have hk : b k ∈ Submodule.span (X.left.presheaf.stalk (f x))
      (Set.range fun g : X.left.presheaf.stalk (f x) =>
        KaehlerDifferential.D ℂ X.left.functionField (algebraMap _ X.left.functionField g)) :=
    hb (f x) ▸ Submodule.subset_span ⟨k, rfl⟩
  rw [hb x]
  generalize b k = ω at hk ⊢
  induction hk using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨s, rfl⟩ := hω
    rw [hT.d, ffMap_stalkMap f x s]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul s y _ hy =>
    rw [← algebraMap_smul X.left.functionField s y, hT.smul, ffMap_stalkMap f x s,
      algebraMap_smul]
    exact Submodule.smul_mem _ _ hy

/-- **A rational function regular at every point of a proper integral scheme over `ℂ` is
constant.** -/
theorem exists_eq_algebraMap_of_forall_stalk [IsProper X.hom] (z : X.left.functionField)
    (hz : ∀ x : X.left, z ∈ Set.range (algebraMap (X.left.presheaf.stalk x) X.left.functionField)) :
    ∃ c : ℂ, z = algebraMap ℂ X.left.functionField c := by
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨genericPoint X.left, trivial⟩⟩
  obtain ⟨a, rfl⟩ := exists_germToFunctionField_eq_of_forall_mem_range X.left ⊤ z fun x => hz x.1
  have := isIso_globalSections_of_isAlgClosed ℂ X.hom
  obtain ⟨c, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 this).2 a
  exact ⟨c, rfl⟩

/-- **The action of an endomorphism on a regular basis has constant coefficients.** -/
theorem IsRegularFrame.exists_repr_push [IsProper X.hom] {ι : Type*}
    {b : Module.Basis ι X.left.functionField Ω[X.left.functionField⁄ℂ]} (hb : IsRegularFrame X b)
    (f : X.left ⟶ X.left) [IsDominant f]
    {T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ]}
    (hT : IsPush (dominantFunctionFieldMap f) T) (k i : ι) :
    ∃ c : ℂ, b.repr (T (b k)) i = algebraMap ℂ X.left.functionField c :=
  exists_eq_algebraMap_of_forall_stalk _ fun x =>
    repr_mem_range_of_mem_span b (hb.push_mem_span_stalk f hT k x) i

/-- **The action of an endomorphism preserves the `ℂ`-span of a regular basis.** -/
theorem IsRegularFrame.push_mem_span [IsProper X.hom] {ι : Type*} [Finite ι]
    {b : Module.Basis ι X.left.functionField Ω[X.left.functionField⁄ℂ]} (hb : IsRegularFrame X b)
    (f : X.left ⟶ X.left) [IsDominant f]
    {T : Ω[X.left.functionField⁄ℂ] →+ Ω[X.left.functionField⁄ℂ]}
    (hT : IsPush (dominantFunctionFieldMap f) T) (k : ι) :
    T (b k) ∈ Submodule.span ℂ (Set.range b) := by
  have := Fintype.ofFinite ι
  rw [← b.sum_repr (T (b k))]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, hc⟩ := hb.exists_repr_push f hT k i
  rw [hc, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Geometry

end AbelianPetri.Rigidity
