/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Translate
import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.Precomp
import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.MapExact
import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.Transport
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.RightDerivedPlus

/-!
# The sections of the theta sheaf (route T: T4 and T4′, the formal part)

`Φ^q = Φ^q_{K,N}` is the transform of `Theta/Transform.lean`, `Φ^q(M) = R^q pr₁_*((pr₂^* M ⊗ K) ⊗
pr₁^* N)`; for the Mumford kernel `K = Λ` it is `thetaFunctor L N q`.

## What the consumers need (plan J v3, §2.3)

* T3 uses any morphism `𝒫′ ⟶ Φ²(𝒲)` from an invertible sheaf: nothing from this file.
* T5′ uses, for `θ : 𝒲 ⟶ P` (`P` invertible) with `θ(x₀) w = 0`: `Φ²(θ) ∘ u_𝒲(w) = 0`. This is
  (N1) `Φ²(θ) ∘ u_M(w) = u_{M'}(θ(x₀) w)` together with `u_{M'}(0) = 0`.
* T6 (i) uses, for `θ : 𝒲 ⟶ P` with `θ(x₀) w ≠ 0`: `Φ²(θ) ∘ u_𝒲(w) ≠ 0`. This is (N1) and
  (N2) `u_P(w') ≠ 0` for `P` invertible of class `φ_L(a)`, `w' ≠ 0`.
* T6 (i), (ii) use (N3): `supp(im u_𝒲(w))` is stable under translation by `K(L)`.
* T6 (ii)–(iv), T7 use that the source `𝒫′` of `u` is invertible of class in `Pic⁰`.
Only additivity of `w ↦ u_M(w)` is used (through `u_M(0) = 0`), not `ℂ`-linearity.

## The construction (decision)

Construction B of the plan, in the following form. A *two-step extension* `E` (`TwoStep`) is a
pair of short exact sequences `S₁ : 0 → 𝒪 → A → B → 0`, `S₂ : 0 → B' → G → Q → 0` with a
splice `c : B' ⟶ B` (a class in `Ext²(Q, 𝒪)`). For `M` finite locally free, `E ⊗ M` is again a
two-step extension, functorially in `M`, and for `w : κ ⟶ Q ⊗ M`

  `u_M(w) : Φ⁰(κ) ⟶ Φ⁰(Q ⊗ M) ⟶ Φ¹(B' ⊗ M) ⟶ Φ¹(B ⊗ M) ⟶ Φ²(𝒪 ⊗ M) ≅ Φ²(M)`

(`sectionU`). In the plan `Q = κ = k(x₀)`, `A = L`, `B = B' = L|_{C'}`, `G = L|_{C'}(x₀)`, and
`w ∈ Hom(k(x₀), k(x₀) ⊗ M) = M(x₀)`; `θ(x₀) w` is `w ≫ (Q ⊗ θ)`. Then `𝒫′ = Φ⁰(k(x₀))`.

Why this and not construction A: (N1) is the naturality of the connecting maps
(`Phiδ_naturality`, twice), and (N3) needs only that translation by `b ∈ K(L)` commutes with the
connecting maps; construction A needs the naturality in the sheaf of two one-row Leray
isomorphisms, which the project does not have.

Compatibility of translations with the connecting maps is obtained by construction, not by
chasing the comparisons of `Theta/Translate.lean`: `Φ^•` is the δ-functor `R^• pr₁_*` precomposed
with the exact functor `family` (`phiDelta`); `t_b^* ∘ R^• pr₁_*` and `R^• pr₁_* ∘ (t_b × 𝟙)^*`
are both *universal* δ-functors on `(X × X)`-modules (effaceable by injectives: the pull-back
along an isomorphism is exact and preserves injectives), so the isomorphism in degree `0`
extends uniquely to an isomorphism of δ-functors (`rpushDeltaIso`, Stacks 010T/010U); the
remaining comparison `family ∘ (t_b × 𝟙)^* ≅ family` is an isomorphism of exact functors
(`familyPullbackIso`), and it commutes with the connecting maps because they are natural in the
short exact sequence. The identification `t_b^* 𝒫′ ≅ 𝒫′` is the degree-`0` component of the same
morphism of δ-functors, so no scalar has to be controlled.

About (N2). The neighbours in the long exact sequences do NOT all vanish, and `u_M(w)` is not a
monomorphism: for `M` of class in `Pic⁰`, `Φ⁰(L|_{C'}(x₀) ⊗ M)` is locally free of rank `n + 1`
(`h⁰` of a line bundle of degree `2n + 1` on a curve of genus `n + 1`) and `Φ²(M)` has finite
support. What holds is that both connecting maps are *epimorphisms*:
`Φ¹(G ⊗ M) = 0` (fibres `H¹(C', L(x₀) ⊗ M ⊗ P_a) = 0`, degree `2n + 1 > 2g - 2`; top degree on
the relative curve) and `Φ²(A ⊗ M) = 0` (fibres `H²(X, L ⊗ M ⊗ P_a) = 0`; top degree). So for `w`
an isomorphism `u_M(w)` is an epimorphism onto `Φ²(M)`, which is nonzero
(`Transform.mem_supp_thetaFunctor_iff_of_picZero`). This is the referee's "`H⁰(ℂ_{x₀}) →
H¹(C', K_{C'}) → H²(X, 𝒪)`, both surjective", for all fibres at once.

## What is proved

* `TwoStep`, `δδ`, `δδ_naturality`, `δδ_comm`, `mapExact_δδ`, `epi_δδ`: two-step extensions and
  the double connecting map of any cohomological δ-functor.
* `rpushDeltaIso`: base change along isomorphisms as an isomorphism of δ-functors
  `h^* ∘ R^• f'_* ≅ R^• f_* ∘ g^*`.
* `phiDelta`: the transform as a δ-functor (`phiDelta_functor`, `phiDelta_δ`: components `Phi`,
  connecting maps `Phiδ`, by `rfl`); `exists_phiDelta_pullback_hom`: an automorphism `(g, h)` of
  `pr₁` over `pr₂` with `g^*(K ⊗ pr₁^* N) ≅ K' ⊗ pr₁^* N'` gives a morphism of δ-functors
  `h^* ∘ Φ^•_{K,N} ⟶ Φ^•_{K',N'}`, invertible on every object in every degree.
* `sectionMap`, `sectionU` (`u_M(w)`), `sectionU_zero`, `sectionU_add`.
* (N1) `sectionU_naturality`: `u_M(w) ≫ Φ²(θ) = u_{M'}(w ≫ (Q ⊗ θ))`.
* (N2), formal part: `epi_sectionU`, `sectionU_ne_zero`: if `Φ¹(G ⊗ M) = 0`, `Φ²(A ⊗ M) = 0`,
  `Φ¹(c ⊗ M)` and `Φ⁰(w)` are epimorphisms, then `u_M(w)` is an epimorphism, and it is nonzero
  when `Φ²(M) ≠ 0`.
* (N3) `exists_thetaDelta_translate_hom` (for `b ∈ K(L)`, `t_b^* N ≅ N`: a morphism of
  δ-functors `t_b^* ∘ Φ^•_N ⟶ Φ^•_N`, invertible), `map_sectionU` (it carries `t_b^* u` to `u`),
  `translate_mem_supp_image_sectionU`: `t_b(x) ∈ supp(im u_M(w))` iff `x ∈ supp(im u_M(w))`, for
  every two-step extension, every finite locally free `M`, every coherent `κ` and every `w`.

## What is NOT proved

* The existence of the two-step extension of the plan (a curve `C' ∈ |L|` smooth at `x₀`, the
  sheaf `L|_{C'}(x₀)`), and the two vanishings `Φ¹(L|_{C'}(x₀) ⊗ M) = 0`, `Φ²(L ⊗ M) = 0` for
  `M` invertible of class in `Pic⁰`. They are hypotheses `h₂`, `h₁` of `epi_sectionU`.
* (That `𝒫′ = Φ⁰(k(x₀))` is invertible of class `[L] + φ_L(x₀) + [N]`, and trivial for
  `N = twistN L x₀`, is in `Theta/SectionsPoint.lean`.)
* The identification `Hom(k(x₀), k(x₀) ⊗ M) ≅ M(x₀)` (the fibre), and that a nonzero
  `w : k(x₀) ⟶ k(x₀) ⊗ M` is an isomorphism for `M` invertible (hypothesis `Epi (Φ⁰(w))`).
* `ℂ`-linearity of `w ↦ u_M(w)`; additivity is proved.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

attribute [local instance] tpModulesMonoidal

open Stacks.ProjectionFormula (tensorRightInvertible)
open Stacks.Cohomology.CechDelta (rightDerivedPlusδ rightDerivedPlus_deltaAxioms
  rightDerivedPlusDeltaFunctor)

section Abstract

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]

/-- A two-step extension: two short exact sequences `S₁`, `S₂` and a morphism from the first term
of `S₂` to the last term of `S₁`. -/
structure TwoStep (A : Type u₁) [Category.{v₁} A] [Abelian A] where
  /-- The first short exact sequence. -/
  S₁ : ShortComplex A
  /-- The second short exact sequence. -/
  S₂ : ShortComplex A
  /-- `S₁` is short exact. -/
  h₁ : S₁.ShortExact
  /-- `S₂` is short exact. -/
  h₂ : S₂.ShortExact
  /-- The splice. -/
  c : S₂.X₁ ⟶ S₁.X₃

namespace TwoStep

/-- A morphism of two-step extensions. -/
structure Hom (E E' : TwoStep A) where
  /-- On the first sequence. -/
  φ₁ : E.S₁ ⟶ E'.S₁
  /-- On the second sequence. -/
  φ₂ : E.S₂ ⟶ E'.S₂
  /-- Compatibility with the splice. -/
  comm : E.c ≫ φ₁.τ₃ = φ₂.τ₁ ≫ E'.c

/-- The image of a two-step extension under an exact functor. -/
noncomputable def map (E : TwoStep A) (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] : TwoStep B where
  S₁ := E.S₁.map T
  S₂ := E.S₂.map T
  h₁ := E.h₁.map_of_exact T
  h₂ := E.h₂.map_of_exact T
  c := T.map E.c

/-- A natural transformation of exact functors gives a morphism of the images. -/
noncomputable def mapNatTrans (E : TwoStep A) {T T' : A ⥤ B} [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] [T'.Additive]
    [PreservesFiniteLimits T'] [PreservesFiniteColimits T'] (τ : T ⟶ T') :
    Hom (E.map T) (E.map T') where
  φ₁ := E.S₁.mapNatTrans τ
  φ₂ := E.S₂.mapNatTrans τ
  comm := τ.naturality E.c

end TwoStep

/-- The composite of the two connecting maps of a two-step extension:
`F⁰(S₂.X₃) ⟶ F¹(S₂.X₁) ⟶ F¹(S₁.X₃) ⟶ F²(S₁.X₁)`. -/
noncomputable def δδ (F : DeltaFunctor A B) (E : TwoStep A) :
    (F.functor 0).obj E.S₂.X₃ ⟶ (F.functor 2).obj E.S₁.X₁ :=
  F.δ E.h₂ 0 ≫ (F.functor 1).map E.c ≫ F.δ E.h₁ 1

/-- `δδ` is natural in the two-step extension. -/
theorem δδ_naturality (F : DeltaFunctor A B) {E E' : TwoStep A} (φ : E.Hom E') :
    (F.functor 0).map φ.φ₂.τ₃ ≫ δδ F E' = δδ F E ≫ (F.functor 2).map φ.φ₁.τ₁ := by
  have h2 := F.δ_naturality E.h₂ E'.h₂ φ.φ₂ 0
  have h1 : (F.functor 1).map φ.φ₁.τ₃ ≫ F.δ E'.h₁ 1 = F.δ E.h₁ 1 ≫ (F.functor 2).map φ.φ₁.τ₁ :=
    F.δ_naturality E.h₁ E'.h₁ φ.φ₁ 1
  have hc : (F.functor 1).map φ.φ₂.τ₁ ≫ (F.functor 1).map E'.c =
      (F.functor 1).map E.c ≫ (F.functor 1).map φ.φ₁.τ₃ := by
    rw [← Functor.map_comp, ← Functor.map_comp, φ.comm]
  unfold δδ
  rw [reassoc_of% h2, reassoc_of% hc, h1, Category.assoc, Category.assoc]

/-- A morphism of δ-functors commutes with `δδ`. -/
theorem δδ_comm {F G : DeltaFunctor A B} (t : F ⟶ G) (E : TwoStep A) :
    (t.app 0).app E.S₂.X₃ ≫ δδ G E = δδ F E ≫ (t.app 2).app E.S₁.X₁ := by
  have h2 := t.comm E.h₂ 0
  have h1 : (t.app 1).app E.S₁.X₃ ≫ G.δ E.h₁ 1 = F.δ E.h₁ 1 ≫ (t.app 2).app E.S₁.X₁ :=
    t.comm E.h₁ 1
  have hc := (t.app 1).naturality E.c
  unfold δδ
  rw [reassoc_of% h2, ← reassoc_of% hc, h1, Category.assoc, Category.assoc]

/-- `δδ` of the composite with an exact functor. -/
theorem mapExact_δδ (F : DeltaFunctor A B) (T : B ⥤ C) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (E : TwoStep A) :
    δδ (F.mapExact T) E = T.map (δδ F E) := by
  unfold δδ
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- `δδ` is an epimorphism when the two middle terms are acyclic in the relevant degrees. -/
theorem epi_δδ (F : DeltaFunctor A B) (E : TwoStep A) [Epi ((F.functor 1).map E.c)]
    (h₂ : IsZero ((F.functor 1).obj E.S₂.X₂)) (h₁ : IsZero ((F.functor 2).obj E.S₁.X₂)) :
    Epi (δδ F E) := by
  have e2 : Epi (F.δ E.h₂ 0) := F.epi_δ_of_map_f_eq_zero E.h₂ 0 (h₂.eq_of_tgt _ _)
  have e1 : Epi (F.δ E.h₁ 1) := F.epi_δ_of_map_f_eq_zero E.h₁ 1 (h₁.eq_of_tgt _ _)
  unfold δδ
  infer_instance

end Abstract

section IsoBaseChange

variable {Y Y' Z Z' : Scheme.{0}}
  (g : Y ⟶ Y') (f : Y ⟶ Z) (f' : Y' ⟶ Z') (h : Z ⟶ Z') [IsIso g] [IsIso h]

/-- `h^* ∘ R^• f'_*` is a universal δ-functor. -/
theorem isUniversal_rpush_mapExact (f' : Y' ⟶ Z') :
    ((rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward f')).mapExact
      (Scheme.Modules.pullback h)).IsUniversal := by
  have : (rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward f')).Effaceable :=
    DeltaFunctor.Effaceable.of_isZero_injective _ fun n I _ =>
      CategoryTheory.Functor.isZero_rightDerivedPlus_obj_injective _ _
        (by exact_mod_cast Nat.succ_ne_zero n) I
  have := DeltaFunctor.effaceable_mapExact
    (rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward f')) (Scheme.Modules.pullback h)
  exact DeltaFunctor.isUniversal_of_effaceable _

/-- `R^• f_* ∘ g^*` is a universal δ-functor, for `g` an isomorphism. -/
theorem isUniversal_rpush_precomp :
    ((rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward f)).precomp
      (Scheme.Modules.pullback g)).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ =>
    CategoryTheory.Functor.isZero_rightDerivedPlus_obj_injective _ _
      (by exact_mod_cast Nat.succ_ne_zero n) ((Scheme.Modules.pullback g).obj I)

/-- Base change along isomorphisms, as an isomorphism of δ-functors. -/
noncomputable def rpushDeltaIso (w : g ≫ f' = f ≫ h) :
    (rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward f')).mapExact
        (Scheme.Modules.pullback h) ≅
      (rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward f)).precomp
        (Scheme.Modules.pullback g) :=
  haveI := isUniversal_rpush_mapExact h f'
  haveI := isUniversal_rpush_precomp g f
  DeltaFunctor.IsUniversal.isoOfIso
    (Functor.isoWhiskerRight (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso
        (Scheme.Modules.pushforward f')) _ ≪≫
      pushforwardPullbackIso g f f' h w ≪≫
      Functor.isoWhiskerLeft _ (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso
        (Scheme.Modules.pushforward f)).symm)

end IsoBaseChange

section Transform

variable (X : Over (Spec (.of ℂ)))
  (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]

/-- The transform as a δ-functor. -/
noncomputable def phiDelta : DeltaFunctor X.left.Modules X.left.Modules :=
  (rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward (fst X X).left)).precomp
    (family X K N)

/-- Its components are `Phi`. -/
theorem phiDelta_functor (q : ℕ) : (phiDelta X K N).functor q = Phi X K N q := rfl

/-- Its connecting maps are `Phiδ`. -/
theorem phiDelta_δ {S : ShortComplex X.left.Modules} (hS : S.ShortExact) (q : ℕ) :
    (phiDelta X K N).δ hS q = Phiδ X K N hS q := rfl

omit [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] in
/-- The family and an automorphism: `g^*((pr₂^* M ⊗ K) ⊗ pr₁^* N) ≅ (pr₂^* M ⊗ K') ⊗ pr₁^* N'`
naturally in `M`, for `g` over `pr₂` and an isomorphism of kernels. -/
noncomputable def familyPullbackIso (g : (X ⊗ X).left ⟶ (X ⊗ X).left)
    (w₂ : g ≫ (snd X X).left = (snd X X).left) (K' : (X ⊗ X).left.Modules) (N' : X.left.Modules)
    (e : (Scheme.Modules.pullback g).obj
        (tens _ K ((Scheme.Modules.pullback (fst X X).left).obj N)) ≅
      tens _ K' ((Scheme.Modules.pullback (fst X X).left).obj N')) :
    family X K N ⋙ Scheme.Modules.pullback g ≅ family X K' N' :=
  show (Scheme.Modules.pullback (snd X X).left ⋙ (tensorRightInvertible (X ⊗ X).left K ⋙
      tensorRightInvertible (X ⊗ X).left ((Scheme.Modules.pullback (fst X X).left).obj N))) ⋙
      Scheme.Modules.pullback g ≅ _ from
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ (tensorRightCompIso K _)) _ ≪≫
    (show _ ≅ Scheme.Modules.pullback (snd X X).left ⋙
        (tensorRightInvertible (X ⊗ X).left
          (tens _ K ((Scheme.Modules.pullback (fst X X).left).obj N)) ⋙
        Scheme.Modules.pullback g) from Iso.refl _) ≪≫
    Functor.isoWhiskerLeft _ (pullbackTensorRightIso g _) ≪≫
    (show _ ≅ (Scheme.Modules.pullback (snd X X).left ⋙ Scheme.Modules.pullback g) ⋙
        tensorRightInvertible (X ⊗ X).left ((Scheme.Modules.pullback g).obj
          (tens _ K ((Scheme.Modules.pullback (fst X X).left).obj N))) from Iso.refl _) ≪≫
    Functor.isoWhiskerRight
      (Scheme.Modules.pullbackComp g (snd X X).left ≪≫ Scheme.Modules.pullbackCongr w₂) _ ≪≫
    Functor.isoWhiskerLeft _ (tensorRightCongr e) ≪≫
    Functor.isoWhiskerLeft _ (tensorRightCompIso K' _).symm

variable (K' : (X ⊗ X).left.Modules) (N' : X.left.Modules)
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K' 1]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N' 1]

/-- **The action of an automorphism on the transform, compatible with the connecting maps.** -/
theorem exists_phiDelta_pullback_hom (g : (X ⊗ X).left ⟶ (X ⊗ X).left) (h : X.left ⟶ X.left)
    [IsIso g] [IsIso h] (w₁ : g ≫ (fst X X).left = (fst X X).left ≫ h)
    (w₂ : g ≫ (snd X X).left = (snd X X).left)
    (e : (Scheme.Modules.pullback g).obj
        (tens _ K ((Scheme.Modules.pullback (fst X X).left).obj N)) ≅
      tens _ K' ((Scheme.Modules.pullback (fst X X).left).obj N')) :
    ∃ t : (phiDelta X K N).mapExact (Scheme.Modules.pullback h) ⟶ phiDelta X K' N',
      ∀ (n : ℕ) (Y : X.left.Modules), IsIso ((t.app n).app Y) := by
  let D := rightDerivedPlusDeltaFunctor (Scheme.Modules.pushforward (fst X X).left)
  let ρ := rpushDeltaIso g (fst X X).left (fst X X).left h w₁
  let κ := familyPullbackIso X K N g w₂ K' N' e
  let t₁ : (phiDelta X K N).mapExact (Scheme.Modules.pullback h) ⟶
      (D.precomp (Scheme.Modules.pullback g)).precomp (family X K N) :=
    { app := fun n => Functor.whiskerLeft (family X K N) (ρ.hom.app n)
      comm := fun hS n => ρ.hom.comm (hS.map_of_exact (family X K N)) n }
  let t₂ : (D.precomp (Scheme.Modules.pullback g)).precomp (family X K N) ⟶
      D.precomp (family X K N ⋙ Scheme.Modules.pullback g) :=
    { app := fun n => 𝟙 _
      comm := fun hS n => (Category.id_comp _).trans (Category.comp_id _).symm }
  let t₃ : D.precomp (family X K N ⋙ Scheme.Modules.pullback g) ⟶ phiDelta X K' N' :=
    D.precompNatTrans κ.hom
  refine ⟨t₁ ≫ t₂ ≫ t₃, fun n Y => ?_⟩
  have h1 : IsIso ((ρ.hom.app n).app ((family X K N).obj Y)) :=
    ⟨⟨(ρ.inv.app n).app ((family X K N).obj Y),
      congrArg (fun s => (DeltaFunctor.Hom.app s n).app ((family X K N).obj Y)) ρ.hom_inv_id,
      congrArg (fun s => (DeltaFunctor.Hom.app s n).app ((family X K N).obj Y)) ρ.inv_hom_id⟩⟩
  have h3 : IsIso ((D.functor n).map (κ.hom.app Y)) := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ (IsIso.id _) h3)

end Transform

section Sections

variable (X : Over (Spec (.of ℂ)))
  (K : (X ⊗ X).left.Modules) (N : X.left.Modules)
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} K 1]
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
  (E : TwoStep X.left.Modules)

/-- Tensoring on the right with a morphism, as a natural transformation. -/
noncomputable def tensorRightMap {Z : Scheme.{0}} {M M' : Z.Modules} (θ : M ⟶ M') :
    tensorRightInvertible Z M ⟶ tensorRightInvertible Z M' :=
  (tensorRightIso M).hom ≫ (tensoringRight Z.Modules).map θ ≫ (tensorRightIso M').inv

/-- The composite of the two connecting maps of the transform along a two-step extension. -/
noncomputable def phiδδ (E : TwoStep X.left.Modules) :
    (Phi X K N 0).obj E.S₂.X₃ ⟶ (Phi X K N 2).obj E.S₁.X₁ :=
  δδ (phiDelta X K N) E

/-- The same for the extension tensored with a finite locally free `M`. -/
noncomputable def phiδδTens (M : X.left.Modules) [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M] :
    (Phi X K N 0).obj ((tensorRightInvertible X.left M).obj E.S₂.X₃) ⟶
      (Phi X K N 2).obj ((tensorRightInvertible X.left M).obj E.S₁.X₁) :=
  phiδδ X K N (E.map (tensorRightInvertible X.left M))

/-- **The section attached to `w`**: for a two-step extension `E` (from `E.S₁.X₁` to
`E.S₂.X₃`), a finite locally free `M` and `w : κ ⟶ E.S₂.X₃ ⊗ M`, the composite
`Φ⁰(κ) ⟶ Φ⁰(E.S₂.X₃ ⊗ M) ⟶ Φ¹(E.S₂.X₁ ⊗ M) ⟶ Φ¹(E.S₁.X₃ ⊗ M) ⟶ Φ²(E.S₁.X₁ ⊗ M)`. -/
noncomputable def sectionMap (M : X.left.Modules) [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M]
    {κ : X.left.Modules} (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) :
    (Phi X K N 0).obj κ ⟶ (Phi X K N 2).obj ((tensorRightInvertible X.left M).obj E.S₁.X₁) :=
  (Phi X K N 0).map w ≫ phiδδTens X K N E M

variable {M M' : X.left.Modules} [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M]
  [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M'] {κ : X.left.Modules}

/-- `w ↦ sectionMap w` sends `0` to `0`. -/
theorem sectionMap_zero :
    sectionMap X K N E M (0 : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) = 0 := by
  unfold sectionMap
  rw [Functor.map_zero, zero_comp]

/-- `w ↦ sectionMap w` is additive. -/
theorem sectionMap_add (w w' : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) :
    sectionMap X K N E M (w + w') = sectionMap X K N E M w + sectionMap X K N E M w' := by
  unfold sectionMap
  rw [Functor.map_add, Preadditive.add_comp]

/-- Naturality of `phiδδTens` in `M`. -/
theorem phiδδTens_naturality (θ : M ⟶ M') :
    (Phi X K N 0).map ((tensorRightMap θ).app E.S₂.X₃) ≫ phiδδTens X K N E M' =
      phiδδTens X K N E M ≫ (Phi X K N 2).map ((tensorRightMap θ).app E.S₁.X₁) :=
  δδ_naturality (phiDelta X K N) (E.mapNatTrans (tensorRightMap θ))

/-- **(N1) Naturality in `M`.** -/
theorem sectionMap_naturality (θ : M ⟶ M')
    (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) :
    sectionMap X K N E M w ≫ (Phi X K N 2).map ((tensorRightMap θ).app E.S₁.X₁) =
      sectionMap X K N E M' (w ≫ (tensorRightMap θ).app E.S₂.X₃) := by
  unfold sectionMap
  rw [Functor.map_comp, Category.assoc, Category.assoc, phiδδTens_naturality]

/-- **(N2), formal part.** If `Φ¹(E.S₂.X₂ ⊗ M) = 0` and `Φ²(E.S₁.X₂ ⊗ M) = 0`, the splice is an
epimorphism after `Φ¹(- ⊗ M)` and `Φ⁰(w)` is an epimorphism, the section is an epimorphism. -/
theorem epi_sectionMap (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃)
    [Epi ((Phi X K N 0).map w)]
    [Epi ((Phi X K N 1).map ((tensorRightInvertible X.left M).map E.c))]
    (h₂ : IsZero ((Phi X K N 1).obj ((tensorRightInvertible X.left M).obj E.S₂.X₂)))
    (h₁ : IsZero ((Phi X K N 2).obj ((tensorRightInvertible X.left M).obj E.S₁.X₂))) :
    Epi (sectionMap X K N E M w) := by
  have : Epi (phiδδTens X K N E M) := by
    have : Epi (((phiDelta X K N).functor 1).map (E.map (tensorRightInvertible X.left M)).c) :=
      ‹Epi ((Phi X K N 1).map ((tensorRightInvertible X.left M).map E.c))›
    exact epi_δδ (phiDelta X K N) (E.map (tensorRightInvertible X.left M)) h₂ h₁
  unfold sectionMap
  infer_instance

/-- **(N3), formal part.** A morphism of δ-functors `T ∘ Φ^• ⟶ Φ^•` (for an exact `T`) carries
`T(u)` to `u`, for every section `u`. -/
theorem map_sectionMap (T : X.left.Modules ⥤ X.left.Modules) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (t : (phiDelta X K N).mapExact T ⟶ phiDelta X K N)
    (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) :
    T.map (sectionMap X K N E M w) ≫
        (t.app 2).app ((tensorRightInvertible X.left M).obj E.S₁.X₁) =
      (t.app 0).app κ ≫ sectionMap X K N E M w := by
  have h1 : T.map (phiδδTens X K N E M) ≫
      (t.app 2).app ((tensorRightInvertible X.left M).obj E.S₁.X₁) =
      (t.app 0).app ((tensorRightInvertible X.left M).obj E.S₂.X₃) ≫ phiδδTens X K N E M := by
    have h := δδ_comm t (E.map (tensorRightInvertible X.left M))
    rw [mapExact_δδ] at h
    exact h.symm
  have h0 : T.map ((Phi X K N 0).map w) ≫
      (t.app 0).app ((tensorRightInvertible X.left M).obj E.S₂.X₃) =
      (t.app 0).app κ ≫ (Phi X K N 0).map w := (t.app 0).naturality w
  unfold sectionMap
  exact ((congrArg (· ≫ _) (T.map_comp _ _)).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) h1).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) h0)).trans (Category.assoc _ _ _)))

/-- For an extension starting at `𝒪`: `E.S₁.X₁ ⊗ M ≅ M`. -/
noncomputable def unitTwist (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (M : X.left.Modules) : (tensorRightInvertible X.left M).obj E.S₁.X₁ ≅ M :=
  (tensorRightInvertible X.left M).mapIso e₁ ≪≫ (λ_ M)

omit [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M]
  [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M'] in
/-- `unitTwist` is natural in `M`. -/
theorem unitTwist_naturality (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (θ : M ⟶ M') :
    (tensorRightMap θ).app E.S₁.X₁ ≫ (unitTwist X E e₁ M').hom =
      (unitTwist X E e₁ M).hom ≫ θ := by
  have h1 : (tensorRightMap θ).app (SheafOfModules.unit X.left.ringCatSheaf) ≫ (λ_ M').hom =
      (λ_ M).hom ≫ θ := by
    have : (tensorRightMap θ).app (SheafOfModules.unit X.left.ringCatSheaf) =
        (𝟙_ X.left.Modules) ◁ θ := (Category.id_comp _).trans (Category.comp_id _)
    rw [this]
    exact leftUnitor_naturality θ
  have h2 := (tensorRightMap θ).naturality e₁.hom
  change (tensorRightMap θ).app E.S₁.X₁ ≫
      ((tensorRightInvertible X.left M').map e₁.hom ≫ (λ_ M').hom) =
    ((tensorRightInvertible X.left M).map e₁.hom ≫ (λ_ M).hom) ≫ θ
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (λ_ M').hom) h2.symm)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans (Category.assoc _ _ _).symm))

/-- **The section `u_M(w) : Φ⁰(κ) ⟶ Φ²(M)`** of a two-step extension of `E.S₂.X₃` by `𝒪`. -/
noncomputable def sectionU (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    (M : X.left.Modules) [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M]
    {κ : X.left.Modules} (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) :
    (Phi X K N 0).obj κ ⟶ (Phi X K N 2).obj M :=
  sectionMap X K N E M w ≫ (Phi X K N 2).map (unitTwist X E e₁ M).hom

variable (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)

/-- `u_M(0) = 0`. -/
theorem sectionU_zero :
    sectionU X K N E e₁ M (0 : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) = 0 := by
  unfold sectionU
  rw [sectionMap_zero, zero_comp]

/-- `u_M` is additive. -/
theorem sectionU_add (w w' : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) :
    sectionU X K N E e₁ M (w + w') = sectionU X K N E e₁ M w + sectionU X K N E e₁ M w' := by
  unfold sectionU
  rw [sectionMap_add, Preadditive.add_comp]

/-- **(N1)** `Φ²(θ) ∘ u_M(w) = u_{M'}(θ(x₀) w)`, where `θ(x₀) w = w ≫ (E.S₂.X₃ ⊗ θ)`. -/
theorem sectionU_naturality (θ : M ⟶ M')
    (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) :
    sectionU X K N E e₁ M w ≫ (Phi X K N 2).map θ =
      sectionU X K N E e₁ M' (w ≫ (tensorRightMap θ).app E.S₂.X₃) := by
  unfold sectionU
  rw [← sectionMap_naturality, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, unitTwist_naturality]

/-- **(N2), formal part**, for `sectionU`. -/
theorem epi_sectionU (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃)
    [Epi ((Phi X K N 0).map w)]
    [Epi ((Phi X K N 1).map ((tensorRightInvertible X.left M).map E.c))]
    (h₂ : IsZero ((Phi X K N 1).obj ((tensorRightInvertible X.left M).obj E.S₂.X₂)))
    (h₁ : IsZero ((Phi X K N 2).obj ((tensorRightInvertible X.left M).obj E.S₁.X₂))) :
    Epi (sectionU X K N E e₁ M w) := by
  have := epi_sectionMap X K N E w h₂ h₁
  unfold sectionU
  infer_instance

/-- **(N2), formal part: nonvanishing.** Under the hypotheses of `epi_sectionU`, if `Φ²(M) ≠ 0`
then `u_M(w) ≠ 0`. -/
theorem sectionU_ne_zero (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃)
    [Epi ((Phi X K N 0).map w)]
    [Epi ((Phi X K N 1).map ((tensorRightInvertible X.left M).map E.c))]
    (h₂ : IsZero ((Phi X K N 1).obj ((tensorRightInvertible X.left M).obj E.S₂.X₂)))
    (h₁ : IsZero ((Phi X K N 2).obj ((tensorRightInvertible X.left M).obj E.S₁.X₂)))
    (hM : ¬ IsZero ((Phi X K N 2).obj M)) : sectionU X K N E e₁ M w ≠ 0 := by
  intro h0
  have := epi_sectionU X K N E e₁ w h₂ h₁
  refine hM ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← cancel_epi (sectionU X K N E e₁ M w), h0, zero_comp, zero_comp]

/-- **(N3), formal part**, for `sectionU`. -/
theorem map_sectionU (T : X.left.Modules ⥤ X.left.Modules) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (t : (phiDelta X K N).mapExact T ⟶ phiDelta X K N)
    (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) :
    T.map (sectionU X K N E e₁ M w) ≫ (t.app 2).app M =
      (t.app 0).app κ ≫ sectionU X K N E e₁ M w := by
  have h1 := map_sectionMap X K N E T t w
  have h2 : T.map ((Phi X K N 2).map (unitTwist X E e₁ M).hom) ≫ (t.app 2).app M =
      (t.app 2).app ((tensorRightInvertible X.left M).obj E.S₁.X₁) ≫
        (Phi X K N 2).map (unitTwist X E e₁ M).hom :=
    (t.app 2).naturality (unitTwist X E e₁ M).hom
  unfold sectionU
  exact ((congrArg (· ≫ _) (T.map_comp _ _)).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) h2).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) h1)).trans (Category.assoc _ _ _)))

end Sections

section Image

variable {Z : Scheme.{0}} (h : Z ⟶ Z) [IsIso h] {P Q : Z.Modules} (f : P ⟶ Q)

/-- If an automorphism `h` carries the arrow `f` to itself (up to isomorphisms of source and
target), it carries the image of `f` to itself. -/
theorem nonempty_pullback_image_iso (a : (Scheme.Modules.pullback h).obj P ≅ P)
    (c : (Scheme.Modules.pullback h).obj Q ≅ Q)
    (hf : (Scheme.Modules.pullback h).map f ≫ c.hom = a.hom ≫ f) :
    Nonempty ((Scheme.Modules.pullback h).obj (Limits.image f) ≅ Limits.image f) := by
  have he : Epi (a.inv ≫ (Scheme.Modules.pullback h).map (factorThruImage f)) := by
    infer_instance
  have hm : Mono ((Scheme.Modules.pullback h).map (Limits.image.ι f) ≫ c.hom) := by
    infer_instance
  have := strongEpi_of_epi (a.inv ≫ (Scheme.Modules.pullback h).map (factorThruImage f))
  refine ⟨image.isoStrongEpiMono (a.inv ≫ (Scheme.Modules.pullback h).map (factorThruImage f))
    ((Scheme.Modules.pullback h).map (Limits.image.ι f) ≫ c.hom) ?_⟩
  rw [Category.assoc, ← Functor.map_comp_assoc, image.fac, hf, Iso.inv_hom_id_assoc]

/-- The support of the image is then stable under `h`. -/
theorem mem_supp_image_iff [P.IsFiniteType] (a : (Scheme.Modules.pullback h).obj P ≅ P)
    (c : (Scheme.Modules.pullback h).obj Q ≅ Q)
    (hf : (Scheme.Modules.pullback h).map f ≫ c.hom = a.hom ≫ f) (x : Z) :
    h x ∈ _root_.SheafOfModules.supp (Limits.image f : Z.Modules) ↔
      x ∈ _root_.SheafOfModules.supp (Limits.image f : Z.Modules) := by
  obtain ⟨e⟩ := nonempty_pullback_image_iso h f a c hf
  have : (Limits.image f).IsFiniteType := Scheme.Modules.isFiniteType_of_epi (factorThruImage f)
  have h1 := (SheafOfModules.supp_eq_of_iso e).symm.trans (Stacks.Modules.supp_pullback h _)
  exact (Set.ext_iff.1 h1 x).symm

end Image

section Mumford

open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

attribute [local instance] isInvertibleModule_fibreBundle isInvertibleModule_invL

/-- For `b ∈ K(L)` and `t_b^* N ≅ N`: `(t_b × 𝟙)^*(Λ ⊗ pr₁^* N) ≅ Λ ⊗ pr₁^* N`. -/
theorem nonempty_translate_kernel_iso_of_mem (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hb : b ∈ KL.kernelSet X L)
    (hN : Nonempty ((Scheme.Modules.pullback (translate X b).left).obj N ≅ N)) :
    Nonempty ((Scheme.Modules.pullback (translate X b ▷ X).left).obj
        (tens _ (KL.mumfordBundle X L) ((Scheme.Modules.pullback (fst X X).left).obj N)) ≅
      tens _ (KL.mumfordBundle X L) ((Scheme.Modules.pullback (fst X X).left).obj N)) := by
  obtain ⟨e⟩ := nonempty_translate_kernel_iso L N b
  obtain ⟨eN⟩ := hN
  have hc : cls (fibreBundle L b) = 0 := by
    rw [cls_fibreBundle]; exact (KL.mem_kernelSet_iff X L b).1 hb
  have hN' : cls (translateTwist L N b) = cls N := by
    rw [KernelsDet.cls_tens, hc, add_zero]; exact KernelsDet.cls_congr eN
  refine KernelsDet.nonempty_iso_of_cls_eq ?_
  rw [KernelsDet.cls_congr e, KernelsDet.cls_tens, KernelsDet.cls_tens, KernelsDet.cls_tens,
    ← schemePullbackClass_cls (snd X X).left (fibreBundle L b), hc,
    ← schemePullbackClass_cls (fst X X).left (translateTwist L N b), hN',
    ← schemePullbackClass_cls (fst X X).left N,
    show Stacks.Picard.schemePullbackClass (snd X X).left
      (0 : Stacks.Picard.ofScheme X.left) = 0 from
      map_zero (Stacks.Picard.schemePullbackClassHom (snd X X).left), zero_add]

/-- **`K(L)`-equivariance of the transform as a δ-functor**: for `b ∈ K(L)` and `t_b^* N ≅ N`
there is a morphism of δ-functors `t_b^* ∘ Φ^•_N ⟶ Φ^•_N`, an isomorphism in every degree. -/
theorem exists_thetaDelta_translate_hom (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hb : b ∈ KL.kernelSet X L)
    (hN : Nonempty ((Scheme.Modules.pullback (translate X b).left).obj N ≅ N)) :
    ∃ t : (phiDelta X (KL.mumfordBundle X L) N).mapExact
        (Scheme.Modules.pullback (translate X b).left) ⟶ phiDelta X (KL.mumfordBundle X L) N,
      ∀ (n : ℕ) (Y : X.left.Modules), IsIso ((t.app n).app Y) := by
  have : Stacks.Ample.IsInvertibleModule X.left N := isInvertible_of_rankOne N
  obtain ⟨e⟩ := nonempty_translate_kernel_iso_of_mem L N b hb hN
  exact exists_phiDelta_pullback_hom X _ N _ N _ _ (translate_whiskerRight_fst b)
    (translate_whiskerRight_snd b) e

/-- **(N3) The support of the image of a section is stable under `K(L)`.** -/
theorem translate_mem_supp_image_sectionU (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hb : b ∈ KL.kernelSet X L)
    (hN : Nonempty ((Scheme.Modules.pullback (translate X b).left).obj N ≅ N))
    (E : TwoStep X.left.Modules) (e₁ : E.S₁.X₁ ≅ SheafOfModules.unit X.left.ringCatSheaf)
    {M : X.left.Modules} [SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} M] {κ : X.left.Modules}
    (hκ : κ.IsCoherent) (w : κ ⟶ (tensorRightInvertible X.left M).obj E.S₂.X₃) (x : X.left) :
    (translate X b).left x ∈ _root_.SheafOfModules.supp
        (Limits.image (sectionU X (KL.mumfordBundle X L) N E e₁ M w) : X.left.Modules) ↔
      x ∈ _root_.SheafOfModules.supp
        (Limits.image (sectionU X (KL.mumfordBundle X L) N E e₁ M w) : X.left.Modules) := by
  obtain ⟨t, ht⟩ := exists_thetaDelta_translate_hom L N b hb hN
  have : ((Phi X (KL.mumfordBundle X L) N 0).obj κ).IsCoherent := isCoherent_Phi _ N hκ 0
  have : ((Phi X (KL.mumfordBundle X L) N 0).obj κ).IsFiniteType :=
    SheafOfModules.IsCoherent.isFiniteType
  have i0 : IsIso ((t.app 0).app κ) := ht 0 κ
  have i2 : IsIso ((t.app 2).app M) := ht 2 M
  exact mem_supp_image_iff (translate X b).left
    (sectionU X (KL.mumfordBundle X L) N E e₁ M w)
    (show (Scheme.Modules.pullback (translate X b).left).obj
      ((Phi X (KL.mumfordBundle X L) N 0).obj κ) ≅ (Phi X (KL.mumfordBundle X L) N 0).obj κ from
      @asIso _ _ _ _ ((t.app 0).app κ) i0)
    (show (Scheme.Modules.pullback (translate X b).left).obj
      ((Phi X (KL.mumfordBundle X L) N 2).obj M) ≅ (Phi X (KL.mumfordBundle X L) N 2).obj M from
      @asIso _ _ _ _ ((t.app 2).app M) i2)
    (map_sectionU X (KL.mumfordBundle X L) N E e₁ _ t w) x

end Mumford

end AbelianPetri.Spectral.Theta
