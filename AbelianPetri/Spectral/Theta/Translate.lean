/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Transform
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPrecompose
import StacksFrontier.AlgebraicGeometry.Modules.PullbackAnyUniverse

/-!
# Translations and the theta transform (route T: T1 (c), and the formal part of T4, T4′)

`X` is an abelian surface over `ℂ`, `Λ = μ^* L ⊗ pr₂^* L^∨` the project's two-factor Mumford
bundle, `Φ^q_N(M) = R^q pr₁_*((pr₂^* M ⊗ Λ) ⊗ pr₁^* N)` the transform of
`Theta/Transform.lean`, `t_b` the translation by a `ℂ`-point `b` and `P_b = t_b^* L ⊗ L⁻¹`
(`KLVanish.fibreBundle`).

## What is proved

* Base change along isomorphisms is formal. For a commutative square `g ≫ f' = f ≫ h` of
  schemes with `g`, `h` isomorphisms: `pushforwardPullbackIso` (`h^* f'_* ≅ f_* g^*`),
  `rightDerivedPullbackIso`, `rpushPullbackIso` (`h^* ∘ R^q f'_* ≅ R^q f_* ∘ g^*` for every
  `q`, an isomorphism of functors, so natural in the sheaf). Pull-back along an isomorphism is
  the push-forward along the inverse (`pullbackIsoPushforwardInv`), hence exact and preserving
  injectives; the derived functors are then moved by Stacks' `rightDerivedCompIso` and
  `rightDerivedCompNatIsoOfPreservesInjectiveObjects`. No flatness is used.
* Tensoring as a functor: `tensorRightIso`, `tensorRightCongr`, `tensorRightCompIso`,
  `pullbackTensorRightIso` (`g^*(- ⊗ A) ≅ g^*(-) ⊗ g^* A`), all natural.
* The transform with a general kernel: `phiIsoPhi0` (the twist put into the kernel),
  `phi0Congr`, `phi0TensorIso` (`Φ₀_T(M ⊗ P) ≅ Φ₀_{pr₂^* P ⊗ T}(M)`), `phi0PullbackIso` and
  `phiPullbackIso`: for automorphisms `g` of `X × X` and `h` of `X` with `pr₁ g = h pr₁`,
  `pr₂ g = pr₂` and an isomorphism of kernels `g^*(K ⊗ pr₁^* N) ≅ pr₂^* P ⊗ (K' ⊗ pr₁^* N')`,
  `h^* Φ^q_{K,N}(M) ≅ Φ^q_{K',N'}(M ⊗ P)` naturally in `M`.
* The Mumford bundle under `t_b × 𝟙`: `cls_mumfordBundle_translate`, `translate_whiskerRight_mul`
  (`μ (t_b × 𝟙) = t_b μ`) and `nonempty_translate_kernel_iso`:
  `(t_b × 𝟙)^*(Λ ⊗ pr₁^* N) ≅ pr₂^* P_b ⊗ (Λ ⊗ pr₁^*(t_b^* N ⊗ P_b))`. For `N = 𝒪` this is
  `(t_b × 𝟙)^* Λ ≅ Λ ⊗ pr₁^* P_b ⊗ pr₂^* P_b`: with the two-factor `Λ` BOTH lines appear. With
  the symmetric `Λ₃ = Λ ⊗ pr₁^* L⁻¹` (the case `N = L⁻¹`) the line on the first factor cancels:
  `t_b^* L⁻¹ ⊗ P_b ≅ L⁻¹`, which is the referee's `(t_b × 𝟙)^* Λ₃ ≅ Λ₃ ⊗ pr₂^* P_b`.
  The isomorphism is obtained from the equality of Picard classes (theorem of the square in the
  form `KLVanish.phi_mem_picZero`), so only its existence is stated.
* The action on the transform: `nonempty_thetaFunctor_translate_iso`,
  `t_b^* Φ^q_N(M) ≅ Φ^q_{N'}(M ⊗ P_b)` with `N' = t_b^* N ⊗ P_b` (`translateTwist`), as an
  isomorphism of functors of `M`, for every `q`.
* Supports: `mem_supp_thetaFunctor_tens_fibreBundle_iff`, `x ∈ Supp Φ^q(M ⊗ P_b)` iff
  `t_b(x) ∈ Supp Φ^q(M)` for `M` coherent and any twists.
* T1 (c): `nonempty_thetaFunctor_fibreBundle_iso`, `nonempty_thetaFunctor_iso_of_cls_eq_phi`:
  for `M` invertible of class `φ_L(b)`, `Φ^q_{N'}(M) ≅ t_b^*(R^q pr₁_* Λ ⊗ N)`; for `q = 2` this
  is `t_b^*(KL.R2 X L ⊗ N)`: the transform of `M` is a translate of `KL.R2 X L` tensored with a
  line.
* `K(L)`: `schemePullbackClass_translate_of_mem_picZero` (classes of `Pic⁰` are translation
  invariant), `nonempty_pullback_translate_iso_of_mem` (`t_b^* N ≅ N` for `b ∈ K(L)` and
  `[N] ∈ ℤ[L] + Pic⁰`), `nonempty_thetaFunctor_translate_iso_of_mem` (`t_b^* Φ^q_N ≅ Φ^q_N` as
  functors), `exists_translate_equivariance` (the same as naturality squares for
  `(thetaFunctor L N q).map w`), `translate_mem_supp_thetaFunctor_iff` (the support of
  `Φ^q(M)` is stable under `K(L)`).

## What is not proved

* Compatibility of these isomorphisms with the connecting maps `Phiδ`. The isomorphism of
  functors is built from four comparisons of right derived functors, none of which is known here
  to commute with the connecting maps. T4's `u_w` (construction B: two connecting maps) and its
  `K(L)`-equivariance (T4′) need exactly this, and are not in this file.
* An explicit isomorphism in `nonempty_translate_kernel_iso` (only `Nonempty`), hence no
  statement about the scalar by which `t_b`, `b ∈ K(L)`, acts on a stalk.
* The transport of a statement on the stalks of `KL.R2 X L` at the points of `K(L)` (cyclic, of
  length one) to the stalks of `t_b^*(KL.R2 X L ⊗ N)` at the points of the coset: the stalk of a
  pull-back along an isomorphism is not identified here. That the stalks at the points of the
  coset are nonzero is `Transform.mem_supp_thetaFunctor_iff_of_picZero`.
* `supp_pullback` is used for a module of finite type, so the support statements ask `M`
  coherent.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

open Stacks.ProjectionFormula (tensorRightInvertible)

attribute [local instance] tpModulesMonoidal

section IsoBaseChange

variable {Y Y' Z Z' : Scheme.{0}}

/-- Along an isomorphism, the pull-back is the push-forward along the inverse. -/
noncomputable def pullbackIsoPushforwardInv (g : Y ⟶ Y') [IsIso g] :
    Scheme.Modules.pullback g ≅ Scheme.Modules.pushforward (inv g) :=
  (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjointUniq
    (Scheme.Hom.pushforwardEquivalenceOfIsIso.{0, 0} g).symm.toAdjunction

/-- Along an isomorphism `g`, the push-forward is left adjoint to the pull-back. -/
noncomputable def pushforwardPullbackAdjunction (g : Y ⟶ Y') [IsIso g] :
    Scheme.Modules.pushforward g ⊣ Scheme.Modules.pullback g :=
  (Scheme.Hom.pushforwardEquivalenceOfIsIso.{0, 0} g).toAdjunction.ofNatIsoRight
    (pullbackIsoPushforwardInv g).symm

instance (g : Y ⟶ Y') [IsIso g] : (Scheme.Modules.pullback g).IsRightAdjoint :=
  (pushforwardPullbackAdjunction g).isRightAdjoint

instance (g : Y ⟶ Y') [IsIso g] : (Scheme.Modules.pullback g).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (pushforwardPullbackAdjunction g)

variable (g : Y ⟶ Y') (f : Y ⟶ Z) (f' : Y' ⟶ Z') (h : Z ⟶ Z') [IsIso g] [IsIso h]

/-- **Base change along isomorphisms**, underived: for a commutative square `g ≫ f' = f ≫ h`
with `g` and `h` isomorphisms, `h^* f'_* ≅ f_* g^*`. -/
noncomputable def pushforwardPullbackIso (w : g ≫ f' = f ≫ h) :
    Scheme.Modules.pushforward f' ⋙ Scheme.Modules.pullback h ≅
      Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward f :=
  Functor.isoWhiskerLeft _ (pullbackIsoPushforwardInv h) ≪≫
    Scheme.Modules.pushforwardComp f' (inv h) ≪≫
    Scheme.Modules.pushforwardCongr
      (show f' ≫ inv h = inv g ≫ f by rw [IsIso.comp_inv_eq, Category.assoc, ← w,
        IsIso.inv_hom_id_assoc]) ≪≫
    (Scheme.Modules.pushforwardComp (inv g) f).symm ≪≫
    Functor.isoWhiskerRight (pullbackIsoPushforwardInv g).symm _

/-- **Base change along isomorphisms for the higher direct images**, as `rightDerived`. -/
noncomputable def rightDerivedPullbackIso (w : g ≫ f' = f ≫ h) (q : ℕ) :
    (Scheme.Modules.pushforward f').rightDerived q ⋙ Scheme.Modules.pullback h ≅
      Scheme.Modules.pullback g ⋙ (Scheme.Modules.pushforward f).rightDerived q :=
  (Functor.rightDerivedCompIso (Scheme.Modules.pushforward f') (Scheme.Modules.pullback h) q).symm
    ≪≫ Functor.rightDerivedIsoOfNatIso (pushforwardPullbackIso g f f' h w) q ≪≫
    Functor.rightDerivedCompNatIsoOfPreservesInjectiveObjects (Scheme.Modules.pullback g)
      (Scheme.Modules.pushforward f) q

/-- **Base change along isomorphisms for `R^q f_*`** (the project's `rightDerivedPlus`):
`h^* ∘ R^q f'_* ≅ R^q f_* ∘ g^*`, naturally in the sheaf. -/
noncomputable def rpushPullbackIso (w : g ≫ f' = f ≫ h) (q : ℕ) :
    (Scheme.Modules.pushforward f').rightDerivedPlus (q : ℤ) ⋙ Scheme.Modules.pullback h ≅
      Scheme.Modules.pullback g ⋙ (Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ) :=
  Functor.isoWhiskerRight (Stacks.DerivedIndexing.rightDerivedIso
      (Scheme.Modules.pushforward f') q).symm _ ≪≫
    rightDerivedPullbackIso g f f' h w q ≪≫
    Functor.isoWhiskerLeft _ (Stacks.DerivedIndexing.rightDerivedIso
      (Scheme.Modules.pushforward f) q)

end IsoBaseChange

section TensorRight

variable {Y Z : Scheme.{0}}

/-- `tensorRightInvertible` is tensoring on the right in the monoidal structure. -/
noncomputable def tensorRightIso (H : Z.Modules) : tensorRightInvertible Z H ≅ tensorRight H :=
  NatIso.ofComponents
    (fun M => (Iso.refl _ : (tensorRightInvertible Z H).obj M ≅ (tensorRight H).obj M)) (by
    intro M M' g
    have h : (tensorRightInvertible Z H).map g = g ▷ H :=
      Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ g (𝟙 H)
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

/-- Tensoring on the right by isomorphic modules. -/
noncomputable def tensorRightCongr {H H' : Z.Modules} (e : H ≅ H') :
    tensorRightInvertible Z H ≅ tensorRightInvertible Z H' :=
  tensorRightIso H ≪≫ (tensoringRight Z.Modules).mapIso e ≪≫ (tensorRightIso H').symm

/-- `(- ⊗ A) ⊗ B ≅ - ⊗ (A ⊗ B)`, naturally. -/
noncomputable def tensorRightCompIso (A B : Z.Modules) :
    tensorRightInvertible Z A ⋙ tensorRightInvertible Z B ≅ tensorRightInvertible Z (tens Z A B) :=
  Functor.isoWhiskerRight (tensorRightIso A) _ ≪≫ Functor.isoWhiskerLeft _ (tensorRightIso B) ≪≫
    (tensorRightTensor A B).symm ≪≫ (tensorRightIso (tens Z A B)).symm

/-- `g^*(- ⊗ A) ≅ g^*(-) ⊗ g^* A`, naturally. -/
noncomputable def pullbackTensorRightIso (g : Y ⟶ Z) (A : Z.Modules) :
    tensorRightInvertible Z A ⋙ Scheme.Modules.pullback g ≅
      Scheme.Modules.pullback g ⋙ tensorRightInvertible Y ((Scheme.Modules.pullback g).obj A) :=
  Functor.isoWhiskerRight (tensorRightIso A) _ ≪≫
    (NatIso.ofComponents (fun M => TorPart.pbTensor g M A)
      (fun f => TorPart.pbTensor_naturality g f A) :
      tensorRight A ⋙ Scheme.Modules.pullback g ≅
        Scheme.Modules.pullback g ⋙ tensorRight ((Scheme.Modules.pullback g).obj A)) ≪≫
    Functor.isoWhiskerLeft _ (tensorRightIso ((Scheme.Modules.pullback g).obj A)).symm

end TensorRight


section Transform

variable (X : Over (Spec (.of ℂ)))

/-- `Φ^q_{K,N} ≅ Φ₀^q_{K ⊗ pr₁^* N}`: the twist put into the kernel. -/
noncomputable def phiIsoPhi0 (K : (X ⊗ X).left.Modules) (N : X.left.Modules) (q : ℕ) :
    Phi X K N q ≅
      Phi0 X (tens _ K ((Scheme.Modules.pullback (fst X X).left).obj N)) q :=
  show Scheme.Modules.pullback (snd X X).left ⋙
      (tensorRightInvertible (X ⊗ X).left K ⋙
        tensorRightInvertible (X ⊗ X).left ((Scheme.Modules.pullback (fst X X).left).obj N)) ⋙
      (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ) ≅ _ from
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorRightCompIso K _) _)

/-- Isomorphic kernels give isomorphic transforms. -/
noncomputable def phi0Congr {T T' : (X ⊗ X).left.Modules} (e : T ≅ T') (q : ℕ) :
    Phi0 X T q ≅ Phi0 X T' q :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorRightCongr e) _)

/-- `Φ₀^q_T(M ⊗ P) ≅ Φ₀^q_{pr₂^* P ⊗ T}(M)`, naturally in `M`. -/
noncomputable def phi0TensorIso (T : (X ⊗ X).left.Modules) (P : X.left.Modules) (q : ℕ) :
    tensorRightInvertible X.left P ⋙ Phi0 X T q ≅
      Phi0 X (tens _ ((Scheme.Modules.pullback (snd X X).left).obj P) T) q :=
  show (tensorRightInvertible X.left P ⋙ Scheme.Modules.pullback (snd X X).left) ⋙
      tensorRightInvertible (X ⊗ X).left T ⋙
      (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ) ≅ _ from
  Functor.isoWhiskerRight (pullbackTensorRightIso (snd X X).left P) _ ≪≫
    (show _ ≅ Scheme.Modules.pullback (snd X X).left ⋙
        (tensorRightInvertible (X ⊗ X).left ((Scheme.Modules.pullback (snd X X).left).obj P) ⋙
          tensorRightInvertible (X ⊗ X).left T) ⋙
        (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ) from Iso.refl _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorRightCompIso _ T) _)

/-- **The transform and an automorphism of the base**: for isomorphisms `g` of `X × X` and `h`
of `X` with `pr₁ ∘ g = h ∘ pr₁` and `pr₂ ∘ g = pr₂`, `h^* Φ₀^q_T(M) ≅ Φ₀^q_{g^* T}(M)`,
naturally in `M`. -/
noncomputable def phi0PullbackIso (g : (X ⊗ X).left ⟶ (X ⊗ X).left) (h : X.left ⟶ X.left)
    [IsIso g] [IsIso h] (w₁ : g ≫ (fst X X).left = (fst X X).left ≫ h)
    (w₂ : g ≫ (snd X X).left = (snd X X).left) (T : (X ⊗ X).left.Modules) (q : ℕ) :
    Phi0 X T q ⋙ Scheme.Modules.pullback h ≅ Phi0 X ((Scheme.Modules.pullback g).obj T) q :=
  show Scheme.Modules.pullback (snd X X).left ⋙ tensorRightInvertible (X ⊗ X).left T ⋙
      (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ) ⋙
      Scheme.Modules.pullback h ≅ _ from
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (rpushPullbackIso g (fst X X).left (fst X X).left h w₁ q)) ≪≫
    (show _ ≅ Scheme.Modules.pullback (snd X X).left ⋙
        (tensorRightInvertible (X ⊗ X).left T ⋙ Scheme.Modules.pullback g) ⋙
        (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ) from Iso.refl _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (pullbackTensorRightIso g T) _) ≪≫
    (show _ ≅ (Scheme.Modules.pullback (snd X X).left ⋙ Scheme.Modules.pullback g) ⋙
        tensorRightInvertible (X ⊗ X).left ((Scheme.Modules.pullback g).obj T) ⋙
        (Scheme.Modules.pushforward (fst X X).left).rightDerivedPlus (q : ℤ) from Iso.refl _) ≪≫
    Functor.isoWhiskerRight
      (Scheme.Modules.pullbackComp g (snd X X).left ≪≫ Scheme.Modules.pullbackCongr w₂) _

/-- **The action of an automorphism on the transform.** With `g`, `h` as in `phi0PullbackIso`
and an isomorphism `g^*(K ⊗ pr₁^* N) ≅ pr₂^* P ⊗ (K' ⊗ pr₁^* N')` of kernels:
`h^* Φ^q_{K,N}(M) ≅ Φ^q_{K',N'}(M ⊗ P)`, naturally in `M`. -/
noncomputable def phiPullbackIso (g : (X ⊗ X).left ⟶ (X ⊗ X).left) (h : X.left ⟶ X.left)
    [IsIso g] [IsIso h] (w₁ : g ≫ (fst X X).left = (fst X X).left ≫ h)
    (w₂ : g ≫ (snd X X).left = (snd X X).left) (K K' : (X ⊗ X).left.Modules)
    (N N' P : X.left.Modules)
    (e : (Scheme.Modules.pullback g).obj
        (tens _ K ((Scheme.Modules.pullback (fst X X).left).obj N)) ≅
      tens _ ((Scheme.Modules.pullback (snd X X).left).obj P)
        (tens _ K' ((Scheme.Modules.pullback (fst X X).left).obj N'))) (q : ℕ) :
    Phi X K N q ⋙ Scheme.Modules.pullback h ≅ tensorRightInvertible X.left P ⋙ Phi X K' N' q :=
  Functor.isoWhiskerRight (phiIsoPhi0 X K N q) _ ≪≫ phi0PullbackIso X g h w₁ w₂ _ q ≪≫
    phi0Congr X e q ≪≫ (phi0TensorIso X _ P q).symm ≪≫
    Functor.isoWhiskerLeft _ (phiIsoPhi0 X K' N' q).symm

end Transform

section Mumford

open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

attribute [local instance] isInvertibleModule_fibreBundle
  isInvertibleModule_invL

/-- Translations are isomorphisms over `ℂ`. -/
instance isIso_translate (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : IsIso (translate X b) :=
  ⟨⟨translate X b⁻¹, by rw [KL.translate_comp_translate, mul_inv_cancel, KL.translate_one], by
    rw [KL.translate_comp_translate, inv_mul_cancel, KL.translate_one]⟩⟩

instance isIso_translate_whiskerRight_left (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    IsIso (translate X b ▷ X).left :=
  inferInstanceAs (IsIso ((Over.forget _).map (translate X b ▷ X)))

omit [IsAbelianVariety ℂ X] in
/-- `pr₁ ∘ (t_b × 𝟙) = t_b ∘ pr₁`. -/
theorem translate_whiskerRight_fst (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (translate X b ▷ X).left ≫ (fst X X).left = (fst X X).left ≫ (translate X b).left := by
  rw [← Over.comp_left, ← Over.comp_left, whiskerRight_fst]

omit [IsAbelianVariety ℂ X] in
/-- `pr₂ ∘ (t_b × 𝟙) = pr₂`. -/
theorem translate_whiskerRight_snd (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (translate X b ▷ X).left ≫ (snd X X).left = (snd X X).left := by
  rw [← Over.comp_left, whiskerRight_snd]

/-- `μ ∘ (t_b × 𝟙) = t_b ∘ μ`. -/
theorem translate_whiskerRight_mul (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (translate X b ▷ X).left ≫ μ[X].left = μ[X].left ≫ (translate X b).left := by
  have : IsCommMonObj X := isCommMonObj_of_isProper_of_geometricallyIntegral X
  rw [← Over.comp_left, ← Over.comp_left, KL.mu_eq, MonObj.comp_mul, whiskerRight_fst,
    whiskerRight_snd, KL.comp_translate_gen, KL.comp_translate_gen, mul_right_comm]

omit [IsAbelianVariety ℂ X] in
/-- `[Λ] = μ^*[L] - pr₂^*[L]`. -/
theorem cls_mumfordBundle_translate :
    cls (KL.mumfordBundle X L) = Stacks.Picard.schemePullbackClass μ[X].left (cls L) -
      Stacks.Picard.schemePullbackClass (snd X X).left (cls L) := by
  have hf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    haveI := KernelsDet.ofRank_one L
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1
  have e : KL.mumfordBundle X L ≅ tens _ ((Scheme.Modules.pullback μ[X].left).obj L)
      ((Scheme.Modules.pullback (snd X X).left).obj (invL X L)) :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨(X ⊗ X).left.toRingedSpace.presheaf, (X ⊗ X).left.toRingedSpace.IsSheaf⟩).obj _).mapIso
      ((Scheme.Modules.pullback (snd X X).left).mapIso (invLIsoDual X L hf).symm)
  rw [KernelsDet.cls_congr e, KernelsDet.cls_tens, ← schemePullbackClass_cls μ[X].left L,
    ← schemePullbackClass_cls (snd X X).left (invL X L), cls_invL, sub_eq_add_neg]
  exact congrArg _ (map_neg (Stacks.Picard.schemePullbackClassHom (snd X X).left) (cls L))

/-- **The Mumford bundle under a translation of the first factor**:
`(t_b × 𝟙)^*(Λ ⊗ pr₁^* N) ≅ pr₂^* P_b ⊗ (Λ ⊗ pr₁^*(t_b^* N ⊗ P_b))`, `P_b = t_b^* L ⊗ L⁻¹`.
In particular `(t_b × 𝟙)^* Λ ≅ Λ ⊗ pr₁^* P_b ⊗ pr₂^* P_b`: for the two-factor Mumford bundle
`Λ = μ^* L ⊗ pr₂^* L⁻¹` both lines appear. -/
theorem nonempty_translate_kernel_iso (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    Nonempty ((Scheme.Modules.pullback (translate X b ▷ X).left).obj
        (tens _ (KL.mumfordBundle X L) ((Scheme.Modules.pullback (fst X X).left).obj N)) ≅
      tens _ ((Scheme.Modules.pullback (snd X X).left).obj (fibreBundle L b))
        (tens _ (KL.mumfordBundle X L) ((Scheme.Modules.pullback (fst X X).left).obj
          (tens _ ((Scheme.Modules.pullback (translate X b).left).obj N) (fibreBundle L b))))) := by
  refine KernelsDet.nonempty_iso_of_cls_eq ?_
  have hadd : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z) (x y : Stacks.Picard.ofScheme Z),
      Stacks.Picard.schemePullbackClass f (x + y) =
        Stacks.Picard.schemePullbackClass f x + Stacks.Picard.schemePullbackClass f y :=
    fun f x y => map_add (Stacks.Picard.schemePullbackClassHom f) x y
  have hsub : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z) (x y : Stacks.Picard.ofScheme Z),
      Stacks.Picard.schemePullbackClass f (x - y) =
        Stacks.Picard.schemePullbackClass f x - Stacks.Picard.schemePullbackClass f y :=
    fun f x y => map_sub (Stacks.Picard.schemePullbackClassHom f) x y
  have h0 : Stacks.Picard.schemePullbackClass μ[X].left (KL.phi X L b) =
      Stacks.Picard.schemePullbackClass (fst X X).left (KL.phi X L b) +
        Stacks.Picard.schemePullbackClass (snd X X).left (KL.phi X L b) := phi_mem_picZero L b
  have key : Stacks.Picard.schemePullbackClass (μ[X].left ≫ (translate X b).left) (cls L) =
      Stacks.Picard.schemePullbackClass μ[X].left (cls L) +
        Stacks.Picard.schemePullbackClass (fst X X).left (KL.phi X L b) +
        Stacks.Picard.schemePullbackClass (snd X X).left (KL.phi X L b) := by
    have h1 : Stacks.Picard.schemePullbackClass μ[X].left (KL.phi X L b) =
        Stacks.Picard.schemePullbackClass (μ[X].left ≫ (translate X b).left) (cls L) -
          Stacks.Picard.schemePullbackClass μ[X].left (cls L) := by
      rw [phi_eq, ← Stacks.Picard.schemePullbackClass_comp]
      exact hsub _ _ _
    rw [h0] at h1
    rw [← sub_eq_iff_eq_add'.symm.mp h1.symm]
    abel
  rw [← schemePullbackClass_cls, KernelsDet.cls_tens, KernelsDet.cls_tens, KernelsDet.cls_tens,
    ← schemePullbackClass_cls (fst X X).left N,
    ← schemePullbackClass_cls (snd X X).left (fibreBundle L b),
    ← schemePullbackClass_cls (fst X X).left, cls_fibreBundle,
    KernelsDet.cls_tens ((Scheme.Modules.pullback (translate X b).left).obj N) (fibreBundle L b),
    ← schemePullbackClass_cls (translate X b).left N, cls_mumfordBundle_translate, cls_fibreBundle,
    hadd, hsub, hadd, Stacks.Picard.schemePullbackClass_comp,
    Stacks.Picard.schemePullbackClass_comp, Stacks.Picard.schemePullbackClass_comp,
    Stacks.Picard.schemePullbackClass_comp, translate_whiskerRight_mul,
    translate_whiskerRight_snd, translate_whiskerRight_fst, key]
  abel

/-- The twist after translation: `t_b^* N ⊗ P_b`. -/
noncomputable abbrev translateTwist (N : X.left.Modules) (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    X.left.Modules :=
  tens X.left ((Scheme.Modules.pullback (translate X b).left).obj N) (fibreBundle L b)

omit [IsAbelianVariety ℂ X] in
instance isFiniteLocallyFreeOfRank_translateTwist (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (translateTwist L N b) 1 := by
  have : Stacks.Ample.IsInvertibleModule X.left N := isInvertible_of_rankOne N
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X b).left).obj N) := isInvertible_pullbackObj _ N
  exact KernelsDet.ofRank_one _

/-- **Translation acts on the theta transform**: for every `ℂ`-point `b`,
`t_b^* Φ^q_N(M) ≅ Φ^q_{N'}(M ⊗ P_b)` naturally in `M`, with `P_b = t_b^* L ⊗ L⁻¹` and
`N' = t_b^* N ⊗ P_b`. -/
theorem nonempty_thetaFunctor_translate_iso (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (q : ℕ) :
    Nonempty (thetaFunctor L N q ⋙ Scheme.Modules.pullback (translate X b).left ≅
      tensorRightInvertible X.left (fibreBundle L b) ⋙
        thetaFunctor L (translateTwist L N b) q) := by
  have : Stacks.Ample.IsInvertibleModule X.left N := isInvertible_of_rankOne N
  obtain ⟨e⟩ := nonempty_translate_kernel_iso L N b
  exact ⟨phiPullbackIso X _ _ (translate_whiskerRight_fst b) (translate_whiskerRight_snd b)
    _ _ N _ _ e q⟩

/-- **The support of the transform of `M ⊗ P_b` is the translate of the support of the transform
of `M`**: `x ∈ Supp Φ^q(M ⊗ P_b)` iff `t_b(x) ∈ Supp Φ^q(M)`, whatever the twists. -/
theorem mem_supp_thetaFunctor_tens_fibreBundle_iff (N N₂ : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N₂ 1] {M : X.left.Modules}
    (hM : M.IsCoherent) (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (q : ℕ) (x : X.left) :
    x ∈ _root_.SheafOfModules.supp
        ((thetaFunctor L N₂ q).obj (tens X.left M (fibreBundle L b))) ↔
      (translate X b).left x ∈ _root_.SheafOfModules.supp ((thetaFunctor L N q).obj M) := by
  obtain ⟨e⟩ := nonempty_thetaFunctor_translate_iso L N b q
  have : ((thetaFunctor L N q).obj M).IsCoherent := isCoherent_Phi _ N hM q
  have : ((thetaFunctor L N q).obj M).IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have h1 : _root_.SheafOfModules.supp ((thetaFunctor L (translateTwist L N b) q).obj
      (tens X.left M (fibreBundle L b))) =
      (translate X b).left ⁻¹' _root_.SheafOfModules.supp ((thetaFunctor L N q).obj M) :=
    (SheafOfModules.supp_eq_of_iso (e.app M)).symm.trans (Stacks.Modules.supp_pullback _ _)
  rw [supp_Phi X _ N₂, ← supp_Phi X _ (translateTwist L N b), h1]
  rfl

/-- **The transform of `P_b` is a translate of the transform of `𝒪`**:
`Φ^q_{N'}(P_b) ≅ t_b^*(R^q pr₁_* Λ ⊗ N)`, `N' = t_b^* N ⊗ P_b`. For `q = 2` the right-hand side
is `t_b^*(KL.R2 X L ⊗ N)`. -/
theorem nonempty_thetaFunctor_fibreBundle_iso (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (q : ℕ) :
    Nonempty ((thetaFunctor L (translateTwist L N b) q).obj (fibreBundle L b) ≅
      (Scheme.Modules.pullback (translate X b).left).obj
        (tens X.left (KL.RPush (fst X X).left q (KL.mumfordBundle X L)) N)) := by
  obtain ⟨e⟩ := nonempty_thetaFunctor_translate_iso L N b q
  exact ⟨(thetaFunctor L (translateTwist L N b) q).mapIso
      (KL.unitTensIso X.left (fibreBundle L b)).symm ≪≫
    (e.app (SheafOfModules.unit X.left.ringCatSheaf)).symm ≪≫
    (Scheme.Modules.pullback (translate X b).left).mapIso
      (phiUnitIso (KL.mumfordBundle X L) N q)⟩

/-- **The transform of an invertible module of class `φ_L(b)`** is `t_b^*(R^q pr₁_* Λ ⊗ N)`,
for the twist `N' = t_b^* N ⊗ P_b`. -/
theorem nonempty_thetaFunctor_iso_of_cls_eq_phi (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] (M : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left M] (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hM : cls M = KL.phi X L b) (q : ℕ) :
    Nonempty ((thetaFunctor L (translateTwist L N b) q).obj M ≅
      (Scheme.Modules.pullback (translate X b).left).obj
        (tens X.left (KL.RPush (fst X X).left q (KL.mumfordBundle X L)) N)) := by
  obtain ⟨i⟩ := KernelsDet.nonempty_iso_of_cls_eq (hM.trans (cls_fibreBundle L b).symm)
  obtain ⟨e⟩ := nonempty_thetaFunctor_fibreBundle_iso L N b q
  exact ⟨(thetaFunctor L (translateTwist L N b) q).mapIso i ≪≫ e⟩

/-- Tensoring with a trivial module is the identity functor, up to isomorphism. -/
noncomputable def tensorRightUnitIso {Z : Scheme.{0}} {P : Z.Modules}
    (e : P ≅ SheafOfModules.unit Z.ringCatSheaf) : tensorRightInvertible Z P ≅ 𝟭 _ :=
  tensorRightCongr e ≪≫ tensorRightIso _ ≪≫ rightUnitorNatIso Z.Modules

/-- Isomorphic twists give isomorphic transforms. -/
noncomputable def phiCongrTwist (K : (X ⊗ X).left.Modules) {N N' : X.left.Modules} (e : N ≅ N')
    (q : ℕ) : Phi X K N q ≅ Phi X K N' q :=
  phiIsoPhi0 X K N q ≪≫
    phi0Congr X (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨(X ⊗ X).left.toRingedSpace.presheaf, (X ⊗ X).left.toRingedSpace.IsSheaf⟩).obj K).mapIso
      ((Scheme.Modules.pullback (fst X X).left).mapIso e)) q ≪≫ (phiIsoPhi0 X K N' q).symm

/-- **`K(L)`-equivariance of the theta transform**: for `b ∈ K(L)` and a twist `N` with
`t_b^* N ≅ N`, `t_b^* Φ^q_N(M) ≅ Φ^q_N(M)` naturally in `M`. -/
theorem nonempty_thetaFunctor_translate_iso_of_mem (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hb : b ∈ KL.kernelSet X L)
    (hN : Nonempty ((Scheme.Modules.pullback (translate X b).left).obj N ≅ N)) (q : ℕ) :
    Nonempty (thetaFunctor L N q ⋙ Scheme.Modules.pullback (translate X b).left ≅
      thetaFunctor L N q) := by
  obtain ⟨e⟩ := nonempty_thetaFunctor_translate_iso L N b q
  obtain ⟨eN⟩ := hN
  have hc : cls (fibreBundle L b) = 0 := by
    rw [cls_fibreBundle]; exact (KL.mem_kernelSet_iff X L b).1 hb
  obtain ⟨eP⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 hc
  have eN' : translateTwist L N b ≅ N :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).obj _).mapIso eP ≪≫
      KL.tensUnitIso X.left _ ≪≫ eN
  exact ⟨e ≪≫ Functor.isoWhiskerRight (tensorRightUnitIso eP) _ ≪≫ Functor.leftUnitor _ ≪≫
    phiCongrTwist _ eN' q⟩

/-- **Classes of `Pic⁰` are invariant under translation.** -/
theorem schemePullbackClass_translate_of_mem_picZero {p : Stacks.Picard.ofScheme X.left}
    (hp : p ∈ Faltings.picZero ℂ X) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    Stacks.Picard.schemePullbackClass (translate X a).left p = p := by
  have h : Stacks.Picard.schemePullbackClass μ[X].left p =
      Stacks.Picard.schemePullbackClass (fst X X).left p +
        Stacks.Picard.schemePullbackClass (snd X X).left p := hp
  have h2 := congrArg (Stacks.Picard.schemePullbackClass (fibreSection X a).left) h
  have h3 : Stacks.Picard.schemePullbackClass ((fibreSection X a).left ≫ (fst X X).left) p = 0 := by
    have h4 := KL.pullbackPicardClass_comp_point_eq_zero X (picardRep p) a (toUnit X)
    have hc : cls (picardRep p) = p := picardClass_picardRep p
    rw [ppc_eq, hc] at h4
    rw [← Over.comp_left, lift_fst]
    exact h4
  have hadd : Stacks.Picard.schemePullbackClass (fibreSection X a).left
      (Stacks.Picard.schemePullbackClass (fst X X).left p +
        Stacks.Picard.schemePullbackClass (snd X X).left p) =
      Stacks.Picard.schemePullbackClass (fibreSection X a).left
          (Stacks.Picard.schemePullbackClass (fst X X).left p) +
        Stacks.Picard.schemePullbackClass (fibreSection X a).left
          (Stacks.Picard.schemePullbackClass (snd X X).left p) :=
    map_add (Stacks.Picard.schemePullbackClassHom (fibreSection X a).left) _ _
  rw [hadd, Stacks.Picard.schemePullbackClass_comp, Stacks.Picard.schemePullbackClass_comp,
    Stacks.Picard.schemePullbackClass_comp, fibreSection_mu X a, fibreSection_snd X a, h3,
    zero_add, Stacks.Picard.schemePullbackClass_id] at h2
  exact h2

/-- For `b ∈ K(L)` and `N` invertible with `[N] ∈ ℤ[L] + Pic⁰`: `t_b^* N ≅ N`. -/
theorem nonempty_pullback_translate_iso_of_mem (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (hb : b ∈ KL.kernelSet X L) (k : ℤ) (hN : cls N - k • cls L ∈ Faltings.picZero ℂ X) :
    Nonempty ((Scheme.Modules.pullback (translate X b).left).obj N ≅ N) := by
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X b).left).obj N) := isInvertible_pullbackObj _ N
  refine KernelsDet.nonempty_iso_of_cls_eq ?_
  have hL : Stacks.Picard.schemePullbackClass (translate X b).left (cls L) = cls L := by
    have h := (KL.mem_kernelSet_iff X L b).1 hb
    rw [phi_eq, sub_eq_zero] at h
    exact h
  have h1 := schemePullbackClass_translate_of_mem_picZero hN b
  rw [show Stacks.Picard.schemePullbackClass (translate X b).left (cls N - k • cls L) =
      Stacks.Picard.schemePullbackClass (translate X b).left (cls N) -
        k • Stacks.Picard.schemePullbackClass (translate X b).left (cls L) from
      (map_sub (Stacks.Picard.schemePullbackClassHom (translate X b).left) _ _).trans
        (congrArg _ (map_zsmul (Stacks.Picard.schemePullbackClassHom (translate X b).left) _ _)),
    hL, sub_left_inj] at h1
  rw [← schemePullbackClass_cls]
  exact h1

/-- **`K(L)`-equivariance on morphisms**: the isomorphisms `ε_M : t_b^* Φ^q_N(M) ≅ Φ^q_N(M)`
commute with `Φ^q_N(w)` for every `w : M ⟶ M'`. -/
theorem exists_translate_equivariance (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1]
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hb : b ∈ KL.kernelSet X L)
    (hN : Nonempty ((Scheme.Modules.pullback (translate X b).left).obj N ≅ N)) (q : ℕ) :
    ∃ ε : ∀ M : X.left.Modules, (Scheme.Modules.pullback (translate X b).left).obj
        ((thetaFunctor L N q).obj M) ≅ (thetaFunctor L N q).obj M,
      ∀ {M M' : X.left.Modules} (w : M ⟶ M'),
        (Scheme.Modules.pullback (translate X b).left).map ((thetaFunctor L N q).map w) ≫
          (ε M').hom = (ε M).hom ≫ (thetaFunctor L N q).map w := by
  obtain ⟨e⟩ := nonempty_thetaFunctor_translate_iso_of_mem L N b hb hN q
  exact ⟨fun M => e.app M, fun w => e.hom.naturality w⟩

/-- **The support of the transform is stable under `K(L)`**: for `b ∈ K(L)`,
`x ∈ Supp Φ^q(M)` iff `t_b(x) ∈ Supp Φ^q(M)`. -/
theorem translate_mem_supp_thetaFunctor_iff (N : X.left.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N 1] {M : X.left.Modules}
    (hM : M.IsCoherent) (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (hb : b ∈ KL.kernelSet X L) (q : ℕ)
    (x : X.left) :
    (translate X b).left x ∈ _root_.SheafOfModules.supp ((thetaFunctor L N q).obj M) ↔
      x ∈ _root_.SheafOfModules.supp ((thetaFunctor L N q).obj M) := by
  have hc : cls (fibreBundle L b) = 0 := by
    rw [cls_fibreBundle]; exact (KL.mem_kernelSet_iff X L b).1 hb
  obtain ⟨eP⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).1 hc
  rw [← mem_supp_thetaFunctor_tens_fibreBundle_iff L N N hM b q x]
  exact (Set.ext_iff.1 (SheafOfModules.supp_eq_of_iso ((thetaFunctor L N q).mapIso
    (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.left.toRingedSpace.presheaf, X.left.toRingedSpace.IsSheaf⟩).obj M).mapIso eP ≪≫
      KL.tensUnitIso X.left M))) x)

end Mumford




end AbelianPetri.Spectral.Theta
