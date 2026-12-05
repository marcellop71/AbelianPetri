/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.FibreMatrixLM
import AbelianPetri.Spectral.FibreLineOn
import StacksFrontier.AlgebraicGeometry.Modules.AffineSections
import StacksFrontier.AlgebraicGeometry.QcohShortExact.QcohExtension
import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.Support
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.PullbackSkyscraper
import StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh


/-!
# The curve through `H¹` on the lines `{x} × ℙ¹` (H4, step 7): the point on the curve

For a `ℂ`-point `x` of `X` and the pencil `φ - l q : E → Q`, `fibreGluing φ q x hx hQ h h'` is
the restriction of the family of kernels to the line `{x} × ℙ¹`, by charts
(`FibreLine.lean`). `FibreLineOn.lean` reduces the criterion `x ∈ C ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0`
to a morphism of chart data onto the kernel of `φ(x) - l q(x)`; this file constructs it.

## Proved

* (c) `exists_opens_isZero_pullback`: Nakayama for a sheaf of finite type: if `x^* Q = 0` for a
  morphism `x : P → Y`, then `Q` vanishes on an open neighbourhood of the image of `x` (the
  complement of the support).
* (a) `kerHom`, `kerF₀₁_surjective`, `exists_kerHom_surjective`: the morphism of chart data
  `fibreGluing → kerGluing (fibreMap x φ) (fibreMap x q)`, onto on the overlap. On each chart a
  section of `F|_{x × 𝔸¹}` goes to its image in `ℂ[l] ⊗ E(x)` (`chartHom`), killed by
  `φ(x) - l q(x)` (`specPencil_app`); the compatibility with the restrictions is
  `eq_tensorRes_zero`, `eq_tensorRes_inf`; surjectivity on the overlap is the right exactness of
  the pull-back of `0 → F → p^*E → p^*Q → 0` to the line (`exact_lineTrivZero`), restricted to
  `{x} × 𝔾_m` (`exact_overlap`), and the exactness of global sections on an affine scheme
  (`exists_app_top_eq_of_exact`).
* (b), surjectivity: `fibreMap_surjective` (an epimorphism `u` gives `u(x)` onto),
  `fibreMap_sub`, `fibreMap_smul`, `fibreMap_sub_smul_surjective` (`φ(x) - l q(x)` onto).
* (d) `not_isZero_pullback_iff_nontrivial_H1`: `x^* Q ≠ 0 ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0`, through
  `FibreLine.nontrivial_H1_iff`, given `dim E(x) = 2` and, when `x^* Q ≠ 0`, `dim Q(x) = 1`.

## Not proved

* (b) `dim Q(x) = 1` at a point with `x^* Q ≠ 0` for `Q = pushedLineBundle L t (K - D)`
  (`x` factors through the curve and the fibre of `i_* 𝒪_C(K - D)` is that of a line bundle):
  it is a hypothesis of `not_isZero_pullback_iff_nontrivial_H1`. (`dim E(x) = 2` is
  `FibreMatrix.finrank_fibreAt_lmE`.)
* Kernel note: an argument `rfl` for an equation between two forms of `comp2 specZero …`
  makes the kernel time out; `comp2_specZero_eq`, `comp2_specInf_eq` are the same equations as
  named lemmas, and the `_aux` statements take them as hypotheses.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AbelianPetri.Spectral.FibreLine

open PencilFamily PencilChart LaurentPolynomial Scheme.Modules Module

attribute [local instance] AlgebraicGeometry.modulesLinear

section Support

/-- **(c) Nakayama**: a sheaf of finite type whose pull-back along `x` is zero vanishes on an
open neighbourhood of the image of `x`. -/
theorem exists_opens_isZero_pullback {Y P : Scheme.{0}} (Q : Y.Modules) (hQ : Q.IsFiniteType)
    (x : P ⟶ Y) (hz : IsZero ((Scheme.Modules.pullback x).obj Q)) :
    ∃ U : Y.Opens, Set.range x.base ⊆ U ∧ IsZero ((Scheme.Modules.pullback U.ι).obj Q) := by
  have := hQ
  have hcl : IsClosed (SheafOfModules.supp Q) :=
    Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp Y.sheaf Q
  refine ⟨⟨(SheafOfModules.supp Q)ᶜ, hcl.isOpen_compl⟩, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.notMem_supp_of_isZero_pullback Q hQ x p hz
  · apply Stacks.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty
    rw [Stacks.Modules.supp_pullback]
    ext y
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    exact y.2

end Support

section Exact

variable {R : Type} [CommRing R]

/-- Global sections on an affine scheme are exact on quasi-coherent sheaves. -/
theorem exists_app_top_eq_of_exact (S : ShortComplex (Spec (.of R)).Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] (hS : S.Exact)
    (s : Γ(S.X₂, ⊤)) (hs : S.g.app ⊤ s = 0) : ∃ t : Γ(S.X₁, ⊤), S.f.app ⊤ t = s := by
  have hepi : Epi (kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  have h1 := epi_moduleSpecΓFunctor_map (kernel.lift S.g S.f S.zero)
  have hsurj : Function.Surjective (moduleSpecΓFunctor.map (kernel.lift S.g S.f S.zero)).hom :=
    LinearMap.range_eq_top.1 (ModuleCat.range_eq_top_of_epi _)
  have hK : (ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition _)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  have hadj : (moduleSpecΓFunctor (R := .of R)).IsRightAdjoint :=
    Stacks.AlgebraicGeometry.QcohExtension.isRightAdjoint_moduleSpecΓFunctor
  have hadd : (moduleSpecΓFunctor (R := .of R)).Additive :=
    Stacks.AlgebraicGeometry.QcohExtension.additive_moduleSpecΓFunctor
  have hK' := hK.map_of_mono_of_preservesKernel (moduleSpecΓFunctor (R := .of R))
    (inferInstanceAs (Mono (kernel.ι S.g))) inferInstance
  obtain ⟨k, hk⟩ := (ShortComplex.moduleCat_exact_iff _).1 hK' s hs
  obtain ⟨t, ht⟩ := hsurj k
  refine ⟨t, ?_⟩
  have e := ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤)
    (kernel.lift_ι S.g S.f S.zero)) t
  refine e.symm.trans ?_
  exact (congrArg ((kernel.ι S.g).app ⊤) ht).trans hk

/-- An epimorphism of quasi-coherent sheaves on an affine scheme is onto on global sections. -/
theorem surjective_app_top_of_epi {M N : (Spec (.of R)).Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (u : M ⟶ N) [Epi u] : Function.Surjective (u.app ⊤) := by
  have h1 := epi_moduleSpecΓFunctor_map u
  have h2 : Function.Surjective (moduleSpecΓFunctor.map u).hom :=
    LinearMap.range_eq_top.1 (ModuleCat.range_eq_top_of_epi (moduleSpecΓFunctor.map u))
  exact h2

end Exact

section FibreMap

variable {X : Over (Spec (.of ℂ))} {E Q : X.left.Modules} (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _)

theorem fibreMap_surjective [E.IsQuasicoherent] [Q.IsQuasicoherent] (u : E ⟶ Q) [Epi u] :
    Function.Surjective (fibreMap x u) :=
  surjective_app_top_of_epi ((Scheme.Modules.pullback x).map u)

theorem fibreMap_sub (u v : E ⟶ Q) : fibreMap x (u - v) = fibreMap x u - fibreMap x v := by
  ext s
  exact congrArg (fun k => Scheme.Modules.Hom.app k ⊤ s)
    ((Scheme.Modules.pullback x).map_sub (f := u) (g := v))

include hx in
theorem fibreMap_smul (l : ℂ) (u : E ⟶ Q) : fibreMap x (l • u) = l • fibreMap x u := by
  ext s
  have w : x ≫ X.hom = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
    rw [hx, Category.id_comp]; exact (Spec.map_id _).symm
  have e : (Scheme.Modules.pullback x).map (l • u) =
      (Stacks.RegularSequence.globalSmulCenter (Spec (.of ℂ))
        ((Scheme.ΓSpecIso (.of ℂ)).inv.hom l)).app _ ≫ (Scheme.Modules.pullback x).map u := by
    rw [smul_eq_center, Functor.map_comp, Stacks.RegularSequence.pullback_map_globalSmulCenter]
    congr 3
    exact (PencilEndFibre.appTop_baseScalars X.hom (𝟙 _) x (RingHom.id ℂ) w l).trans (by simp)
  refine (congrArg (fun k => Scheme.Modules.Hom.app k ⊤ s) e).trans ?_
  refine (congrArg (((Scheme.Modules.pullback x).map u).app ⊤)
    (Stacks.RegularSequence.globalSmulCenter_app_app_Spec _ l ⊤ s)).trans ?_
  exact (fibreMap x u).map_smul l s

end FibreMap


section PencilAt

open Stacks.RegularSequence

variable {W W' Y P : Scheme.{0}} {M N : Y.Modules}

/-- The pencil `g^*α - u·g^*β`, for `g : W → Y`, a function `u` on `W` and `α, β : M → N`. -/
noncomputable def pencilAt (g : W ⟶ Y) (u : Γ(W, ⊤)) (α β : M ⟶ N) :
    (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N :=
  (Scheme.Modules.pullback g).map α -
    (globalSmulCenter W u).app _ ≫ (Scheme.Modules.pullback g).map β

theorem pullback_pencilAt (s : W' ⟶ W) (g : W ⟶ Y) {g' : W' ⟶ Y} (e : s ≫ g = g')
    (u : Γ(W, ⊤)) (α β : M ⟶ N) :
    (Scheme.Modules.pullback s).map (pencilAt g u α β) ≫ (comp2 s g e N).hom =
      (comp2 s g e M).hom ≫ pencilAt g' (s.appTop.hom u) α β := by
  subst e
  rw [comp2_rfl, comp2_rfl]
  have nα := (Scheme.Modules.pullbackComp s g).hom.naturality α
  have nβ := (Scheme.Modules.pullbackComp s g).hom.naturality β
  simp only [Functor.comp_map] at nα nβ
  simp only [Iso.app_hom]
  rw [pencilAt, pencilAt, Functor.map_sub, Functor.map_comp, pullback_map_globalSmulCenter,
    Preadditive.sub_comp, Preadditive.comp_sub, nα, Category.assoc, nβ]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact ((globalSmulCenter W' _).naturality _).symm

theorem pencilAt_comp (a : W ⟶ P) (x : P ⟶ Y) (u : Γ(W, ⊤)) (α β : M ⟶ N) :
    pencilAt a u ((Scheme.Modules.pullback x).map α) ((Scheme.Modules.pullback x).map β) ≫
        (comp2 a x rfl N).hom =
      (comp2 a x rfl M).hom ≫ pencilAt (a ≫ x) u α β := by
  rw [comp2_rfl, comp2_rfl]
  have nα := (Scheme.Modules.pullbackComp a x).hom.naturality α
  have nβ := (Scheme.Modules.pullbackComp a x).hom.naturality β
  simp only [Functor.comp_map] at nα nβ
  simp only [Iso.app_hom]
  rw [pencilAt, pencilAt, Preadditive.sub_comp, Preadditive.comp_sub, nα, Category.assoc, nβ]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact ((globalSmulCenter W _).naturality _).symm

end PencilAt

section Chart

open Stacks.RegularSequence

variable {A B : Type} [CommRing A] [iA : Algebra ℂ A] [CommRing B] [iB : Algebra ℂ B]
  {N N' : (Spec (.of ℂ)).Modules}

/-- The structure map of `Spec A`. -/
local notation "str(" A ")" => Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

/-- A morphism of sheaves on the point, on fibres. -/
noncomputable def fibreLin (α : N ⟶ N') : fibreModule N →ₗ[ℂ] fibreModule N' :=
  gammaMap α

/-- The pencil `α - u β` on `Spec A`, for `α, β` on the point and `u ∈ A`. -/
noncomputable def specPencil (u : A) (α β : N ⟶ N') :
    (Scheme.Modules.pullback str(A)).obj N ⟶ (Scheme.Modules.pullback str(A)).obj N' :=
  pencilAt str(A) ((Scheme.ΓSpecIso (.of A)).inv.hom u) α β

variable [N.IsQuasicoherent] [N'.IsQuasicoherent]

theorem specPencil_app_one_tmul (u : A) (α β : N ⟶ N') (v : fibreModule N) :
    (specPencil u α β).app ⊤ (fibreTensorEquiv N A (1 ⊗ₜ[ℂ] v)) =
      fibreTensorEquiv N' A (LineGluing.pencilMap A u (fibreLin α) (fibreLin β) (1 ⊗ₜ[ℂ] v)) := by
  let := specModule A ((Scheme.Modules.pullback str(A)).obj N') ⊤
  let := specModule A ((Scheme.Modules.pullback str(A)).obj N) ⊤
  rw [LineGluing.pencilMap_tmul, map_sub, mul_one, fibreTensorEquiv_one_tmul,
    fibreTensorEquiv_one_tmul]
  have hu : u ⊗ₜ[ℂ] (fibreLin β v) = u • ((1 : A) ⊗ₜ[ℂ] (fibreLin β v)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hu, LinearEquiv.map_smul, fibreTensorEquiv_one_tmul]
  have h1 : ((Scheme.Modules.pullback str(A)).map α).app ⊤ (unitTop str(A) N v) =
      unitTop str(A) N' (fibreLin α v) := (unitTop_naturality _ α v).symm
  have h2 : ((Scheme.Modules.pullback str(A)).map β).app ⊤ (unitTop str(A) N v) =
      unitTop str(A) N' (fibreLin β v) := (unitTop_naturality _ β v).symm
  rw [← h1, ← h2]
  refine congrArg (fun w => ((Scheme.Modules.pullback str(A)).map α).app ⊤
    (unitTop str(A) N v) - w) ?_
  refine (congrArg (((Scheme.Modules.pullback str(A)).map β).app ⊤)
    (globalSmulCenter_app_app_Spec _ u ⊤ (unitTop str(A) N v))).trans ?_
  exact (gammaMap ((Scheme.Modules.pullback str(A)).map β)).map_smul u _


/-- **The pencil on `Spec A`, on global sections**: it is `a - u b : A ⊗ N(pt) → A ⊗ N'(pt)`. -/
theorem specPencil_app (u : A) (α β : N ⟶ N') (z : A ⊗[ℂ] fibreModule N) :
    (specPencil u α β).app ⊤ (fibreTensorEquiv N A z) =
      fibreTensorEquiv N' A (LineGluing.pencilMap A u (fibreLin α) (fibreLin β) z) := by
  let := specModule A ((Scheme.Modules.pullback str(A)).obj N') ⊤
  let := specModule A ((Scheme.Modules.pullback str(A)).obj N) ⊤
  induction z with
  | tmul p v =>
    have hp : p ⊗ₜ[ℂ] v = p • ((1 : A) ⊗ₜ[ℂ] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hp, LinearEquiv.map_smul, LinearMap.map_smul, LinearEquiv.map_smul,
      ← specPencil_app_one_tmul]
    exact (gammaMap (specPencil u α β)).map_smul p _
  | add z z' hz hz' => rw [map_add, map_add, map_add, map_add, hz, hz']

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem comp2_app_unitTop_unitTop {Sb Sa P : Scheme.{0}} (s : Sb ⟶ Sa) (strA : Sa ⟶ P)
    {strB : Sb ⟶ P} (e : s ≫ strA = strB) (N : P.Modules) (n : Γ(N, ⊤)) :
    (comp2 s strA e N).hom.app ⊤ (unitTop s _ (unitTop strA N n)) = unitTop strB N n := by
  rw [← unitTop_comp2 s strA e N n]
  exact ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤)
    (comp2 s strA e N).inv_hom_id) _

theorem comp2_app_unitTop_one_tmul (σ : A →+* B)
    (e : Spec.map (CommRingCat.ofHom σ) ≫ str(A) = str(B)) (v : fibreModule N) :
    (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N).hom.app ⊤
        (unitTop (Spec.map (CommRingCat.ofHom σ)) _ (fibreTensorEquiv N A (1 ⊗ₜ[ℂ] v))) =
      fibreTensorEquiv N B (1 ⊗ₜ[ℂ] v) := by
  rw [fibreTensorEquiv_one_tmul, fibreTensorEquiv_one_tmul]
  exact comp2_app_unitTop_unitTop _ _ e N v

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
/-- Restriction along `Spec B → Spec A` of sections of the pull-back of a sheaf on the point,
as a semilinear map. -/
noncomputable def resLin (σ : A →+* B) (e : Spec.map (CommRingCat.ofHom σ) ≫ str(A) = str(B))
    (N : (Spec (.of ℂ)).Modules) :
    letI := specModule A ((Scheme.Modules.pullback str(A)).obj N) ⊤
    letI := specModule B ((Scheme.Modules.pullback str(B)).obj N) ⊤
    Γ((Scheme.Modules.pullback str(A)).obj N, ⊤) →ₛₗ[σ]
      Γ((Scheme.Modules.pullback str(B)).obj N, ⊤) :=
  letI := specModule A ((Scheme.Modules.pullback str(A)).obj N) ⊤
  letI := specModule B ((Scheme.Modules.pullback str(B)).obj N) ⊤
  letI := specModule B ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).obj
    ((Scheme.Modules.pullback str(A)).obj N)) ⊤
  (gammaMap (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N).hom).comp
    (gammaPullback σ ((Scheme.Modules.pullback str(A)).obj N))

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem gammaMap_apply {S : Type} [CommRing S] {P P' : (Spec (.of S)).Modules} (f : P ⟶ P')
    (y : Γ(P, ⊤)) : gammaMap f y = f.app ⊤ y := rfl

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem gammaPullback_apply {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    (P : (Spec (.of R)).Modules) (y : Γ(P, ⊤)) :
    gammaPullback σ P y = unitTop (Spec.map (CommRingCat.ofHom σ)) P y := rfl

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem resLin_apply (σ : A →+* B) (e : Spec.map (CommRingCat.ofHom σ) ≫ str(A) = str(B))
    (y : Γ((Scheme.Modules.pullback str(A)).obj N, ⊤)) :
    resLin σ e N y = (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N).hom.app ⊤
      (unitTop (Spec.map (CommRingCat.ofHom σ)) _ y) := by
  rw [resLin, LinearMap.comp_apply]
  exact (gammaMap_apply _ _).trans (congrArg _ (gammaPullback_apply σ _ y))

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem comm_of_one_tmul_equiv {V M M' : Type} [AddCommGroup V] [Module ℂ V] [AddCommMonoid M]
    [Module A M] [AddCommMonoid M'] [Module B M'] {σ : A →+* B}
    (r : A ⊗[ℂ] V →ₛₗ[σ] B ⊗[ℂ] V) (e : A ⊗[ℂ] V ≃ₗ[A] M) (r' : M →ₛₗ[σ] M')
    (e' : B ⊗[ℂ] V ≃ₗ[B] M') (h : ∀ v : V, e' (r (1 ⊗ₜ[ℂ] v)) = r' (e (1 ⊗ₜ[ℂ] v)))
    (m : A ⊗[ℂ] V) : e' (r m) = r' (e m) :=
  comm_of_one_tmul r e.toLinearMap r' e'.toLinearMap h m

/-- On `A ⊗ N(pt)` the restriction is `A ⊗ N(pt) → B ⊗ N(pt)`. -/
theorem resLin_fibreTensorEquiv (σ : A →+* B)
    (hσ : ∀ c : ℂ, σ (algebraMap ℂ A c) = algebraMap ℂ B c)
    (e : Spec.map (CommRingCat.ofHom σ) ≫ str(A) = str(B)) (z : A ⊗[ℂ] fibreModule N) :
    resLin σ e N (fibreTensorEquiv N A z) =
      fibreTensorEquiv N B (LineGluing.tensorRes (fibreModule N) σ hσ z) := by
  let := specModule A ((Scheme.Modules.pullback str(A)).obj N) ⊤
  let := specModule B ((Scheme.Modules.pullback str(B)).obj N) ⊤
  refine (comm_of_one_tmul_equiv (LineGluing.tensorRes (fibreModule N) σ hσ)
    (fibreTensorEquiv N A) (resLin σ e N) (fibreTensorEquiv N B) (fun v => ?_) z).symm
  refine Eq.trans ?_ ((comp2_app_unitTop_one_tmul σ e v).symm.trans (resLin_apply σ e _).symm)
  exact congrArg (fibreTensorEquiv N B) (by rw [LineGluing.tensorRes_tmul, map_one])

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem specPencil_map (σ : A →+* B)
    (e : Spec.map (CommRingCat.ofHom σ) ≫ str(A) = str(B)) (u : A) (α β : N ⟶ N') :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).map (specPencil u α β) ≫
        (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N').hom =
      (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N).hom ≫ specPencil (σ u) α β := by
  rw [specPencil, specPencil, pullback_pencilAt]
  congr 2
  have h1 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ)
  have h2 := congrArg (fun k => k.hom u) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h2
  exact h2.symm

/-- The map from the sections of a sheaf `K` on `Spec A` with `τ : K → str^* N` killed by the
pencil, to the kernel of `a - u b`. -/
noncomputable def chartHom {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) (α β : N ⟶ N')
    (hτ : τ ≫ specPencil u α β = 0) :
    letI := specModule A K ⊤
    Γ(K, ⊤) →ₗ[A] LinearMap.ker (LineGluing.pencilMap A u (fibreLin α) (fibreLin β)) :=
  letI := specModule A K ⊤
  letI := specModule A ((Scheme.Modules.pullback str(A)).obj N) ⊤
  LinearMap.codRestrict _ ((fibreTensorEquiv N A).symm.toLinearMap ∘ₗ gammaMap τ) (fun y => by
    rw [LinearMap.mem_ker]
    apply (fibreTensorEquiv N' A).injective
    rw [← specPencil_app, map_zero]
    refine (congrArg ((specPencil u α β).app ⊤)
      ((fibreTensorEquiv N A).apply_symm_apply (τ.app ⊤ y))).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) hτ) y)

theorem chartHom_coe {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) (α β : N ⟶ N')
    (hτ : τ ≫ specPencil u α β = 0) (y : Γ(K, ⊤)) :
    fibreTensorEquiv N A (chartHom τ u α β hτ y).1 = τ.app ⊤ y :=
  (fibreTensorEquiv N A).apply_symm_apply (τ.app ⊤ y)

theorem chartHom_surjective {K : (Spec (.of A)).Modules} [K.IsQuasicoherent]
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) (α β : N ⟶ N')
    (hτ : τ ≫ specPencil u α β = 0) (hex : (ShortComplex.mk τ (specPencil u α β) hτ).Exact) :
    Function.Surjective (chartHom τ u α β hτ) := by
  have : ((Scheme.Modules.pullback str(A)).obj N).IsQuasicoherent :=
    Stacks.Modules.isQuasicoherent_pullback _ _ inferInstance
  have : ((Scheme.Modules.pullback str(A)).obj N').IsQuasicoherent :=
    Stacks.Modules.isQuasicoherent_pullback _ _ inferInstance
  rintro ⟨z, hz⟩
  obtain ⟨y, hy⟩ := exists_app_top_eq_of_exact (ShortComplex.mk τ (specPencil u α β) hτ) hex
    (fibreTensorEquiv N A z) (by
      refine (specPencil_app u α β z).trans ?_
      rw [LinearMap.mem_ker.1 hz, map_zero])
  refine ⟨y, Subtype.ext ?_⟩
  apply (fibreTensorEquiv N A).injective
  exact (chartHom_coe τ u α β hτ y).trans hy


omit [N'.IsQuasicoherent] in
/-- The chart map after restriction to `Spec B`, through `A ⊗ N(pt) → B ⊗ N(pt)`. -/
theorem app_unitTop_eq (σ : A →+* B) (hσ : ∀ c : ℂ, σ (algebraMap ℂ A c) = algebraMap ℂ B c)
    (e : Spec.map (CommRingCat.ofHom σ) ≫ str(A) = str(B)) {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (z : A ⊗[ℂ] fibreModule N) (y : Γ(K, ⊤))
    (hy : fibreTensorEquiv N A z = τ.app ⊤ y) :
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).map τ ≫
        (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N).hom).app ⊤
        (unitTop (Spec.map (CommRingCat.ofHom σ)) K y) =
      fibreTensorEquiv N B (LineGluing.tensorRes (fibreModule N) σ hσ z) := by
  rw [← resLin_fibreTensorEquiv σ hσ e, hy, resLin_apply]
  exact (comp_app_apply _ _ _).trans
    (congrArg ((comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N).hom.app ⊤)
      (unitTop_naturality (Spec.map (CommRingCat.ofHom σ)) τ y).symm)

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem overlap_comp_specPencil (σ : A →+* B)
    (e : Spec.map (CommRingCat.ofHom σ) ≫ str(A) = str(B)) {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) {u' : B} (hu : σ u = u')
    (α β : N ⟶ N') (hτ : τ ≫ specPencil u α β = 0) :
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).map τ ≫
        (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N).hom) ≫ specPencil u' α β = 0 := by
  subst hu
  rw [Category.assoc, ← specPencil_map, ← Category.assoc, ← Functor.map_comp, hτ,
    Functor.map_zero, zero_comp]

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
/-- Right exactness of the restriction to `Spec B`. -/
theorem exact_overlap (σ : A →+* B)
    (e : Spec.map (CommRingCat.ofHom σ) ≫ str(A) = str(B)) {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) {u' : B} (hu : σ u = u')
    (α β : N ⟶ N') (hτ : τ ≫ specPencil u α β = 0)
    (hex : (ShortComplex.mk τ (specPencil u α β) hτ).Exact) (hepi : Epi (specPencil u α β)) :
    (ShortComplex.mk _ (specPencil u' α β)
      (overlap_comp_specPencil σ e τ u hu α β hτ)).Exact := by
  subst hu
  have h1 := hex.map_of_epi_of_preservesCokernel
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))) hepi inferInstance
  have i : (ShortComplex.mk τ (specPencil u α β) hτ).map
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))) ≅
      ShortComplex.mk _ (specPencil (σ u) α β)
        (overlap_comp_specPencil σ e τ u rfl α β hτ) :=
    ShortComplex.isoMk (Iso.refl _)
      (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N)
      (comp2 (Spec.map (CommRingCat.ofHom σ)) str(A) e N') (by simp)
      (specPencil_map σ e u α β).symm
  exact ShortComplex.exact_of_iso i h1

/-! The same statements with the map `Spec B → Spec A` and the comparison isomorphisms as
parameters, equal to the standard ones: so that an instance is, literally, a statement about
the given morphisms. -/

omit [N'.IsQuasicoherent] in
theorem app_unitTop_eq' (σ : A →+* B) (hσ : ∀ c : ℂ, σ (algebraMap ℂ A c) = algebraMap ℂ B c)
    (s : Spec (.of B) ⟶ Spec (.of A)) (hs : s = Spec.map (CommRingCat.ofHom σ))
    (e : s ≫ str(A) = str(B))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) (hc : c = comp2 s str(A) e N)
    {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (z : A ⊗[ℂ] fibreModule N) (y : Γ(K, ⊤))
    (hy : fibreTensorEquiv N A z = τ.app ⊤ y) :
    ((Scheme.Modules.pullback s).map τ ≫ c.hom).app ⊤ (unitTop s K y) =
      fibreTensorEquiv N B (LineGluing.tensorRes (fibreModule N) σ hσ z) := by
  subst hs hc
  exact app_unitTop_eq σ hσ e τ z y hy

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem overlap_comp_specPencil' (σ : A →+* B) (s : Spec (.of B) ⟶ Spec (.of A))
    (hs : s = Spec.map (CommRingCat.ofHom σ)) (e : s ≫ str(A) = str(B))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) (hc : c = comp2 s str(A) e N)
    {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) {u' : B} (hu : σ u = u')
    (α β : N ⟶ N') (hτ : τ ≫ specPencil u α β = 0) :
    ((Scheme.Modules.pullback s).map τ ≫ c.hom) ≫ specPencil u' α β = 0 := by
  subst hs hc
  exact overlap_comp_specPencil σ e τ u hu α β hτ

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem exact_overlap' (σ : A →+* B) (s : Spec (.of B) ⟶ Spec (.of A))
    (hs : s = Spec.map (CommRingCat.ofHom σ)) (e : s ≫ str(A) = str(B))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) (hc : c = comp2 s str(A) e N)
    {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) {u' : B} (hu : σ u = u')
    (α β : N ⟶ N') (hτ : τ ≫ specPencil u α β = 0)
    (hex : (ShortComplex.mk τ (specPencil u α β) hτ).Exact) (hepi : Epi (specPencil u α β)) :
    (ShortComplex.mk _ (specPencil u' α β)
      (overlap_comp_specPencil' σ s hs e c hc τ u hu α β hτ)).Exact := by
  subst hs hc
  exact exact_overlap σ e τ u hu α β hτ hex hepi

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
/-- The restriction to `Spec B` of a morphism `τ : K → str^* N` on `Spec A`. -/
noncomputable def overlapMap (s : Spec (.of B) ⟶ Spec (.of A))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) :
    (Scheme.Modules.pullback s).obj K ⟶ (Scheme.Modules.pullback str(B)).obj N :=
  (Scheme.Modules.pullback s).map τ ≫ c.hom

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem overlapMap_comp_specPencil (σ : A →+* B) (s : Spec (.of B) ⟶ Spec (.of A))
    (hs : s = Spec.map (CommRingCat.ofHom σ)) (e : s ≫ str(A) = str(B))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) (hc : c = comp2 s str(A) e N)
    {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) {u' : B} (hu : σ u = u')
    (α β : N ⟶ N') (hτ : τ ≫ specPencil u α β = 0) :
    overlapMap s c τ ≫ specPencil u' α β = 0 := by
  rw [overlapMap]
  exact overlap_comp_specPencil' σ s hs e c hc τ u hu α β hτ

omit [N.IsQuasicoherent] [N'.IsQuasicoherent] in
theorem exact_overlapMap (σ : A →+* B) (s : Spec (.of B) ⟶ Spec (.of A))
    (hs : s = Spec.map (CommRingCat.ofHom σ)) (e : s ≫ str(A) = str(B))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) (hc : c = comp2 s str(A) e N)
    {K : (Spec (.of A)).Modules}
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) {u' : B} (hu : σ u = u')
    (α β : N ⟶ N') (hτ : τ ≫ specPencil u α β = 0)
    (hex : (ShortComplex.mk τ (specPencil u α β) hτ).Exact) (hepi : Epi (specPencil u α β)) :
    (ShortComplex.mk (overlapMap s c τ) (specPencil u' α β)
      (overlapMap_comp_specPencil σ s hs e c hc τ u hu α β hτ)).Exact :=
  exact_overlap' σ s hs e c hc τ u hu α β hτ hex hepi

/-- The chart map on `Spec B` is onto the kernel, if the chart map on `Spec A` comes from an
exact sequence with the pencil onto. -/
theorem chartHom_overlapMap_surjective (σ : A →+* B) (s : Spec (.of B) ⟶ Spec (.of A))
    (hs : s = Spec.map (CommRingCat.ofHom σ)) (e : s ≫ str(A) = str(B))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) (hc : c = comp2 s str(A) e N)
    {K : (Spec (.of A)).Modules} [K.IsQuasicoherent]
    (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N) (u : A) {u' : B} (hu : σ u = u')
    (α β : N ⟶ N') (hτ : τ ≫ specPencil u α β = 0)
    (hex : (ShortComplex.mk τ (specPencil u α β) hτ).Exact) (hepi : Epi (specPencil u α β)) :
    Function.Surjective (chartHom (overlapMap s c τ) u' α β
      (overlapMap_comp_specPencil σ s hs e c hc τ u hu α β hτ)) := by
  have : ((Scheme.Modules.pullback s).obj K).IsQuasicoherent :=
    Stacks.Modules.isQuasicoherent_pullback _ _ inferInstance
  exact chartHom_surjective _ _ _ _ _ (exact_overlapMap σ s hs e c hc τ u hu α β hτ hex hepi)

omit [N'.IsQuasicoherent] in
/-- **Compatibility with the restriction to the overlap**, on elements: if `z'` and `z` are the
coordinates of a section on `Spec B` and of the one on `Spec A` it restricts, then `z'` is the
image of `z` under `A ⊗ N(pt) → B ⊗ N(pt)`. -/
theorem eq_tensorRes_of_unitTop (σ : A →+* B)
    (hσ : ∀ c : ℂ, σ (algebraMap ℂ A c) = algebraMap ℂ B c)
    (s : Spec (.of B) ⟶ Spec (.of A)) (hs : s = Spec.map (CommRingCat.ofHom σ))
    (e : s ≫ str(A) = str(B))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) (hc : c = comp2 s str(A) e N)
    {K : (Spec (.of A)).Modules} (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N)
    (ρ : A ⊗[ℂ] fibreModule N →ₛₗ[σ] B ⊗[ℂ] fibreModule N)
    (hρ : ρ = LineGluing.tensorRes (fibreModule N) σ hσ) (a : Γ(K, ⊤))
    (z' : B ⊗[ℂ] fibreModule N) (z : A ⊗[ℂ] fibreModule N)
    (hz' : fibreTensorEquiv N B z' = (overlapMap s c τ).app ⊤ (unitTop s K a))
    (hz : fibreTensorEquiv N A z = τ.app ⊤ a) : z' = ρ z := by
  subst hρ
  apply (fibreTensorEquiv N B).injective
  rw [hz', overlapMap]
  exact app_unitTop_eq' σ hσ s hs e c hc τ z a hz

omit [N'.IsQuasicoherent] in
/-- **Compatibility with a gluing on the overlap**, on elements: `γ` identifies the restriction
of a second chart `τ₁` with that of `τ`. -/
theorem eq_tensorRes_of_glue (σ₁ : A →+* B)
    (hσ₁ : ∀ c : ℂ, σ₁ (algebraMap ℂ A c) = algebraMap ℂ B c)
    (s₁ : Spec (.of B) ⟶ Spec (.of A)) (hs₁ : s₁ = Spec.map (CommRingCat.ofHom σ₁))
    (e₁ : s₁ ≫ str(A) = str(B))
    (c₁ : (Scheme.Modules.pullback s₁).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N) (hc₁ : c₁ = comp2 s₁ str(A) e₁ N)
    {K₁ : (Spec (.of A)).Modules} (τ₁ : K₁ ⟶ (Scheme.Modules.pullback str(A)).obj N)
    (s : Spec (.of B) ⟶ Spec (.of A))
    (c : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback str(A)).obj N) ≅
      (Scheme.Modules.pullback str(B)).obj N)
    {K : (Spec (.of A)).Modules} (τ : K ⟶ (Scheme.Modules.pullback str(A)).obj N)
    (γ : (Scheme.Modules.pullback s₁).obj K₁ ⟶ (Scheme.Modules.pullback s).obj K)
    (hγ : γ ≫ overlapMap s c τ = overlapMap s₁ c₁ τ₁)
    (ρ : A ⊗[ℂ] fibreModule N →ₛₗ[σ₁] B ⊗[ℂ] fibreModule N)
    (hρ : ρ = LineGluing.tensorRes (fibreModule N) σ₁ hσ₁) (b : Γ(K₁, ⊤))
    (z' : B ⊗[ℂ] fibreModule N) (z : A ⊗[ℂ] fibreModule N)
    (hz' : fibreTensorEquiv N B z' = (overlapMap s c τ).app ⊤ (γ.app ⊤ (unitTop s₁ K₁ b)))
    (hz : fibreTensorEquiv N A z = τ₁.app ⊤ b) : z' = ρ z := by
  subst hρ
  apply (fibreTensorEquiv N B).injective
  rw [hz', ← comp_app_apply γ, hγ, overlapMap]
  exact app_unitTop_eq' σ₁ hσ₁ s₁ hs₁ e₁ c₁ hc₁ τ₁ z b hz

end Chart

section Line

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

omit [LocallyOfFiniteType X.hom] in
theorem lineAt_appTop_coordT : (lineAt x hx).appTop.hom (coordT X) =
    (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom Polynomial.X := by
  have h3 : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)),
      (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := by
    intro A B C f g x
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [coordT, ← h3, lineAt_famA]
  simp

omit [LocallyOfFiniteType X.hom] in
/-- The restriction of the pencil to the line `{x} × 𝔸¹` is `x^*φ - l·x^*q`. -/
theorem pullback_lineAt_pencilFamily :
    (Scheme.Modules.pullback (lineAt x hx)).map (pencilFamily φ q) ≫
        (linePullbackIso x hx Q).hom =
      (linePullbackIso x hx E).hom ≫ specPencil (A := Polynomial ℂ) Polynomial.X
        ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q) := by
  have hA := pullback_pencilAt (lineAt x hx) (famX X) (lineAt_famX x hx) (coordT X) φ q
  have hB := pencilAt_comp aff1Str x ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom Polynomial.X)
    φ q
  rw [lineAt_appTop_coordT] at hA
  rw [FibreMatrix.linePullbackIso_hom, FibreMatrix.linePullbackIso_hom, ← Category.assoc,
    show pencilFamily φ q = pencilAt (famX X) (coordT X) φ q from rfl, hA, Category.assoc,
    Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc]
  erw [hB]
  rw [Iso.inv_hom_id_assoc]

omit [LocallyOfFiniteType X.hom] in
theorem lineTrivZero_comp_specPencil :
    lineTrivZero φ q x hx ≫ specPencil (A := Polynomial ℂ) Polynomial.X
      ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q) = 0 := by
  rw [lineTrivZero, Category.assoc, ← pullback_lineAt_pencilFamily, ← Category.assoc,
    ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]

/-- **Right exactness along the line**: `F|_{x × 𝔸¹} → ℂ[l] ⊗ E(x) → ℂ[l] ⊗ Q(x) → 0`. -/
theorem exact_lineTrivZero (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q)) :
    (ShortComplex.mk _ _ (lineTrivZero_comp_specPencil φ q x hx)).Exact ∧
      Epi (specPencil (A := Polynomial ℂ) Polynomial.X
        ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q)) := by
  have hS := shortExact_pencilFamily hQ φ q h
  have hepi := hS.epi_g
  have hex := hS.exact.map_of_epi_of_preservesCokernel
    (Scheme.Modules.pullback (lineAt x hx)) hS.epi_g inferInstance
  have hepi' : Epi ((Scheme.Modules.pullback (lineAt x hx)).map (pencilFamily φ q)) :=
    inferInstanceAs (Epi ((Scheme.Modules.pullback (lineAt x hx)).map
      (ShortComplex.mk _ (pencilFamily φ q) (kernel.condition _)).g))
  constructor
  · have i : (ShortComplex.mk (kernel.ι (pencilFamily φ q)) (pencilFamily φ q)
        (kernel.condition _)).map (Scheme.Modules.pullback (lineAt x hx)) ≅
        ShortComplex.mk _ _ (lineTrivZero_comp_specPencil φ q x hx) :=
      ShortComplex.isoMk (Iso.refl _) (linePullbackIso x hx E) (linePullbackIso x hx Q)
        (by simp [lineTrivZero]) (pullback_lineAt_pencilFamily φ q x hx).symm
    exact ShortComplex.exact_of_iso i hex
  · have e : specPencil (A := Polynomial ℂ) Polynomial.X
        ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q) =
        (linePullbackIso x hx E).inv ≫
          (Scheme.Modules.pullback (lineAt x hx)).map (pencilFamily φ q) ≫
            (linePullbackIso x hx Q).hom := by
      rw [pullback_lineAt_pencilFamily, Iso.inv_hom_id_assoc]
    rw [e]
    infer_instance

end Line



section Hom

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _)

/-- The `ℂ`-algebra structure of `ℂ[T, T⁻¹]`, fixed once (two forms of it are found by instance
search and by unification with `gmStr`). -/
local notation "algL" => (AddMonoidAlgebra.algebra : Algebra ℂ (LaurentPolynomial ℂ))

/-- `overlapTrivZero`, in the form `overlapMap`. -/
local notation "ovZero(" f "," g "," y "," hy ")" =>
  overlapMap (A := Polynomial ℂ) (B := LaurentPolynomial ℂ) (iB := algL) specZero
    (comp2 specZero aff1Str chartZero_aff1Str _) (lineTrivZero f g y hy)

/-- `overlapTrivInf`, in the form `overlapMap`. -/
local notation "ovInf(" f "," g "," y "," hy ")" =>
  overlapMap (A := Polynomial ℂ) (B := LaurentPolynomial ℂ) (iB := algL) specInf
    (comp2 specInf aff1Str chartInf_aff1Str _) (lineTrivInf f g y hy)

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem ovZero_eq : ovZero(φ, q, x, hx) = overlapTrivZero φ q x hx := rfl

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem ovInf_eq : ovInf(φ, q, x, hx) = overlapTrivInf φ q x hx := rfl

theorem lineGlueGm_hom_ovZero (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (lineGlueGm φ q x hx hQ h h').hom ≫ ovZero(φ, q, x, hx) = ovInf(φ, q, x, hx) := by
  rw [ovZero_eq, ovInf_eq]
  exact lineGlueGm_hom_overlapTrivZero φ q x hx hQ h h'

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem ovZero_comp_specPencil :
    ovZero(φ, q, x, hx) ≫ specPencil (A := LaurentPolynomial ℂ) (iA := algL) (T 1)
      ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q) = 0 :=
  overlapMap_comp_specPencil (iB := algL) (chartZero ℂ) specZero rfl chartZero_aff1Str
    (comp2 specZero aff1Str chartZero_aff1Str _) rfl (lineTrivZero φ q x hx) Polynomial.X
    (chartZero_X (k := ℂ)) _ _
    (lineTrivZero_comp_specPencil φ q x hx)

end Hom

local notation "algL" => (AddMonoidAlgebra.algebra : Algebra ℂ (LaurentPolynomial ℂ))
local notation "str(" A ")" => Spec.map (CommRingCat.ofHom (algebraMap ℂ A))

section Charts

variable {N N' : (Spec (.of ℂ)).Modules} [N.IsQuasicoherent]

theorem comp2_specZero_eq (N : (Spec (.of ℂ)).Modules) :
    comp2 specZero aff1Str chartZero_aff1Str N =
      comp2 specZero str(Polynomial ℂ) chartZero_aff1Str N := rfl

theorem comp2_specInf_eq (N : (Spec (.of ℂ)).Modules) :
    comp2 specInf aff1Str chartInf_aff1Str N =
      comp2 specInf str(Polynomial ℂ) chartInf_aff1Str N := rfl

theorem eq_tensorRes_zero_aux
    (c : (Scheme.Modules.pullback specZero).obj
      ((Scheme.Modules.pullback str(Polynomial ℂ)).obj N) ≅
        (Scheme.Modules.pullback str(LaurentPolynomial ℂ)).obj N)
    (hc : c = comp2 specZero str(Polynomial ℂ) chartZero_aff1Str N)
    {K : aff1.Modules} (τ : K ⟶ (Scheme.Modules.pullback aff1Str).obj N) (a : Γ(K, ⊤))
    (z' : LaurentPolynomial ℂ ⊗[ℂ] fibreModule N) (z : Polynomial ℂ ⊗[ℂ] fibreModule N)
    (hz' : fibreTensorEquiv N (LaurentPolynomial ℂ) z' =
      (overlapMap specZero c τ).app ⊤ (unitTop specZero K a))
    (hz : fibreTensorEquiv N (Polynomial ℂ) z = τ.app ⊤ a) :
    z' = LineGluing.tensorRes (fibreModule N) (chartZero ℂ) chartZero_algebraMap z :=
  eq_tensorRes_of_unitTop _ chartZero_algebraMap specZero rfl chartZero_aff1Str c hc τ _ rfl
    a z' z hz' hz

theorem eq_tensorRes_zero {K : aff1.Modules} (τ : K ⟶ (Scheme.Modules.pullback aff1Str).obj N)
    (a : Γ(K, ⊤))
    (z' : LaurentPolynomial ℂ ⊗[ℂ] fibreModule N) (z : Polynomial ℂ ⊗[ℂ] fibreModule N)
    (hz' : fibreTensorEquiv N (LaurentPolynomial ℂ) z' =
      (overlapMap specZero (comp2 specZero aff1Str chartZero_aff1Str N) τ).app ⊤
        (unitTop specZero K a))
    (hz : fibreTensorEquiv N (Polynomial ℂ) z = τ.app ⊤ a) :
    z' = LineGluing.tensorRes (fibreModule N) (chartZero ℂ) chartZero_algebraMap z :=
  eq_tensorRes_zero_aux _ (comp2_specZero_eq N) τ a z' z hz' hz

theorem eq_tensorRes_inf_aux
    (c₁ : (Scheme.Modules.pullback specInf).obj
      ((Scheme.Modules.pullback str(Polynomial ℂ)).obj N) ≅
        (Scheme.Modules.pullback str(LaurentPolynomial ℂ)).obj N)
    (hc₁ : c₁ = comp2 specInf str(Polynomial ℂ) chartInf_aff1Str N)
    {K₁ : aff1.Modules} (τ₁ : K₁ ⟶ (Scheme.Modules.pullback aff1Str).obj N)
    (c : (Scheme.Modules.pullback specZero).obj
      ((Scheme.Modules.pullback str(Polynomial ℂ)).obj N) ≅
        (Scheme.Modules.pullback str(LaurentPolynomial ℂ)).obj N)
    {K : aff1.Modules} (τ : K ⟶ (Scheme.Modules.pullback aff1Str).obj N)
    (γ : (Scheme.Modules.pullback specInf).obj K₁ ⟶ (Scheme.Modules.pullback specZero).obj K)
    (hγ : γ ≫ overlapMap specZero c τ = overlapMap specInf c₁ τ₁) (b : Γ(K₁, ⊤))
    (z' : LaurentPolynomial ℂ ⊗[ℂ] fibreModule N) (z : Polynomial ℂ ⊗[ℂ] fibreModule N)
    (hz' : fibreTensorEquiv N (LaurentPolynomial ℂ) z' =
      (overlapMap specZero c τ).app ⊤ (γ.app ⊤ (unitTop specInf K₁ b)))
    (hz : fibreTensorEquiv N (Polynomial ℂ) z = τ₁.app ⊤ b) :
    z' = LineGluing.tensorRes (fibreModule N) (chartInf ℂ) chartInf_algebraMap z :=
  eq_tensorRes_of_glue _ chartInf_algebraMap specInf rfl chartInf_aff1Str c₁ hc₁ τ₁ specZero c τ
    γ hγ _ rfl b z' z hz' hz

theorem eq_tensorRes_inf {K₁ : aff1.Modules} (τ₁ : K₁ ⟶ (Scheme.Modules.pullback aff1Str).obj N)
    {K : aff1.Modules} (τ : K ⟶ (Scheme.Modules.pullback aff1Str).obj N)
    (γ : (Scheme.Modules.pullback specInf).obj K₁ ⟶ (Scheme.Modules.pullback specZero).obj K)
    (hγ : γ ≫ overlapMap specZero (comp2 specZero aff1Str chartZero_aff1Str N) τ =
      overlapMap specInf (comp2 specInf aff1Str chartInf_aff1Str N) τ₁) (b : Γ(K₁, ⊤))
    (z' : LaurentPolynomial ℂ ⊗[ℂ] fibreModule N) (z : Polynomial ℂ ⊗[ℂ] fibreModule N)
    (hz' : fibreTensorEquiv N (LaurentPolynomial ℂ) z' =
      (overlapMap specZero (comp2 specZero aff1Str chartZero_aff1Str N) τ).app ⊤
        (γ.app ⊤ (unitTop specInf K₁ b)))
    (hz : fibreTensorEquiv N (Polynomial ℂ) z = τ₁.app ⊤ b) :
    z' = LineGluing.tensorRes (fibreModule N) (chartInf ℂ) chartInf_algebraMap z :=
  eq_tensorRes_inf_aux _ (comp2_specInf_eq N) τ₁ _ τ γ hγ b z' z hz' hz

variable [N'.IsQuasicoherent]

theorem chartHom_zero_surjective_aux
    (c : (Scheme.Modules.pullback specZero).obj
      ((Scheme.Modules.pullback str(Polynomial ℂ)).obj N) ≅
        (Scheme.Modules.pullback str(LaurentPolynomial ℂ)).obj N)
    (hc : c = comp2 specZero str(Polynomial ℂ) chartZero_aff1Str N)
    {K : aff1.Modules} [K.IsQuasicoherent] (τ : K ⟶ (Scheme.Modules.pullback aff1Str).obj N)
    (α β : N ⟶ N') (hτ : τ ≫ specPencil (A := Polynomial ℂ) Polynomial.X α β = 0)
    (hex : (ShortComplex.mk τ _ hτ).Exact)
    (hepi : Epi (specPencil (A := Polynomial ℂ) Polynomial.X α β))
    (hτ' : overlapMap specZero c τ ≫ specPencil (A := LaurentPolynomial ℂ) (iA := algL) (T 1)
      α β = 0) :
    Function.Surjective (chartHom (A := LaurentPolynomial ℂ) (iA := algL) (overlapMap specZero c τ)
      (T 1) α β hτ') :=
  chartHom_overlapMap_surjective (chartZero ℂ) specZero rfl chartZero_aff1Str c hc τ
    Polynomial.X (chartZero_X (k := ℂ)) α β hτ hex hepi

theorem chartHom_zero_surjective
    {K : aff1.Modules} [K.IsQuasicoherent] (τ : K ⟶ (Scheme.Modules.pullback aff1Str).obj N)
    (α β : N ⟶ N') (hτ : τ ≫ specPencil (A := Polynomial ℂ) Polynomial.X α β = 0)
    (hex : (ShortComplex.mk τ _ hτ).Exact)
    (hepi : Epi (specPencil (A := Polynomial ℂ) Polynomial.X α β))
    (hτ' : overlapMap specZero (comp2 specZero aff1Str chartZero_aff1Str N) τ ≫
      specPencil (A := LaurentPolynomial ℂ) (iA := algL) (T 1) α β = 0) :
    Function.Surjective (chartHom (A := LaurentPolynomial ℂ) (iA := algL)
      (overlapMap specZero (comp2 specZero aff1Str chartZero_aff1Str N) τ) (T 1) α β hτ') :=
  chartHom_zero_surjective_aux _ (comp2_specZero_eq N) τ α β hτ hex hepi hτ'

end Charts

section KerHom

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _)

local notation "ovZero(" f "," g "," y "," hy ")" =>
  overlapMap (A := Polynomial ℂ) (B := LaurentPolynomial ℂ) (iB := algL) specZero
    (comp2 specZero aff1Str chartZero_aff1Str _) (lineTrivZero f g y hy)

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
/-- The map of chart data on the chart at `0`. -/
noncomputable def kerF₀ : Γ(lineKerZero φ q x hx, ⊤) →ₗ[Polynomial ℂ]
    LinearMap.ker (LineGluing.pencilMap (Polynomial ℂ) Polynomial.X (fibreMap x φ)
      (fibreMap x q)) :=
  chartHom (A := Polynomial ℂ) (lineTrivZero φ q x hx) Polynomial.X
    ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q)
    (lineTrivZero_comp_specPencil φ q x hx)

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
/-- The map of chart data on the chart at `∞`. -/
noncomputable def kerF₁ : Γ(lineKerInf φ q x hx, ⊤) →ₗ[Polynomial ℂ]
    LinearMap.ker (LineGluing.pencilMap (Polynomial ℂ) Polynomial.X (fibreMap x q)
      (fibreMap x φ)) :=
  chartHom (A := Polynomial ℂ) (lineTrivInf φ q x hx) Polynomial.X
    ((Scheme.Modules.pullback x).map q) ((Scheme.Modules.pullback x).map φ)
    (lineTrivZero_comp_specPencil q φ x hx)

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
/-- The map of chart data on the overlap. -/
noncomputable def kerF₀₁ :
    Γ((Scheme.Modules.pullback specZero).obj (lineKerZero φ q x hx), ⊤) →ₗ[LaurentPolynomial ℂ]
      LinearMap.ker (LineGluing.pencilMap (LaurentPolynomial ℂ) (T 1) (fibreMap x φ)
        (fibreMap x q)) :=
  chartHom (A := LaurentPolynomial ℂ) (iA := algL) ovZero(φ, q, x, hx) (T 1)
    ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q)
    (ovZero_comp_specPencil φ q x hx)

omit [LocallyOfFiniteType X.hom] in
theorem kerF₀₁_coe (y : Γ((Scheme.Modules.pullback specZero).obj (lineKerZero φ q x hx), ⊤)) :
    fibreTensorEquiv ((Scheme.Modules.pullback x).obj E) (LaurentPolynomial ℂ)
      (kerF₀₁ φ q x hx y).1 = (ovZero(φ, q, x, hx)).app ⊤ y :=
  chartHom_coe (A := LaurentPolynomial ℂ) (iA := algL) ovZero(φ, q, x, hx) (T 1)
    ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q)
    (ovZero_comp_specPencil φ q x hx) y

omit [LocallyOfFiniteType X.hom] in
theorem kerF₀_coe (a : Γ(lineKerZero φ q x hx, ⊤)) :
    fibreTensorEquiv ((Scheme.Modules.pullback x).obj E) (Polynomial ℂ)
      (kerF₀ φ q x hx a).1 = (lineTrivZero φ q x hx).app ⊤ a :=
  chartHom_coe (A := Polynomial ℂ) (lineTrivZero φ q x hx) Polynomial.X
    ((Scheme.Modules.pullback x).map φ) ((Scheme.Modules.pullback x).map q)
    (lineTrivZero_comp_specPencil φ q x hx) a

omit [LocallyOfFiniteType X.hom] in
theorem kerF₁_coe (b : Γ(lineKerInf φ q x hx, ⊤)) :
    fibreTensorEquiv ((Scheme.Modules.pullback x).obj E) (Polynomial ℂ)
      (kerF₁ φ q x hx b).1 = (lineTrivInf φ q x hx).app ⊤ b :=
  chartHom_coe (A := Polynomial ℂ) (lineTrivInf φ q x hx) Polynomial.X
    ((Scheme.Modules.pullback x).map q) ((Scheme.Modules.pullback x).map φ)
    (lineTrivZero_comp_specPencil q φ x hx) b

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem const_res₀_eq : (LineGluing.const ℂ (fibreAt x E)).res₀ =
    LineGluing.tensorRes (fibreModule ((Scheme.Modules.pullback x).obj E)) (chartZero ℂ)
      chartZero_algebraMap := rfl

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem const_res₁_eq : (LineGluing.const ℂ (fibreAt x E)).res₁ =
    LineGluing.tensorRes (fibreModule ((Scheme.Modules.pullback x).obj E)) (chartInf ℂ)
      chartInf_algebraMap := rfl

variable (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))

theorem kerF_comm₀ (a : Γ(lineKerZero φ q x hx, ⊤)) :
    kerF₀₁ φ q x hx ((fibreGluing φ q x hx hQ h h').res₀ a) =
      (LineGluing.kerGluing (fibreMap x φ) (fibreMap x q)).res₀ (kerF₀ φ q x hx a) := by
  refine Subtype.ext (Eq.trans ?_ (LineGluing.kerGluing_res₀_coe _ _ _).symm)
  rw [const_res₀_eq]
  exact eq_tensorRes_zero (lineTrivZero φ q x hx) a _ _
    ((kerF₀₁_coe φ q x hx _).trans (congrArg (fun y => (ovZero(φ, q, x, hx)).app ⊤ y)
      (fibreGluing_res₀_apply φ q x hx hQ h h' a))) (kerF₀_coe φ q x hx a)

theorem kerF_comm₁ (b : Γ(lineKerInf φ q x hx, ⊤)) :
    kerF₀₁ φ q x hx ((fibreGluing φ q x hx hQ h h').res₁ b) =
      (LineGluing.kerGluing (fibreMap x φ) (fibreMap x q)).res₁ (kerF₁ φ q x hx b) := by
  refine Subtype.ext (Eq.trans ?_ (LineGluing.kerGluing_res₁_coe _ _ _).symm)
  rw [const_res₁_eq]
  exact eq_tensorRes_inf (lineTrivInf φ q x hx) (lineTrivZero φ q x hx)
    (lineGlueGm φ q x hx hQ h h').hom (lineGlueGm_hom_ovZero φ q x hx hQ h h') b _ _
    ((kerF₀₁_coe φ q x hx _).trans (congrArg (fun y => (ovZero(φ, q, x, hx)).app ⊤ y)
      (fibreGluing_res₁_apply φ q x hx hQ h h' b))) (kerF₁_coe φ q x hx b)

/-- **(a) The morphism from the restricted family to the kernel of `φ(x) - l q(x)`**, by
charts. -/
noncomputable def kerHom :
    LineGluing.Hom (fibreGluing φ q x hx hQ h h')
      (LineGluing.kerGluing (fibreMap x φ) (fibreMap x q)) where
  f₀ := kerF₀ φ q x hx
  f₁ := kerF₁ φ q x hx
  f₀₁ := kerF₀₁ φ q x hx
  comm₀ := kerF_comm₀ φ q x hx hQ h h'
  comm₁ := kerF_comm₁ φ q x hx hQ h h'

omit [LocallyOfFiniteType X.hom] in
theorem isQuasicoherent_lineKerZero : (lineKerZero φ q x hx).IsQuasicoherent :=
  Stacks.Modules.isQuasicoherent_pullback _ _
    (Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_kernel' _
      (Stacks.Modules.isQuasicoherent_pullback _ _ inferInstance)
      (Stacks.Modules.isQuasicoherent_pullback _ _ inferInstance))

include hQ h in
theorem kerF₀₁_surjective : Function.Surjective (kerF₀₁ φ q x hx) := by
  have := isQuasicoherent_lineKerZero φ q x hx
  have hl := exact_lineTrivZero φ q x hx hQ h
  exact chartHom_zero_surjective (lineTrivZero φ q x hx) _ _
    (lineTrivZero_comp_specPencil φ q x hx) hl.1 hl.2 (ovZero_comp_specPencil φ q x hx)

/-- **(a)** -/
theorem exists_kerHom_surjective :
    ∃ f : LineGluing.Hom (fibreGluing φ q x hx hQ h h')
      (LineGluing.kerGluing (fibreMap x φ) (fibreMap x q)), Function.Surjective f.f₀₁ :=
  ⟨kerHom φ q x hx hQ h h', kerF₀₁_surjective φ q x hx hQ h⟩

end KerHom


section Criterion

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _)

omit [LocallyOfFiniteType X.hom] in
include hx in
/-- **(b), surjectivity**: `φ(x) - l q(x) : E(x) → Q(x)` is onto when `φ - l q` is an
epimorphism. -/
theorem fibreMap_sub_smul_surjective (l : ℂ) [Epi (φ - l • q)] :
    Function.Surjective (fibreMap x φ - l • fibreMap x q) := by
  rw [← fibreMap_smul x hx, ← fibreMap_sub]
  exact fibreMap_surjective x _

/-- **(d) The criterion `x ∈ C ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0`**, with `x ∈ C` read as
`x^* Q ≠ 0`: the dimension of `E(x)` and, at the points where `x^* Q ≠ 0`, that of `Q(x)` are
hypotheses. -/
theorem not_isZero_pullback_iff_nontrivial_H1 (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (hV : finrank ℂ (fibreAt x E) = 2)
    (hW : ¬ IsZero ((Scheme.Modules.pullback x).obj Q) → finrank ℂ (fibreAt x Q) = 1) :
    ¬ IsZero ((Scheme.Modules.pullback x).obj Q) ↔
      Nontrivial ((fibreGluing φ q x hx hQ h h').twist (-1)).H1 := by
  by_cases hP : IsZero ((Scheme.Modules.pullback x).obj Q)
  · obtain ⟨U, hxU, hU⟩ := exists_opens_isZero_pullback Q hQ x hP
    have := subsingleton_H1_fibreGluing_twist φ q x hx U hxU hU hQ h h' (d := -1) le_rfl
    exact iff_of_false (not_not.2 hP) (not_nontrivial_iff_subsingleton.2 this)
  · have hq : Epi q := by
      have := h' 0
      rwa [zero_smul, sub_zero] at this
    refine nontrivial_H1_iff φ q x hx hQ h h' _
      (fun hn => exists_opens_isZero_pullback Q hQ x (not_not.1 hn)) hV (hW hP)
      (fibreMap x φ) (fibreMap x q) (fun _ => ⟨fun l => ?_, fibreMap_surjective x q,
        exists_kerHom_surjective φ q x hx hQ h h'⟩)
    have := h l
    exact fibreMap_sub_smul_surjective φ q x hx l

end Criterion

end AbelianPetri.Spectral.FibreLine
