/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.FibreLine
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffinePullbackSections

/-!
# The family of kernels of the pencil on a line `{x} × ℙ¹`, off the curve

Plan J, version 2, lemma C2, for a point `x` off the support of `Q`: the pieces (M1), (M2), (M3)
left open in `FibreLine.lean`, and the isomorphism they give.

The hypothesis "`x ∉ C`" is: an open `U ⊆ X` containing the image of `x` on which `Q` vanishes,
`IsZero ((Scheme.Modules.pullback U.ι).obj Q)`.

## What is proved

* `LineGluing.finrank_sections_const_twist_of_neg`, `LineGluing.const_isLocalizing`: a constant
  sheaf `V ⊗ 𝒪` on the line (any `V` over a field) has no sections after a negative twist, and
  is quasi-coherent.
* (M1) `isIso_pullback_lineAt_ι`: the restriction to `{x} × 𝔸¹` of `ker Ψ → p^*E` is an
  isomorphism (`isIso_pullback_kernel_ι`: on an open subscheme where the target vanishes the
  inclusion of a kernel is an isomorphism).
* (M2) `fibreTensorEquiv`: `A ⊗ N(pt) ≃ Γ(Spec A, str^* N)` for `N` quasi-coherent on `Spec ℂ`,
  with `fibreTensorEquiv_one_tmul`: `1 ⊗ v ↦` the pull-back of the section `v`.
* (M3) `lineGlue_hom_comp`: the restriction of `glueIso` to the line commutes with the maps of
  the two restricted kernels to `gmStr^* x^* E` (coherence of `pullbackComp`: `comp2_assoc`).
* `constIsoFibreGluing`: **`LineGluing.Iso (const ℂ E(x)) (fibreGluing φ q x …)`**, where
  `E(x) = fibreAt x E` is the space of global sections of `x^*E` on the point. On the chart `l`
  it is `chartEquiv`, `1 ⊗ v ↦` the section of the restricted kernel whose image in
  `aff1Str^* x^* E` is the pull-back of `v` (`chartEquiv_one_tmul`).
* `fibreGluing_isLocalizing`, `free_lineKerZero`, `free_lineKerInf`,
  `finrank_lineKerZero`, `finrank_lineKerInf` (rank over `ℂ[l]` = `dim E(x)`),
  `finrank_sections_fibreGluing_twist_of_neg` (**`h⁰(F|_{x × ℙ¹}(d)) = 0` for `d < 0`**, no
  hypothesis on `dim E(x)`), `finrank_sections_fibreGluing_twist` (`= 2 (d + 1)` if
  `dim E(x) = 2`).

## What is not proved

* `finrank ℂ (fibreAt x E) = 2` from `E` locally free of rank two: it is a hypothesis where it
  is used.
* Nothing at the points of the curve (`FibreLineOn.lean`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AbelianPetri.Spectral

namespace LineGluing

open Polynomial LaurentPolynomial Module TensorProduct

section ConstGeneral

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem basis_repr_tensorRes {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {ι : Type*} (b : Basis ι k V) (σ : A →+* B)
    (hσ : ∀ c : k, σ (algebraMap k A c) = algebraMap k B c) (x : A ⊗[k] V) (i : ι) :
    (Algebra.TensorProduct.basis B b).repr (tensorRes V σ hσ x) i =
      σ ((Algebra.TensorProduct.basis A b).repr x i) := by
  induction x with
  | tmul a v =>
    rw [tensorRes_tmul, Algebra.TensorProduct.basis_repr_tmul,
      Algebra.TensorProduct.basis_repr_tmul]
    simp [hσ]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem chartInf_injective : Function.Injective (chartInf k) := fun _ _ h =>
  toLaurent_injective (invert.injective h)

/-- A twist of negative degree of a constant sheaf has no sections. -/
theorem eq_zero_of_mem_sections_const_twist {d : ℤ} (hd : d < 0)
    {s : (k[X] ⊗[k] V) × (k[X] ⊗[k] V)}
    (hs : s ∈ ((const k V).twist d).sections) : s = 0 := by
  let b := Basis.ofVectorSpace k V
  have hs' := (mem_sections _ _).1 hs
  have hsub : Subsingleton (O k d).sections := by
    rw [← Module.finrank_zero_iff (R := k), finrank_sections_O]
    lia
  have key : ∀ i, (Algebra.TensorProduct.basis k[X] b).repr s.1 i = 0 ∧
      (Algebra.TensorProduct.basis k[X] b).repr s.2 i = 0 := by
    intro i
    have h1 := congrArg (fun z => (Algebra.TensorProduct.basis k[T;T⁻¹] b).repr z i) hs'
    simp only [twist_res₀, twist_res₁_apply, map_smul, Finsupp.smul_apply] at h1
    have h2 : (((Algebra.TensorProduct.basis k[X] b).repr s.1 i,
        (Algebra.TensorProduct.basis k[X] b).repr s.2 i) : k[X] × k[X]) ∈ (O k d).sections := by
      rw [mem_sections]
      refine ((basis_repr_tensorRes b _ _ _ i).symm.trans h1).trans ?_
      exact congrArg (fun z => (T d : k[T;T⁻¹]) • z) (basis_repr_tensorRes b _ _ _ i)
    have h3 := congrArg Subtype.val (Subsingleton.elim (⟨_, h2⟩ : (O k d).sections) 0)
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  refine Prod.ext ?_ ?_
  · apply (Algebra.TensorProduct.basis k[X] b).repr.injective
    refine Finsupp.ext fun i => ?_
    rw [(key i).1]; rfl
  · apply (Algebra.TensorProduct.basis k[X] b).repr.injective
    refine Finsupp.ext fun i => ?_
    rw [(key i).2]; rfl

theorem finrank_sections_const_twist_of_neg {d : ℤ} (hd : d < 0) :
    finrank k ((const k V).twist d).sections = 0 := by
  have : Subsingleton ((const k V).twist d).sections :=
    ⟨fun s t => Subtype.ext ((eq_zero_of_mem_sections_const_twist hd s.2).trans
      (eq_zero_of_mem_sections_const_twist hd t.2).symm)⟩
  exact Module.finrank_zero_of_subsingleton

theorem chartZero_X_pow (n : ℕ) : chartZero k (Polynomial.X ^ n) = T (n : ℤ) := by
  rw [map_pow, chartZero_X, T_pow, mul_one]

theorem chartInf_X_pow (n : ℕ) : chartInf k (Polynomial.X ^ n) = T (-(n : ℤ)) := by
  rw [map_pow, chartInf_X, T_pow, mul_neg, mul_one]

/-- The constant sheaf is quasi-coherent. -/
theorem const_isLocalizing : (const k V).IsLocalizing where
  exists_res₀ z := by
    induction z with
    | tmul p v =>
      obtain ⟨n, f, hf⟩ := (unit_isLocalizing (k := k)).exists_res₀ p
      refine ⟨n, f ⊗ₜ[k] v, ?_⟩
      rw [const_res₀_tmul, smul_tmul']
      exact congrArg (· ⊗ₜ[k] v) hf
    | add z z' hz hz' =>
      obtain ⟨n, a, ha⟩ := hz
      obtain ⟨m, a', ha'⟩ := hz'
      refine ⟨n + m, (Polynomial.X ^ m : k[X]) • a + (Polynomial.X ^ n : k[X]) • a', ?_⟩
      rw [map_add, map_smulₛₗ, map_smulₛₗ, ha, ha', chartZero_X_pow, chartZero_X_pow, smul_smul,
        smul_smul, ← T_add, ← T_add, smul_add, Nat.cast_add, add_comm (m : ℤ)]
  eq_zero₀ a ha := by
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul]
    let b := Basis.ofVectorSpace k V
    apply (Algebra.TensorProduct.basis k[X] b).repr.injective
    refine Finsupp.ext fun i => ?_
    have h1 := congrArg (fun z => (Algebra.TensorProduct.basis k[T;T⁻¹] b).repr z i) ha
    have h2 := (basis_repr_tensorRes b (chartZero k) chartZero_algebraMap a i).symm.trans h1
    simp only [map_zero, Finsupp.zero_apply] at h2 ⊢
    exact toLaurent_injective (h2.trans (map_zero _).symm)
  exists_res₁ z := by
    induction z with
    | tmul p v =>
      obtain ⟨n, f, hf⟩ := (unit_isLocalizing (k := k)).exists_res₁ p
      refine ⟨n, f ⊗ₜ[k] v, ?_⟩
      rw [const_res₁_tmul, smul_tmul']
      exact congrArg (· ⊗ₜ[k] v) hf
    | add z z' hz hz' =>
      obtain ⟨n, a, ha⟩ := hz
      obtain ⟨m, a', ha'⟩ := hz'
      refine ⟨n + m, (Polynomial.X ^ m : k[X]) • a + (Polynomial.X ^ n : k[X]) • a', ?_⟩
      rw [map_add, map_smulₛₗ, map_smulₛₗ, ha, ha', chartInf_X_pow, chartInf_X_pow, smul_smul,
        smul_smul, ← T_add, ← T_add, smul_add, Nat.cast_add, neg_add, add_comm (-(m : ℤ))]
  eq_zero₁ a ha := by
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul]
    let b := Basis.ofVectorSpace k V
    apply (Algebra.TensorProduct.basis k[X] b).repr.injective
    refine Finsupp.ext fun i => ?_
    have h1 := congrArg (fun z => (Algebra.TensorProduct.basis k[T;T⁻¹] b).repr z i) ha
    have h2 := (basis_repr_tensorRes b (chartInf k) chartInf_algebraMap a i).symm.trans h1
    simp only [map_zero, Finsupp.zero_apply] at h2 ⊢
    exact chartInf_injective (h2.trans (map_zero _).symm)

end ConstGeneral

end LineGluing

namespace FibreLine

open PencilFamily PencilChart LaurentPolynomial Scheme.Modules Module

attribute [local instance] AlgebraicGeometry.modulesLinear

section Unit

variable {X Y Z : Scheme.{0}}

theorem unitTop_naturality (f : X ⟶ Y) {N N' : Y.Modules} (g : N ⟶ N') (n : Γ(N, ⊤)) :
    unitTop f N' (g.app ⊤ n) = ((Scheme.Modules.pullback f).map g).app ⊤ (unitTop f N n) := by
  have h := congrArg (fun k => Scheme.Modules.Hom.app k ⊤)
    ((pullbackPushforwardAdjunction f).unit.naturality g)
  exact ConcreteCategory.congr_hom h n

theorem unitTop_congr {f g : X ⟶ Y} (h : f = g) (N : Y.Modules) (n : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤ (unitTop f N n) = unitTop g N n := by
  subst h
  rfl

theorem unitTop_comp (f : X ⟶ Y) (g : Y ⟶ Z) (N : Z.Modules) (n : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).inv.app N).app ⊤ (unitTop (f ≫ g) N n) =
      unitTop f _ (unitTop g N n) := by
  have h := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv N
  rw [conjugateEquiv_pullbackComp_inv] at h
  have h2 := congrArg (fun k => Scheme.Modules.Hom.app k ⊤) h
  exact (ConcreteCategory.congr_hom h2 n).symm

end Unit

section Gamma

variable {S : Type} [CommRing S]

/-- Global sections of an isomorphism of modules on `Spec S`, as an `S`-linear equivalence. -/
noncomputable def gammaEquiv {P P' : (Spec (.of S)).Modules} (e : P ≅ P') :
    letI := specModule S P ⊤
    letI := specModule S P' ⊤
    Γ(P, ⊤) ≃ₗ[S] Γ(P', ⊤) :=
  letI := specModule S P ⊤
  letI := specModule S P' ⊤
  LinearEquiv.ofLinearMap (gammaMap e.hom) (gammaMap e.inv)
    (LinearMap.ext fun m =>
      ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) e.inv_hom_id) m)
    (LinearMap.ext fun m =>
      ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) e.hom_inv_id) m)

end Gamma

section Fibre

/-- The fibre of a sheaf on the point `Spec ℂ`: its global sections, as a `ℂ`-vector space. -/
noncomputable abbrev fibreModule (N : (Spec (.of ℂ)).Modules) : ModuleCat.{0} (CommRingCat.of ℂ) :=
  (modulesSpecToSheaf.obj N).presheaf.obj (.op ⊤)

noncomputable instance (N : (Spec (.of ℂ)).Modules) : Module ℂ (fibreModule N) :=
  (fibreModule N).isModule

variable (N : (Spec (.of ℂ)).Modules) [N.IsQuasicoherent] (A : Type) [CommRing A] [Algebra ℂ A]

/-- `A ⊗ N(pt) ≅ Γ(Spec A, str^* N)` for a quasi-coherent sheaf `N` on the point. -/
noncomputable def fibreTensorEquiv :
    letI := specModule A
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))).obj N) ⊤
    A ⊗[ℂ] (fibreModule N) ≃ₗ[A]
      Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))).obj N, ⊤) :=
  (pullbackTildeΓTensorEquiv (R := ℂ) (S := A) (fibreModule N)).symm.trans
    (gammaEquiv ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))).mapIso
      (asIso N.fromTildeΓ)))

omit [N.IsQuasicoherent] in
theorem fromTildeΓ_app_toOpen (v : fibreModule N) :
    N.fromTildeΓ.app ⊤ ((tilde.toOpen (fibreModule N) ⊤).hom v) = v := by
  have h := Scheme.Modules.toOpen_fromTildeΓ_app N ⊤
  have h2 := congrArg (fun k => k.hom v) h
  refine (show _ = _ from h2).trans ?_
  have e : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ ⊤)).op = 𝟙 _ := rfl
  rw [e, CategoryTheory.Functor.map_id]
  rfl

theorem fibreTensorEquiv_one_tmul (v : fibreModule N) :
    fibreTensorEquiv N A (1 ⊗ₜ[ℂ] v) =
      unitTop (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) N v := by
  have h1 : fibreTensorEquiv N A (1 ⊗ₜ[ℂ] v) =
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))).map
        N.fromTildeΓ).app ⊤
        ((pullbackTildeΓTensorEquiv (R := ℂ) (S := A) (fibreModule N)).symm (1 ⊗ₜ[ℂ] v)) := rfl
  refine h1.trans ?_
  refine (congrArg _ (pullbackTildeΓTensorEquiv_symm_one_tmul (S := A) (fibreModule N) v)).trans ?_
  exact (unitTop_naturality _ N.fromTildeΓ _).symm.trans
    (congrArg _ (fromTildeΓ_app_toOpen N v))

end Fibre

section Coherence

variable {W A B C : Scheme.{0}}

/-- `f^* g^* M ≅ k^* M` for `f ≫ g = k`. -/
noncomputable def comp2 (f : A ⟶ B) (g : B ⟶ C) {k : A ⟶ C} (e : f ≫ g = k) (M : C.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅
      (Scheme.Modules.pullback k).obj M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr e).app M

theorem comp2_hom (f : A ⟶ B) (g : B ⟶ C) {k : A ⟶ C} (e : f ≫ g = k) (M : C.Modules) :
    (comp2 f g e M).hom = (Scheme.Modules.pullbackComp f g).hom.app M ≫
      (Scheme.Modules.pullbackCongr e).hom.app M := rfl

theorem comp2_rfl (f : A ⟶ B) (g : B ⟶ C) (M : C.Modules) :
    comp2 f g rfl M = (Scheme.Modules.pullbackComp f g).app M := by
  ext : 1
  simp [comp2, Scheme.Modules.pullbackCongr]

theorem comp2_assoc (f : W ⟶ A) (g : A ⟶ B) (h : B ⟶ C) {u : W ⟶ B} {w : A ⟶ C} {t : W ⟶ C}
    (eu : f ≫ g = u) (ew : g ≫ h = w) (eut : u ≫ h = t) (ewt : f ≫ w = t) (M : C.Modules) :
    (Scheme.Modules.pullback f).map (comp2 g h ew M).hom ≫ (comp2 f w ewt M).hom =
      (comp2 f g eu ((Scheme.Modules.pullback h).obj M)).hom ≫ (comp2 u h eut M).hom := by
  subst eu ew eut
  have hh := congrArg (fun α => α.app M) (Scheme.Modules.pseudofunctor_associativity f g h)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] at hh
  simp only [comp2, Iso.trans_hom, Iso.app_hom, Scheme.Modules.pullbackCongr, eqToIso.hom,
    eqToHom_refl, NatTrans.id_app, Category.comp_id]
  rw [← hh]
  simp [← Functor.map_comp_assoc]

end Coherence

section Kernel

/-- On an open subscheme where the target vanishes, the inclusion of a kernel is an
isomorphism. -/
theorem isIso_pullback_kernel_ι {Y V : Scheme.{0}} {A B : Y.Modules} (Ψ : A ⟶ B) (j : V ⟶ Y)
    [IsOpenImmersion j] (hz : IsZero ((Scheme.Modules.pullback j).obj B)) :
    IsIso ((Scheme.Modules.pullback j).map (kernel.ι Ψ)) := by
  rw [← NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback j)]
  have hz' : IsZero ((Scheme.Modules.restrictFunctor j).obj B) :=
    IsZero.of_iso hz ((Scheme.Modules.restrictFunctorIsoPullback j).app B)
  have hlim := isLimitForkMapOfIsLimit (Scheme.Modules.restrictFunctor j) (kernel.condition Ψ)
    (kernelIsKernel Ψ)
  exact Limits.isIso_limit_cone_parallelPair_of_eq (hz'.eq_of_tgt _ _) hlim

end Kernel

section Line

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

omit [LocallyOfFiniteType X.hom] in
/-- **M1.** If `Q` vanishes on an open neighbourhood `U` of the point `x`, the restriction to
the line `{x} × 𝔸¹` of the inclusion `ker Ψ → p^*E` is an isomorphism. -/
theorem isIso_pullback_lineAt_ι (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q)) :
    IsIso ((Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamily φ q))) := by
  have hz : IsZero ((Scheme.Modules.pullback (famX X ⁻¹ᵁ U).ι).obj
      ((Scheme.Modules.pullback (famX X)).obj Q)) :=
    IsZero.of_iso ((Scheme.Modules.pullback (famX X ∣_ U)).map_isZero hU)
      (comp2 _ _ (morphismRestrict_ι (famX X) U).symm Q ≪≫ (comp2 _ _ rfl Q).symm)
  have h1 := isIso_pullback_kernel_ι (pencilFamily φ q) (famX X ⁻¹ᵁ U).ι hz
  have hr : Set.range (lineAt x hx).base ⊆ Set.range (famX X ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    have h2 : (famX X).base ((lineAt x hx).base y) = x.base (aff1Str.base y) :=
      congrArg (fun k : aff1 ⟶ X.left => k.base y) (lineAt_famX x hx)
    change (famX X).base ((lineAt x hx).base y) ∈ U
    rw [h2]
    exact hxU ⟨_, rfl⟩
  let ν : Scheme.Modules.pullback (famX X ⁻¹ᵁ U).ι ⋙
      Scheme.Modules.pullback (IsOpenImmersion.lift (famX X ⁻¹ᵁ U).ι (lineAt x hx) hr) ≅
      Scheme.Modules.pullback (lineAt x hx) :=
    Scheme.Modules.pullbackComp _ _ ≪≫
      Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac _ _ hr)
  rw [← NatIso.isIso_map_iff ν]
  have := h1
  change IsIso ((Scheme.Modules.pullback _).map ((Scheme.Modules.pullback (famX X ⁻¹ᵁ U).ι).map
    (kernel.ι (pencilFamily φ q))))
  infer_instance

end Line

section Abstract

theorem glue_aux {C : Type*} [Category C] {A₀ A₁ B₀ B₁ T T' : C} (s₁ : A₁ ≅ B₁) (γ : B₁ ≅ B₀)
    (s₀ : A₀ ≅ B₀) {u₀ : A₀ ⟶ T} {u₁ : A₁ ⟶ T} {v₀ : B₀ ⟶ T'} {v₁ : B₁ ⟶ T'} {n : T' ⟶ T}
    (h0 : s₀.inv ≫ u₀ = v₀ ≫ n) (h1 : s₁.inv ≫ u₁ = v₁ ≫ n) (hg : γ.hom ≫ v₀ = v₁) :
    (s₁ ≪≫ γ ≪≫ s₀.symm).hom ≫ u₀ = u₁ := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h0, ← Category.assoc γ.hom, hg, ← h1, Iso.hom_inv_id_assoc]

end Abstract

section Glue

theorem squareIso_hom_naturality {W A B Y : Scheme.{0}} {j : W ⟶ A} {c : A ⟶ Y} {g : W ⟶ B}
    {l : B ⟶ Y} (h : j ≫ c = g ≫ l) {K K' : Y.Modules} (f : K ⟶ K') :
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback l).map f) ≫ (squareIso h K').hom =
      (squareIso h K).hom ≫ (Scheme.Modules.pullback j).map ((Scheme.Modules.pullback c).map f) :=
  (Scheme.Modules.pullbackComp g l ≪≫ Scheme.Modules.pullbackCongr h.symm ≪≫
    (Scheme.Modules.pullbackComp j c).symm).hom.naturality f

theorem squareIso_inv_naturality {W A B Y : Scheme.{0}} {j : W ⟶ A} {c : A ⟶ Y} {g : W ⟶ B}
    {l : B ⟶ Y} (h : j ≫ c = g ≫ l) {K K' : Y.Modules} (f : K ⟶ K') :
    (squareIso h K).inv ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback l).map f) =
      (Scheme.Modules.pullback j).map ((Scheme.Modules.pullback c).map f) ≫
        (squareIso h K').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact squareIso_hom_naturality h f

theorem squareIso_eq {W A B Y : Scheme.{0}} {j : W ⟶ A} {c : A ⟶ Y} {g : W ⟶ B}
    {l : B ⟶ Y} (h : j ≫ c = g ≫ l) (K : Y.Modules) :
    squareIso h K = comp2 g l h.symm K ≪≫ (comp2 j c rfl K).symm := by
  ext : 1
  simp [squareIso, comp2, Scheme.Modules.pullbackCongr]

variable {X : Over (Spec (.of ℂ))} (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

/-- The canonical isomorphism `(lineGmAt x)^* pr^* M ≅ gmStr^* x^* M`. -/
noncomputable def lineGmPullbackIso (M : X.left.Modules) :
    (Scheme.Modules.pullback (lineGmAt x hx)).obj ((Scheme.Modules.pullback (famGmX X)).obj M) ≅
      (Scheme.Modules.pullback gmStr).obj ((Scheme.Modules.pullback x).obj M) :=
  comp2 (lineGmAt x hx) (famGmX X) (lineGmAt_famGmX x hx) M ≪≫ (comp2 gmStr x rfl M).symm

theorem chartPullbackIso_hom_app (a : LaurentPolynomial ℂ) (M : X.left.Modules) :
    (PencilChart.chartPullbackIso X a).hom.app M =
      (comp2 (chart X a) (famX X) (chart_famX a) M).hom := (comp2_hom _ _ _ _).symm

theorem linePullbackIso_hom_comp (M : X.left.Modules) :
    (linePullbackIso x hx M).hom ≫ (comp2 aff1Str x rfl M).hom =
      (comp2 (lineAt x hx) (famX X) (lineAt_famX x hx) M).hom := by
  simp [linePullbackIso, comp2, Scheme.Modules.pullbackCongr]

theorem coherence_chart (a : LaurentPolynomial ℂ) (cm : gm ⟶ aff1)
    (hc : lineGmAt x hx ≫ chart X a = cm ≫ lineAt x hx) (ec : cm ≫ aff1Str = gmStr)
    (M : X.left.Modules) :
    (squareIso hc ((Scheme.Modules.pullback (famX X)).obj M)).inv ≫
        (Scheme.Modules.pullback cm).map (linePullbackIso x hx M).hom ≫
          (comp2 cm aff1Str ec ((Scheme.Modules.pullback x).obj M)).hom =
      (Scheme.Modules.pullback (lineGmAt x hx)).map
          (comp2 (chart X a) (famX X) (chart_famX a) M).hom ≫
        (lineGmPullbackIso x hx M).hom := by
  have hl := linePullbackIso_hom_comp x hx M
  have et : (lineGmAt x hx ≫ chart X a) ≫ famX X = gmStr ≫ x := by
    rw [Category.assoc, chart_famX, lineGmAt_famGmX]
  have ewt : cm ≫ aff1Str ≫ x = gmStr ≫ x := by rw [← Category.assoc, ec]
  have R := comp2_assoc (lineGmAt x hx) (chart X a) (famX X) rfl (chart_famX a) et
    (lineGmAt_famGmX x hx) M
  have L1 := comp2_assoc cm aff1Str x ec rfl rfl ewt M
  have L2 := comp2_assoc cm (lineAt x hx) (famX X) hc.symm (lineAt_famX x hx) et ewt M
  rw [← cancel_mono (comp2 gmStr x rfl M).hom]
  simp only [lineGmPullbackIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [R, ← L1, ← Functor.map_comp_assoc, hl, L2, squareIso_eq]
  simp

variable [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}

omit [LocallyOfFiniteType X.hom] in
theorem flat_chart (a : LaurentPolynomial ℂ) (cm : gm ⟶ aff1)
    (hc : lineGmAt x hx ≫ chart X a = cm ≫ lineAt x hx) (ec : cm ≫ aff1Str = gmStr)
    {K : (fam X).Modules} (ι : K ⟶ (Scheme.Modules.pullback (famX X)).obj E) :
    (squareIso hc K).inv ≫
        (Scheme.Modules.pullback cm).map ((Scheme.Modules.pullback (lineAt x hx)).map ι ≫
          (linePullbackIso x hx E).hom) ≫
          (comp2 cm aff1Str ec ((Scheme.Modules.pullback x).obj E)).hom =
      (Scheme.Modules.pullback (lineGmAt x hx)).map
          ((Scheme.Modules.pullback (chart X a)).map ι ≫
            (comp2 (chart X a) (famX X) (chart_famX a) E).hom) ≫
        (lineGmPullbackIso x hx E).hom := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← coherence_chart x hx a cm hc ec E, ← Category.assoc, squareIso_inv_naturality,
    Category.assoc]

/-- `Spec` of `chartZero`, as a morphism `𝔾_m → 𝔸¹`. -/
noncomputable abbrev specZero : gm ⟶ aff1 := Spec.map (CommRingCat.ofHom (chartZero ℂ))

/-- `Spec` of `chartInf`, as a morphism `𝔾_m → 𝔸¹`. -/
noncomputable abbrev specInf : gm ⟶ aff1 := Spec.map (CommRingCat.ofHom (chartInf ℂ))

theorem chartZero_aff1Str : specZero ≫ aff1Str = gmStr := by
  rw [specZero, ← gmTo_T_one, gmTo_aff1Str]

theorem chartInf_aff1Str : specInf ≫ aff1Str = gmStr := by
  rw [specInf, ← gmTo_T_neg_one, gmTo_aff1Str]

variable [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q)

theorem glueIso_inv_comp (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (glueIso hQ φ q h h').inv ≫
        (Scheme.Modules.pullback (chart X (T 1))).map (kernel.ι (pencilFamily φ q)) ≫
          (comp2 (chart X (T 1)) (famX X) (chart_famX _) E).hom =
      (Scheme.Modules.pullback (chart X (T (-1)))).map (kernel.ι (pencilFamilyInfty φ q)) ≫
        (comp2 (chart X (T (-1))) (famX X) (chart_famX _) E).hom := by
  have e := glueIso_hom_comp hQ φ q h h'
  rw [chartPullbackIso_hom_app, chartPullbackIso_hom_app] at e
  rw [Iso.inv_comp_eq]
  exact e.symm

theorem map_glueIso_inv_comp (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    ((Scheme.Modules.pullback (lineGmAt x hx)).mapIso (glueIso hQ φ q h h').symm).hom ≫
      (Scheme.Modules.pullback (lineGmAt x hx)).map
        ((Scheme.Modules.pullback (chart X (T 1))).map (kernel.ι (pencilFamily φ q)) ≫
          (comp2 (chart X (T 1)) (famX X) (chart_famX _) E).hom) =
      (Scheme.Modules.pullback (lineGmAt x hx)).map
        ((Scheme.Modules.pullback (chart X (T (-1)))).map (kernel.ι (pencilFamilyInfty φ q)) ≫
          (comp2 (chart X (T (-1))) (famX X) (chart_famX _) E).hom) := by
  rw [Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp, glueIso_inv_comp]

theorem lineGlue_eq (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    lineGlue φ q x hx hQ h h' =
      squareIso (lineGmAt_chartInf x hx) (kernel (pencilFamilyInfty φ q)) ≪≫
        (Scheme.Modules.pullback (lineGmAt x hx)).mapIso (glueIso hQ φ q h h').symm ≪≫
          (squareIso (lineGmAt_chartZero x hx) (kernel (pencilFamily φ q))).symm := rfl

theorem lineGlue_key (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (squareIso (lineGmAt_chartInf x hx) (kernel (pencilFamilyInfty φ q)) ≪≫
        (Scheme.Modules.pullback (lineGmAt x hx)).mapIso (glueIso hQ φ q h h').symm ≪≫
          (squareIso (lineGmAt_chartZero x hx) (kernel (pencilFamily φ q))).symm).hom ≫
        (Scheme.Modules.pullback specZero).map
          ((Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamily φ q)) ≫
            (linePullbackIso x hx E).hom) ≫
          (comp2 specZero aff1Str chartZero_aff1Str ((Scheme.Modules.pullback x).obj E)).hom =
      (Scheme.Modules.pullback specInf).map
          ((Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamilyInfty φ q)) ≫
            (linePullbackIso x hx E).hom) ≫
        (comp2 specInf aff1Str chartInf_aff1Str ((Scheme.Modules.pullback x).obj E)).hom :=
  glue_aux _ _ _ (flat_chart x hx (T 1) specZero (lineGmAt_chartZero x hx) chartZero_aff1Str
    (kernel.ι (pencilFamily φ q))) (flat_chart x hx (T (-1)) specInf (lineGmAt_chartInf x hx)
    chartInf_aff1Str (kernel.ι (pencilFamilyInfty φ q))) (map_glueIso_inv_comp x hx φ q hQ h h')

/-- **M3.** The restriction of `glueIso` to the line is compatible with the maps of the two
restricted kernels to `gmStr^* x^* E`. -/
theorem lineGlue_hom_comp (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (lineGlue φ q x hx hQ h h').hom ≫
        (Scheme.Modules.pullback specZero).map
          ((Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamily φ q)) ≫
            (linePullbackIso x hx E).hom) ≫
          (comp2 specZero aff1Str chartZero_aff1Str ((Scheme.Modules.pullback x).obj E)).hom =
      (Scheme.Modules.pullback specInf).map
          ((Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamilyInfty φ q)) ≫
            (linePullbackIso x hx E).hom) ≫
        (comp2 specInf aff1Str chartInf_aff1Str ((Scheme.Modules.pullback x).obj E)).hom := by
  rw [lineGlue_eq]
  exact lineGlue_key x hx φ q hQ h h'

end Glue

section Assembly

theorem unitTop_comp2 {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) {k : A ⟶ C}
    (e : f ≫ g = k) (N : C.Modules) (n : Γ(N, ⊤)) :
    (comp2 f g e N).inv.app ⊤ (unitTop k N n) = unitTop f _ (unitTop g N n) := by
  subst e
  rw [comp2_rfl]
  exact unitTop_comp f g N n

theorem comp_app_apply {S : Scheme.{0}} {P P' P'' : S.Modules} (f : P ⟶ P') (g : P' ⟶ P'')
    (z : Γ(P, ⊤)) : (f ≫ g).app ⊤ z = g.app ⊤ (f.app ⊤ z) := rfl

theorem inv_app_app {S : Scheme.{0}} {P P' : S.Modules} (a : P ⟶ P') [IsIso a] (y : Γ(P, ⊤)) :
    (inv a).app ⊤ (a.app ⊤ y) = y :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) (IsIso.hom_inv_id a)) y

theorem inv_app_eq {S : Scheme.{0}} {P P' : S.Modules} (a : P ⟶ P') [IsIso a] {y : Γ(P, ⊤)}
    {w : Γ(P', ⊤)} (h : a.app ⊤ y = w) : (inv a).app ⊤ w = y := by
  rw [← h, inv_app_app]

/-- The overlap trivialisation of a sheaf trivialised by `u` on a chart, on the pull-back of a
section. -/
theorem overlap_app_unitTop {Sb Sa P : Scheme.{0}} (s : Sb ⟶ Sa) (strA : Sa ⟶ P)
    {strB : Sb ⟶ P} (e : s ≫ strA = strB) (N : P.Modules) {K : Sa.Modules}
    (u : K ⟶ (Scheme.Modules.pullback strA).obj N) [IsIso u] (n : Γ(N, ⊤)) :
    ((Scheme.Modules.pullback s).map u ≫ (comp2 s strA e N).hom).app ⊤
        (unitTop s K ((inv u).app ⊤ (unitTop strA N n))) = unitTop strB N n := by
  rw [unitTop_naturality s (inv u), ← unitTop_comp2 s strA e N n]
  have hid : (comp2 s strA e N).inv ≫ (Scheme.Modules.pullback s).map (inv u) ≫
      (Scheme.Modules.pullback s).map u ≫ (comp2 s strA e N).hom = 𝟙 _ := by
    rw [← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp,
      Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) hid) (unitTop strB N n)

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem const_one_tmul₀ (v : V) :
    (LineGluing.const ℂ V).res₀ (1 ⊗ₜ[ℂ] v) = 1 ⊗ₜ[ℂ] v := by
  rw [LineGluing.const_res₀_tmul, map_one (chartZero ℂ)]

theorem const_one_tmul₁ (v : V) :
    (LineGluing.const ℂ V).res₁ (1 ⊗ₜ[ℂ] v) = 1 ⊗ₜ[ℂ] v := by
  rw [LineGluing.const_res₁_tmul, map_one (chartInf ℂ)]

theorem comm_of_one_tmul {A B M M' : Type} [CommRing A] [CommRing B] [Algebra ℂ A]
    [Algebra ℂ B] [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module B M']
    {σ : A →+* B} (r : A ⊗[ℂ] V →ₛₗ[σ] B ⊗[ℂ] V) (e : A ⊗[ℂ] V →ₗ[A] M) (r' : M →ₛₗ[σ] M')
    (e' : B ⊗[ℂ] V →ₗ[B] M') (h : ∀ v : V, e' (r (1 ⊗ₜ[ℂ] v)) = r' (e (1 ⊗ₜ[ℂ] v)))
    (m : A ⊗[ℂ] V) : e' (r m) = r' (e m) := by
  induction m with
  | tmul p v =>
    have hp : p ⊗ₜ[ℂ] v = p • ((1 : A) ⊗ₜ[ℂ] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hp, map_smulₛₗ, LinearMap.map_smul, LinearMap.map_smul, map_smulₛₗ, h]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

variable (N : (Spec (.of ℂ)).Modules) [N.IsQuasicoherent]

/-- A sheaf on `𝔸¹` trivialised by the fibre `N`: its sections. -/
noncomputable def chartEquiv {K : aff1.Modules} (u : K ⟶ (Scheme.Modules.pullback aff1Str).obj N)
    [IsIso u] : Polynomial ℂ ⊗[ℂ] fibreModule N ≃ₗ[Polynomial ℂ] Γ(K, ⊤) :=
  (fibreTensorEquiv N (Polynomial ℂ)).trans (gammaEquiv (asIso u).symm)

theorem chartEquiv_one_tmul {K : aff1.Modules}
    (u : K ⟶ (Scheme.Modules.pullback aff1Str).obj N) [IsIso u] (v : fibreModule N) :
    chartEquiv N u (1 ⊗ₜ[ℂ] v) = (inv u).app ⊤ (unitTop aff1Str N v) :=
  congrArg ((inv u).app ⊤) (fibreTensorEquiv_one_tmul N (Polynomial ℂ) v)

/-- A sheaf on `𝔾_m` trivialised by the fibre `N`: its sections. -/
noncomputable def overlapEquiv {K : gm.Modules} (a : K ⟶ (Scheme.Modules.pullback gmStr).obj N)
    [IsIso a] : LaurentPolynomial ℂ ⊗[ℂ] fibreModule N ≃ₗ[LaurentPolynomial ℂ] Γ(K, ⊤) :=
  (fibreTensorEquiv N (LaurentPolynomial ℂ)).trans (gammaEquiv (asIso a).symm)

theorem overlapEquiv_one_tmul {K : gm.Modules}
    (a : K ⟶ (Scheme.Modules.pullback gmStr).obj N) [IsIso a] (v : fibreModule N) :
    overlapEquiv N a (1 ⊗ₜ[ℂ] v) = (inv a).app ⊤ (unitTop gmStr N v) :=
  congrArg ((inv a).app ⊤) (fibreTensorEquiv_one_tmul N (LaurentPolynomial ℂ) v)

end Assembly

section Off

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _)

instance isQuasicoherent_fibre : ((Scheme.Modules.pullback x).obj E).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _

/-- The fibre `E(x)` of `E` at the point `x`, a complex vector space. -/
noncomputable abbrev fibreAt (E : X.left.Modules) : Type :=
  fibreModule ((Scheme.Modules.pullback x).obj E)

/-- The restricted kernel on the chart `l`, mapped to the pull-back of the fibre `E(x)`. -/
noncomputable def lineTrivZero :
    lineKerZero φ q x hx ⟶
      (Scheme.Modules.pullback aff1Str).obj ((Scheme.Modules.pullback x).obj E) :=
  (Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamily φ q)) ≫
    (linePullbackIso x hx E).hom

/-- The restricted kernel on the chart `l'`, mapped to the pull-back of the fibre `E(x)`. -/
noncomputable def lineTrivInf :
    lineKerInf φ q x hx ⟶
      (Scheme.Modules.pullback aff1Str).obj ((Scheme.Modules.pullback x).obj E) :=
  (Scheme.Modules.pullback (lineAt x hx)).map (kernel.ι (pencilFamilyInfty φ q)) ≫
    (linePullbackIso x hx E).hom

/-- The restricted kernel on the overlap, mapped to the pull-back of the fibre `E(x)`. -/
noncomputable def overlapTrivZero :
    (Scheme.Modules.pullback specZero).obj (lineKerZero φ q x hx) ⟶
      (Scheme.Modules.pullback gmStr).obj ((Scheme.Modules.pullback x).obj E) :=
  (Scheme.Modules.pullback specZero).map (lineTrivZero φ q x hx) ≫
    (comp2 specZero aff1Str chartZero_aff1Str ((Scheme.Modules.pullback x).obj E)).hom

/-- The same through the chart `l'`. -/
noncomputable def overlapTrivInf :
    (Scheme.Modules.pullback specInf).obj (lineKerInf φ q x hx) ⟶
      (Scheme.Modules.pullback gmStr).obj ((Scheme.Modules.pullback x).obj E) :=
  (Scheme.Modules.pullback specInf).map (lineTrivInf φ q x hx) ≫
    (comp2 specInf aff1Str chartInf_aff1Str ((Scheme.Modules.pullback x).obj E)).hom

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem overlapTrivZero_eq : overlapTrivZero φ q x hx =
    (Scheme.Modules.pullback specZero).map (lineTrivZero φ q x hx) ≫
      (comp2 specZero aff1Str chartZero_aff1Str ((Scheme.Modules.pullback x).obj E)).hom := rfl

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem overlapTrivInf_eq : overlapTrivInf φ q x hx =
    (Scheme.Modules.pullback specInf).map (lineTrivInf φ q x hx) ≫
      (comp2 specInf aff1Str chartInf_aff1Str ((Scheme.Modules.pullback x).obj E)).hom := rfl

theorem lineGlue_hom_overlapTrivZero (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (lineGlue φ q x hx hQ h h').hom ≫ overlapTrivZero φ q x hx = overlapTrivInf φ q x hx := by
  unfold overlapTrivZero overlapTrivInf lineTrivZero lineTrivInf
  exact lineGlue_hom_comp x hx φ q hQ h h'

/-- `lineGlue`, with the schemes written `𝔾_m` and `𝔸¹`. -/
noncomputable def lineGlueGm (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (Scheme.Modules.pullback specInf).obj (lineKerInf φ q x hx) ≅
      (Scheme.Modules.pullback specZero).obj (lineKerZero φ q x hx) :=
  lineGlue φ q x hx hQ h h'

theorem lineGlueGm_hom_overlapTrivZero (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (lineGlueGm φ q x hx hQ h h').hom ≫ overlapTrivZero φ q x hx =
      overlapTrivInf φ q x hx :=
  lineGlue_hom_overlapTrivZero φ q x hx hQ h h'

variable (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
  (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q))

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
include hxU hU in
theorem isIso_lineTrivZero : IsIso (lineTrivZero φ q x hx) := by
  have := isIso_pullback_lineAt_ι φ q x hx U hxU hU
  unfold lineTrivZero
  infer_instance

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
include hxU hU in
theorem isIso_lineTrivInf : IsIso (lineTrivInf φ q x hx) := by
  have := isIso_pullback_lineAt_ι q φ x hx U hxU hU
  unfold lineTrivInf
  infer_instance

omit [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent] in
theorem isIso_overlapTrivZero [IsIso (lineTrivZero φ q x hx)] :
    IsIso (overlapTrivZero φ q x hx) := by
  unfold overlapTrivZero
  infer_instance

theorem fibreGluing_res₀_apply (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) (y : Γ(lineKerZero φ q x hx, ⊤)) :
    (fibreGluing φ q x hx hQ h h').res₀ y = unitTop specZero (lineKerZero φ q x hx) y := rfl

theorem fibreGluing_res₁_apply (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) (y : Γ(lineKerInf φ q x hx, ⊤)) :
    (fibreGluing φ q x hx hQ h h').res₁ y =
      (lineGlueGm φ q x hx hQ h h').hom.app ⊤ (unitTop specInf (lineKerInf φ q x hx) y) := rfl

theorem overlapTrivZero_app_res₀ [IsIso (lineTrivZero φ q x hx)] (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (v : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    (overlapTrivZero φ q x hx).app ⊤ ((fibreGluing φ q x hx hQ h h').res₀
      ((inv (lineTrivZero φ q x hx)).app ⊤ (unitTop aff1Str _ v))) = unitTop gmStr _ v := by
  rw [fibreGluing_res₀_apply, overlapTrivZero_eq]
  exact overlap_app_unitTop specZero aff1Str chartZero_aff1Str _ (lineTrivZero φ q x hx) v

theorem overlapTrivZero_app_res₁ [IsIso (lineTrivInf φ q x hx)] (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (v : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    (overlapTrivZero φ q x hx).app ⊤ ((fibreGluing φ q x hx hQ h h').res₁
      ((inv (lineTrivInf φ q x hx)).app ⊤ (unitTop aff1Str _ v))) = unitTop gmStr _ v := by
  rw [fibreGluing_res₁_apply]
  rw [← comp_app_apply, lineGlueGm_hom_overlapTrivZero, overlapTrivInf_eq]
  exact overlap_app_unitTop specInf aff1Str chartInf_aff1Str _ (lineTrivInf φ q x hx) v

theorem overlapEquiv_res₀ [IsIso (lineTrivZero φ q x hx)] [IsIso (overlapTrivZero φ q x hx)]
    (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (v : fibreAt x E) :
    overlapEquiv _ (overlapTrivZero φ q x hx) (1 ⊗ₜ[ℂ] v) =
      (fibreGluing φ q x hx hQ h h').res₀
        (chartEquiv _ (lineTrivZero φ q x hx) (1 ⊗ₜ[ℂ] v)) := by
  rw [overlapEquiv_one_tmul, chartEquiv_one_tmul]
  exact inv_app_eq _ (overlapTrivZero_app_res₀ φ q x hx hQ h h' v)

theorem overlapEquiv_res₁ [IsIso (lineTrivInf φ q x hx)] [IsIso (overlapTrivZero φ q x hx)]
    (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (v : fibreAt x E) :
    overlapEquiv _ (overlapTrivZero φ q x hx) (1 ⊗ₜ[ℂ] v) =
      (fibreGluing φ q x hx hQ h h').res₁
        (chartEquiv _ (lineTrivInf φ q x hx) (1 ⊗ₜ[ℂ] v)) := by
  rw [overlapEquiv_one_tmul, chartEquiv_one_tmul]
  exact inv_app_eq _ (overlapTrivZero_app_res₁ φ q x hx hQ h h' v)

set_option maxRecDepth 4000 in
/-- The isomorphism of `constIsoFibreGluing`, from the three trivialisations. -/
noncomputable def constIsoOfIsIso [IsIso (lineTrivZero φ q x hx)] [IsIso (lineTrivInf φ q x hx)]
    [IsIso (overlapTrivZero φ q x hx)] (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    LineGluing.Iso (LineGluing.const ℂ (fibreAt x E)) (fibreGluing φ q x hx hQ h h') where
  e₀ := chartEquiv _ (lineTrivZero φ q x hx)
  e₁ := chartEquiv _ (lineTrivInf φ q x hx)
  e₀₁ := overlapEquiv _ (overlapTrivZero φ q x hx)
  comm₀ := comm_of_one_tmul (LineGluing.const ℂ (fibreAt x E)).res₀
    (chartEquiv _ (lineTrivZero φ q x hx)).toLinearMap (fibreGluing φ q x hx hQ h h').res₀
    (overlapEquiv _ (overlapTrivZero φ q x hx)).toLinearMap (fun v =>
      (congrArg (overlapEquiv _ (overlapTrivZero φ q x hx))
        (const_one_tmul₀ v)).trans (overlapEquiv_res₀ φ q x hx hQ h h' v))
  comm₁ := comm_of_one_tmul (LineGluing.const ℂ (fibreAt x E)).res₁
    (chartEquiv _ (lineTrivInf φ q x hx)).toLinearMap (fibreGluing φ q x hx hQ h h').res₁
    (overlapEquiv _ (overlapTrivZero φ q x hx)).toLinearMap (fun v =>
      (congrArg (overlapEquiv _ (overlapTrivZero φ q x hx))
        (const_one_tmul₁ v)).trans (overlapEquiv_res₁ φ q x hx hQ h h' v))

/-- **Off the curve the restriction to the line is constant**: `F|_{x × ℙ¹} ≅ E(x) ⊗ 𝒪`. -/
noncomputable def constIsoFibreGluing (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    LineGluing.Iso (LineGluing.const ℂ (fibreAt x E)) (fibreGluing φ q x hx hQ h h') :=
  haveI := isIso_lineTrivZero φ q x hx U hxU hU
  haveI := isIso_lineTrivInf φ q x hx U hxU hU
  haveI := isIso_overlapTrivZero φ q x hx
  constIsoOfIsIso φ q x hx hQ h h'

include hxU hU in
theorem fibreGluing_isLocalizing (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) : (fibreGluing φ q x hx hQ h h').IsLocalizing :=
  LineGluing.IsLocalizing.of_iso (constIsoFibreGluing φ q x hx U hxU hU hQ h h')
    LineGluing.const_isLocalizing

include hxU hU in
/-- **`h⁰(F|_{x × ℙ¹}(d)) = 0` for `d < 0`, off the curve.** -/
theorem finrank_sections_fibreGluing_twist_of_neg (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) {d : ℤ} (hd : d < 0) :
    finrank ℂ ((fibreGluing φ q x hx hQ h h').twist d).sections = 0 := by
  rw [← ((constIsoFibreGluing φ q x hx U hxU hU hQ h h').twist d).sections.finrank_eq]
  exact LineGluing.finrank_sections_const_twist_of_neg hd

include hxU hU in
theorem finrank_sections_fibreGluing_twist (hQ : Q.IsFiniteType)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (hV : finrank ℂ (fibreAt x E) = 2) (d : ℤ) :
    finrank ℂ ((fibreGluing φ q x hx hQ h h').twist d).sections = 2 * (d + 1).toNat :=
  LineGluing.finrank_sections_twist_of_iso_const
    (constIsoFibreGluing φ q x hx U hxU hU hQ h h') hV d

omit [LocallyOfFiniteType X.hom] [Q.IsQuasicoherent] in
include hxU hU in
theorem free_lineKerZero : Module.Free (Polynomial ℂ) Γ(lineKerZero φ q x hx, ⊤) :=
  haveI := isIso_lineTrivZero φ q x hx U hxU hU
  Module.Free.of_equiv (chartEquiv _ (lineTrivZero φ q x hx))

omit [LocallyOfFiniteType X.hom] [Q.IsQuasicoherent] in
include hxU hU in
theorem free_lineKerInf : Module.Free (Polynomial ℂ) Γ(lineKerInf φ q x hx, ⊤) :=
  haveI := isIso_lineTrivInf φ q x hx U hxU hU
  Module.Free.of_equiv (chartEquiv _ (lineTrivInf φ q x hx))

omit [LocallyOfFiniteType X.hom] [Q.IsQuasicoherent] in
include hxU hU in
theorem finrank_lineKerZero :
    finrank (Polynomial ℂ) Γ(lineKerZero φ q x hx, ⊤) = finrank ℂ (fibreAt x E) := by
  have := isIso_lineTrivZero φ q x hx U hxU hU
  rw [← (chartEquiv _ (lineTrivZero φ q x hx)).finrank_eq, Module.finrank_baseChange]

omit [LocallyOfFiniteType X.hom] [Q.IsQuasicoherent] in
include hxU hU in
theorem finrank_lineKerInf :
    finrank (Polynomial ℂ) Γ(lineKerInf φ q x hx, ⊤) = finrank ℂ (fibreAt x E) := by
  have := isIso_lineTrivInf φ q x hx U hxU hU
  rw [← (chartEquiv _ (lineTrivInf φ q x hx)).finrank_eq, Module.finrank_baseChange]

end Off

end FibreLine

end AbelianPetri.Spectral
