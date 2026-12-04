/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Vanishing

/-!
# A non-reduced stalk of `K(L)` gives a first-order point

If the stalk of `R²pr₁_*M` at `a ∈ K(L)` is not killed by the maximal ideal, the Artinian stalk maps
onto `ℂ[ε]` killing the annihilator (`exists_dualHom`, Nakayama), which gives a non-constant
`ℂ[ε]`-point `b` of `X` through `a` (`dualPt`) along which `Γ(b^*R²)` has length 2
(`length_pullback_dual`, Stacks 0098). Hence `OpenDualPointOfNonReduced`, and with
`KLReduced.lean` the reducedness of `K(L)`. The main theorem is stated at the end on the one open
point left.

## The algebra
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.KL.Reduced

open InfBN

section Algebra

open IsLocalRing

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra ℂ A]

omit [Algebra ℂ A] in
/-- Nakayama: `𝔪 ⊄ I` forces `𝔪 ⊄ 𝔪² ⊔ I`. -/
theorem not_le_sq_sup (I : Ideal A) (hI : ¬ maximalIdeal A ≤ I) :
    ¬ maximalIdeal A ≤ maximalIdeal A ^ 2 ⊔ I := by
  intro h
  apply hI
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A) hfg
    (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) ?_
  rw [smul_eq_mul, ← pow_two, sup_comm]
  exact h

variable (hbij : Function.Bijective (algebraMap ℂ (ResidueField A)))

/-- The residue map `A → κ ≅ ℂ`. -/
noncomputable def resC : A →ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ (ResidueField A)) hbij).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom ℂ A (ResidueField A))

omit [IsNoetherianRing A] in
theorem algebraMap_resC (r : A) :
    algebraMap ℂ (ResidueField A) (resC hbij r) = residue A r := by
  have h := (AlgEquiv.ofBijective (Algebra.ofId ℂ (ResidueField A)) hbij).apply_symm_apply
    (residue A r)
  exact h

omit [IsNoetherianRing A] in
theorem sub_resC_mem (r : A) : r - algebraMap ℂ A (resC hbij r) ∈ maximalIdeal A := by
  rw [← residue_eq_zero_iff, map_sub]
  have h : residue A (algebraMap ℂ A (resC hbij r)) = algebraMap ℂ (ResidueField A)
      (resC hbij r) := by
    rw [IsScalarTower.algebraMap_apply ℂ A (ResidueField A), IsLocalRing.ResidueField.algebraMap_eq]
  rw [h, algebraMap_resC, sub_self]

omit [IsNoetherianRing A] in
theorem resC_algebraMap (c : ℂ) : resC hbij (algebraMap ℂ A c) = c := AlgHom.commutes _ c

omit [IsNoetherianRing A] in
theorem resC_eq_zero {m : A} (hm : m ∈ maximalIdeal A) : resC hbij m = 0 := by
  apply hbij.1
  rw [algebraMap_resC, map_zero, residue_eq_zero_iff]
  exact hm

variable (φ : A →ₗ[ℂ] ℂ)

/-- `r ↦ (r̄, φ(r − r̄))`. -/
noncomputable def dualFun (r : A) : DualNumber ℂ :=
  TrivSqZeroExt.inl (resC hbij r) + TrivSqZeroExt.inr (φ (r - algebraMap ℂ A (resC hbij r)))

omit [IsNoetherianRing A] in
theorem dualFun_fst (r : A) : (dualFun hbij φ r).fst = resC hbij r := by simp [dualFun]
omit [IsNoetherianRing A] in
theorem dualFun_snd (r : A) :
    (dualFun hbij φ r).snd = φ (r - algebraMap ℂ A (resC hbij r)) := by simp [dualFun]

/-- **The `ℂ`-algebra map `A → ℂ[ε]`** from a functional killing `𝔪²`. -/
noncomputable def dualHom (hφ : ∀ x ∈ maximalIdeal A ^ 2, φ x = 0) : A →ₐ[ℂ] DualNumber ℂ :=
  AlgHom.ofLinearMap
    { toFun := dualFun hbij φ
      map_add' := fun r s => by
        ext
        · simp only [TrivSqZeroExt.fst_add, dualFun_fst, map_add]
        · simp only [TrivSqZeroExt.snd_add, dualFun_snd, map_add]
          rw [← map_add φ]
          congr 1
          ring
      map_smul' := fun c r => by
        ext
        · simp only [TrivSqZeroExt.fst_smul, dualFun_fst, map_smul, RingHom.id_apply, smul_eq_mul]
        · simp only [TrivSqZeroExt.snd_smul, dualFun_snd, RingHom.id_apply]
          rw [map_smul (resC hbij), ← map_smul φ, smul_sub]
          congr 1
          rw [smul_eq_mul, map_mul, Algebra.smul_def c (algebraMap ℂ A (resC hbij r))] }
    (by
      ext <;> simp only [LinearMap.coe_mk, AddHom.coe_mk, dualFun_fst, dualFun_snd, map_one,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, sub_self, map_zero])
    (fun r s => by
      have hr := sub_resC_mem hbij r
      have hs := sub_resC_mem hbij s
      set c := algebraMap ℂ A (resC hbij r)
      set d := algebraMap ℂ A (resC hbij s)
      have key : r * s - algebraMap ℂ A (resC hbij (r * s)) =
          (r - c) * (s - d) + resC hbij r • (s - d) + resC hbij s • (r - c) := by
        rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]; ring
      have h2 : φ ((r - c) * (s - d)) = 0 := hφ _ (by rw [pow_two]; exact Ideal.mul_mem_mul hr hs)
      ext
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, dualFun_fst, TrivSqZeroExt.fst_mul, map_mul]
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, dualFun_snd, dualFun_fst,
          TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        rw [key, map_add, map_add, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring)

omit [IsNoetherianRing A] in
theorem bij_of_res (hres : ∀ r : A, ∃ c : ℂ, r - algebraMap ℂ A c ∈ maximalIdeal A) :
    Function.Bijective (algebraMap ℂ (ResidueField A)) := by
  refine ⟨(algebraMap ℂ (ResidueField A)).injective, fun y => ?_⟩
  obtain ⟨r, rfl⟩ := residue_surjective y
  obtain ⟨c, hc⟩ := hres r
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ A (ResidueField A), IsLocalRing.ResidueField.algebraMap_eq]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem hc

/-- **Step 1, algebra**: if `𝔪 ⊄ I`, some surjective `ℂ`-algebra map `A → ℂ[ε]` kills `I`. -/
theorem exists_dualHom (hres : ∀ r : A, ∃ c : ℂ, r - algebraMap ℂ A c ∈ maximalIdeal A)
    (I : Ideal A) (hI : ¬ maximalIdeal A ≤ I) :
    ∃ ψ : A →ₐ[ℂ] DualNumber ℂ, Function.Surjective ψ ∧ ∀ i ∈ I, ψ i = 0 := by
  have hbij := bij_of_res hres
  obtain ⟨m, hm, hmN⟩ := Set.not_subset.1 (not_le_sq_sup I hI)
  let N : Submodule ℂ A := (maximalIdeal A ^ 2 ⊔ I).restrictScalars ℂ
  have hq : (N.mkQ m) ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hmN
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ (A ⧸ N), f (N.mkQ m) ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hq ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
  let φ : A →ₗ[ℂ] ℂ := f ∘ₗ N.mkQ
  have hφN : ∀ x ∈ maximalIdeal A ^ 2 ⊔ I, φ x = 0 := fun x hx => by
    change f (N.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 hx, map_zero]
  have hφ : ∀ x ∈ maximalIdeal A ^ 2, φ x = 0 := fun x hx => hφN x (Ideal.mem_sup_left hx)
  have hIm : I ≤ maximalIdeal A := le_maximalIdeal (fun h => hI (h ▸ le_top))
  refine ⟨dualHom hbij φ hφ, ?_, fun i hi => ?_⟩
  · intro z
    have hm0 : resC hbij m = 0 := resC_eq_zero hbij hm
    refine ⟨algebraMap ℂ A z.fst + (z.snd / φ m) • m, ?_⟩
    have hφm : φ m ≠ 0 := hf
    ext
    · change (dualFun hbij φ _).fst = _
      rw [dualFun_fst, map_add, map_smul, hm0, smul_zero, add_zero, resC_algebraMap]
    · change (dualFun hbij φ _).snd = _
      rw [dualFun_snd, map_add, map_smul, hm0, smul_zero, add_zero, resC_algebraMap,
        add_sub_cancel_left, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφm]
  · have hi0 : resC hbij i = 0 := resC_eq_zero hbij (hIm hi)
    ext
    · change (dualFun hbij φ i).fst = 0
      rw [dualFun_fst, hi0]
    · change (dualFun hbij φ i).snd = 0
      rw [dualFun_snd, hi0, map_zero, sub_zero]
      exact hφN i (Ideal.mem_sup_right hi)

end Algebra

section Step1

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
set_option linter.unusedVariables false in

/-- **Named (narrow), step 1 geometry: a surjection of the stalk onto `ℂ[ε]` is a point.** For
`a ∈ K(L)` and a surjective `ℂ`-algebra map `ψ : 𝒪_{X,a} → ℂ[ε]` killing the annihilator of the
stalk `R_a` of `R² pr₁_* M`, `b = Spec ψ ≫ (Spec 𝒪_{X,a} → X)` is a non-constant `ℂ[ε]`-point
through `a` with `Γ(b^* R²)` of length `2`. True: `b` is over `ℂ` because `ψ` is a `ℂ`-algebra
map, its closed point is `a` (the only `ℂ`-point at `a`), it is not constant since `ψ` is onto
`ℂ[ε]`, and `Γ(b^* R²) = R_a ⊗ ℂ[ε] = ℂ[ε]` since `R_a ≅ 𝒪_a/Ann` is cyclic (fibre of dimension
one, `mumfordRTwoFiberCyclic`, and Nakayama). -/
def StalkDualPoint : Prop :=
  ∀ a ∈ kernelSet X L, ∀ p : (𝟙_ (Over (Spec (.of ℂ)))).left,
    ∀ ψ : X.left.presheaf.stalk (a.left p) →+* DualNumber ℂ, Function.Surjective ψ →
    (∀ c : ℂ, ψ (X.left.presheaf.Γgerm (a.left p) (scal X c)) = algebraMap ℂ _ c) →
    (∀ r, (∀ f : (Scheme.Modules.presheaf (R2 X L)).stalk (a.left p), r • f = 0) → ψ r = 0) →
    ∃ (b : Spec (.of (DualNumber ℂ)) ⟶ X.left) (hb : b ≫ X.hom = dualStructure),
      dualClosedPoint ≫ b = a.left ∧ b ≠ dualStructure ≫ a.left ∧
      Module.length Γ(Spec (.of (DualNumber ℂ)), ⊤)
        Γ((Scheme.Modules.pullback b).obj (R2 X L), ⊤) = 2

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **Step 1 from its geometric half**: the algebra (`exists_dualHom`, Nakayama on `𝔪`) is
proved. -/
theorem dualPointOfNonReduced_of (hsub : MumfordRTwoSuppSub X L) (hpt : StalkDualPoint X L) :
    DualPointOfNonReduced X L := by
  intro hn
  simp only [MumfordRTwoStalkReduced, not_forall] at hn
  obtain ⟨x, hx, r, hr, f, hf⟩ := hn
  obtain ⟨a, ha, p, rfl⟩ := hsub x hx
  let : Algebra ℂ (X.left.presheaf.stalk (a.left p)) :=
    ((X.left.presheaf.Γgerm (a.left p)).hom.comp (scal X)).toAlgebra
  have : IsLocallyNoetherian X.left := inferInstance
  let I := Module.annihilator (X.left.presheaf.stalk (a.left p))
    ((Scheme.Modules.presheaf (R2 X L)).stalk (a.left p))
  have hI : ¬ IsLocalRing.maximalIdeal _ ≤ I := fun h => hf (Module.mem_annihilator.1 (h hr) f)
  obtain ⟨ψ, hψs, hψI⟩ := exists_dualHom (fun r => exists_sub_mem_maximalIdeal X a p r) I hI
  exact ⟨a, ha, hpt a ha p ψ.toRingHom hψs (fun c => ψ.commutes c)
    (fun r hr => hψI r (Module.mem_annihilator.2 hr))⟩

end Step1

end AbelianPetri.KL.Reduced

/-! ## The first-order point -/

namespace AbelianPetri.KL.Reduced

open InfBN IsLocalRing TensorProduct

section DualNumbers

/-- `ℂ[ε]` has length `2` over itself. -/
theorem length_dualNumber : Module.length (DualNumber ℂ) (DualNumber ℂ) = 2 := by
  let J : Submodule (DualNumber ℂ) (DualNumber ℂ) := Ideal.span {DualNumber.eps}
  have hmax : (Ideal.span {DualNumber.eps} : Ideal (DualNumber ℂ)).IsMaximal :=
    DualNumber.isMaximal_span_singleton_eps
  have h1 : IsSimpleModule (DualNumber ℂ) ((DualNumber ℂ) ⧸ J) :=
    isSimpleModule_iff_isCoatom.2 hmax.out
  have h2 : IsSimpleModule (DualNumber ℂ) J := by
    refine isSimpleModule_iff_isAtom.2 ⟨fun h => ?_, fun b hb => ?_⟩
    · have hε : (DualNumber.eps : DualNumber ℂ) ∈ J := Ideal.subset_span rfl
      rw [h] at hε
      have h0 : (DualNumber.eps : DualNumber ℂ) = 0 := hε
      have := congrArg TrivSqZeroExt.snd h0
      simp at this
    · rcases DualNumber.ideal_trichotomy b with h | h | h
      · exact h
      · exact absurd h hb.ne
      · rw [h] at hb
        exact absurd hb not_top_lt
  have hex : Function.Exact (Submodule.subtype J) (Submodule.mkQ J) := fun y => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2⟩
  have hlen : Module.length (DualNumber ℂ) (DualNumber ℂ) =
      Module.length (DualNumber ℂ) J + Module.length (DualNumber ℂ) ((DualNumber ℂ) ⧸ J) :=
    Module.length_eq_add_of_exact (Submodule.subtype J) (Submodule.mkQ J)
      (Submodule.injective_subtype J) (Submodule.mkQ_surjective J) hex
  rw [hlen, Module.length_eq_one_iff.2 h1, Module.length_eq_one_iff.2 h2]
  rfl

/-- `Spec ℂ[ε]` is a point. -/
theorem eq_closedPoint_dual (z : PrimeSpectrum (DualNumber ℂ)) :
    z = closedPoint (DualNumber ℂ) := by
  apply PrimeSpectrum.ext
  have hε : (DualNumber.eps : DualNumber ℂ) ∈ z.asIdeal := by
    have : (DualNumber.eps : DualNumber ℂ) * DualNumber.eps ∈ z.asIdeal := by
      rw [DualNumber.eps_mul_eps]; exact zero_mem _
    exact (z.isPrime.mem_or_mem this).elim id id
  have hle : maximalIdeal (DualNumber ℂ) ≤ z.asIdeal := by
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps]
    exact (Ideal.span_singleton_le_iff_mem _).2 hε
  exact ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le z.isPrime.ne_top hle).symm

end DualNumbers

section General

/-- Restriction along an inclusion of an open in itself. -/
theorem map_homOfLE_self {Y : Scheme.{0}} (U : Y.Opens) (h : U ≤ U) (s : Γ(Y, U)) :
    Y.presheaf.map (homOfLE h).op s = s := by
  have h1 : (homOfLE h).op = 𝟙 _ := rfl
  rw [h1, Y.presheaf.map_id]
  rfl

/-- Annihilators of stalks, transported along an equality of points. -/
theorem smul_stalkCongr_eq_zero {Y : Scheme.{0}} (G : Y.Modules) {y x : Y} (h : y = x)
    (r : Y.presheaf.stalk y)
    (hr : ∀ f : (Scheme.Modules.presheaf G).stalk y, r • f = 0)
    (f : (Scheme.Modules.presheaf G).stalk x) :
    (Y.presheaf.stalkCongr (Inseparable.of_eq h)).hom r • f = 0 := by
  subst h
  have e : (Y.presheaf.stalkCongr (Inseparable.of_eq (rfl : y = y))).hom = 𝟙 _ := by
    rw [TopCat.Presheaf.stalkCongr_hom]
    exact TopCat.Presheaf.stalkSpecializes_refl _ _
  rw [e]
  exact hr f

/-- Nakayama: a finite module over a local ring whose fibre is spanned by `e` is spanned by `e`. -/
theorem cyclic_of_fibre {A M : Type} [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] (e : M)
    (he : ∀ f : M, ∃ r : A, f - r • e ∈ maximalIdeal A • (⊤ : Submodule A M)) :
    ∀ f : M, ∃ r : A, f = r • e := by
  have hle : (⊤ : Submodule A M) ≤ Submodule.span A {e} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A) Module.Finite.fg_top
      (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) ?_
    intro f _
    obtain ⟨r, hr⟩ := he f
    have : f = r • e + (f - r • e) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)) hr
  intro f
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hle (Submodule.mem_top : f ∈ ⊤))
  exact ⟨r, hr.symm⟩

/-- **`Γ(b^* G)` has length `2`** for a `ℂ[ε]`-point `b` at which the stalk of `G` is cyclic and
`𝒪 → ℂ[ε]` is onto and kills the annihilator of the stalk (Stacks 0098: the stalk of `b^* G` at
the closed point is `ℂ[ε] ⊗ G_y = ℂ[ε] ⊗ 𝒪_y / Ann = ℂ[ε]`). -/
theorem length_pullback_dual {Y : Scheme.{0}} (b : Spec (.of (DualNumber ℂ)) ⟶ Y) (G : Y.Modules)
    (hs : Function.Surjective (Scheme.stalkClosedPointTo b).hom)
    (e : (Scheme.Modules.presheaf G).stalk (b (closedPoint (CommRingCat.of (DualNumber ℂ)))))
    (he : ∀ f : (Scheme.Modules.presheaf G).stalk (b (closedPoint (CommRingCat.of (DualNumber ℂ)))),
      ∃ r : Y.presheaf.stalk (b (closedPoint (CommRingCat.of (DualNumber ℂ)))), f = r • e)
    (hann : ∀ r : Y.presheaf.stalk (b (closedPoint (CommRingCat.of (DualNumber ℂ)))),
      (∀ f : (Scheme.Modules.presheaf G).stalk (b (closedPoint (CommRingCat.of (DualNumber ℂ)))),
        r • f = 0) → (Scheme.stalkClosedPointTo b).hom r = 0) :
    Module.length Γ(Spec (.of (DualNumber ℂ)), ⊤) Γ((Scheme.Modules.pullback b).obj G, ⊤) = 2 := by
  let S : Scheme.{0} := Spec (CommRingCat.of (DualNumber ℂ))
  let q : S := closedPoint (CommRingCat.of (DualNumber ℂ))
  let N := (Scheme.Modules.pullback b).obj G
  let A := Y.presheaf.stalk (b q)
  let R := S.presheaf.stalk q
  let M := (Scheme.Modules.presheaf G).stalk (b q)
  let jso := stalkClosedPointIso (CommRingCat.of (DualNumber ℂ))
  let alg : Algebra A R := (b.stalkMap q).hom.toAlgebra
  have hji : Function.Injective jso.hom.hom := (ConcreteCategory.bijective_of_isIso jso.hom).1
  have hψ : ∀ r : A, (Scheme.stalkClosedPointTo b).hom r = jso.hom.hom (algebraMap A R r) :=
    fun r => rfl
  have hAR : Function.Surjective (algebraMap A R) := by
    intro s
    obtain ⟨r, hr⟩ := hs (jso.hom.hom s)
    exact ⟨r, hji ((hψ r).symm.trans hr)⟩
  -- the stalk of the pullback
  let E1 := Scheme.Modules.pullbackStalkEquiv b G q
  -- global sections are the stalk at the closed point
  let algΓ : Algebra Γ(S, ⊤) R := (S.presheaf.Γgerm q).hom.toAlgebra
  let modΓ : Module Γ(S, ⊤) ((Scheme.Modules.presheaf N).stalk q) :=
    Module.compHom _ (S.presheaf.Γgerm q).hom
  have : IsScalarTower Γ(S, ⊤) R ((Scheme.Modules.presheaf N).stalk q) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have htop : ∀ U : S.Opens, q ∈ U → U = ⊤ := fun U hU => IsLocalRing.closed_point_mem_iff.1 hU
  have hΓR : Function.Surjective (algebraMap Γ(S, ⊤) R) := by
    intro s
    obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ s
    obtain rfl : U = ⊤ := htop U hU
    exact ⟨t, rfl⟩
  let gm : Γ(N, ⊤) →ₗ[Γ(S, ⊤)] (Scheme.Modules.presheaf N).stalk q :=
    { toFun := fun s => (Scheme.Modules.presheaf N).germ ⊤ q trivial s
      map_add' := fun s t => map_add _ s t
      map_smul' := fun c s => PresheafOfModules.germ_smul N.val q ⊤ trivial c s }
  have hγ : Function.Surjective gm := by
    intro n
    obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ n
    obtain rfl : U = ⊤ := htop U hU
    exact ⟨t, rfl⟩
  have hγi : Function.Injective gm := by
    intro s t hst
    obtain ⟨W, hW, iU, iV, e⟩ :=
      TopCat.Presheaf.germ_eq (Scheme.Modules.presheaf N) (U := ⊤) (V := ⊤) q trivial trivial s t
          hst
    obtain rfl : W = ⊤ := htop W hW
    have h1 : iU = 𝟙 _ := Subsingleton.elim _ _
    have h2 : iV = 𝟙 _ := Subsingleton.elim _ _
    rw [h1, h2] at e
    simpa using e
  -- the cyclic module
  let g : A →ₗ[A] M := LinearMap.toSpanSingleton A M e
  have hg : Function.Surjective g := fun f => by
    obtain ⟨r, hr⟩ := he f
    exact ⟨r, hr.symm⟩
  let I : Ideal A := LinearMap.ker g
  let eM : (A ⧸ I) ≃ₗ[A] M := g.quotKerEquivOfSurjective hg
  have hbot : I • (⊤ : Submodule A R) = ⊥ := by
    refine le_bot_iff.1 (Submodule.smul_le.2 fun r hr s _ => ?_)
    have hre : r • e = 0 := hr
    have hr0 : (Scheme.stalkClosedPointTo b).hom r = 0 := hann r fun f => by
      obtain ⟨r', rfl⟩ := he f
      rw [smul_comm, hre, smul_zero]
    have h0 : algebraMap A R r = 0 := hji (by rw [← hψ, hr0, map_zero])
    rw [Submodule.mem_bot, Algebra.smul_def, h0, zero_mul]
  let algD : Algebra A (DualNumber ℂ) := (Scheme.stalkClosedPointTo b).hom.toAlgebra
  let eR : R ≃ₗ[A] DualNumber ℂ :=
    LinearEquiv.ofBijective
      { toFun := fun s => jso.hom.hom s
        map_add' := fun s t => map_add _ s t
        map_smul' := fun r s => by
          change jso.hom.hom (algebraMap A R r * s) =
            (Scheme.stalkClosedPointTo b).hom r * jso.hom.hom s
          rw [map_mul, hψ] }
      (ConcreteCategory.bijective_of_isIso jso.hom)
  calc Module.length Γ(S, ⊤) Γ(N, ⊤)
      = Module.length Γ(S, ⊤) ((Scheme.Modules.presheaf N).stalk q) :=
        (LinearEquiv.ofBijective gm ⟨hγi, hγ⟩).length_eq
    _ = Module.length R ((Scheme.Modules.presheaf N).stalk q) :=
        Module.length_eq_of_surjective hΓR
    _ = Module.length R (R ⊗[A] M) := E1.length_eq
    _ = Module.length A (R ⊗[A] M) := (Module.length_eq_of_surjective hAR).symm
    _ = Module.length A (R ⊗[A] (A ⧸ I)) := (LinearEquiv.lTensor R eM.symm).length_eq
    _ = Module.length A (R ⧸ (I • (⊤ : Submodule A R))) :=
        (TensorProduct.tensorQuotEquivQuotSMul R I).length_eq
    _ = Module.length A R := (Submodule.quotEquivOfEqBot _ hbot).length_eq
    _ = Module.length A (DualNumber ℂ) := eR.length_eq
    _ = Module.length (DualNumber ℂ) (DualNumber ℂ) := Module.length_eq_of_surjective hs
    _ = 2 := length_dualNumber

end General

section Point

variable (X : Over (Spec (.of ℂ)))

/-- The `ℂ[ε]`-point of a ring map out of a stalk. -/
noncomputable abbrev dualPt (x : X.left) (ψ : X.left.presheaf.stalk x →+* DualNumber ℂ) :
    Spec (.of (DualNumber ℂ)) ⟶ X.left :=
  Spec.map (CommRingCat.ofHom ψ) ≫ X.left.fromSpecStalk x

/-- It is over `ℂ` when `ψ` is a `ℂ`-algebra map. -/
theorem dualPt_hom (x : X.left) (ψ : X.left.presheaf.stalk x →+* DualNumber ℂ)
    (hψ : ∀ c : ℂ, ψ (X.left.presheaf.Γgerm x (scal X c)) = algebraMap ℂ _ c) :
    dualPt X x ψ ≫ X.hom = dualStructure := by
  apply ext_of_isAffine
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, t = (Scheme.ΓSpecIso (.of ℂ)).inv c :=
    ⟨(Scheme.ΓSpecIso (.of ℂ)).hom t, ((Scheme.ΓSpecIso (.of ℂ)).hom_inv_id_apply t).symm⟩
  have hR : dualStructure.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) =
      (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv (algebraMap ℂ (DualNumber ℂ) c) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))) c).symm
  have hψ' : ∀ z : X.left.presheaf.stalk x, (Spec.map (CommRingCat.ofHom ψ)).appTop
      ((Scheme.ΓSpecIso (X.left.presheaf.stalk x)).inv z) =
      (Scheme.ΓSpecIso (.of (DualNumber ℂ))).inv (ψ z) := fun z =>
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)) z).symm
  have hF : ∀ s : Γ(X.left, ⊤), (X.left.fromSpecStalk x).appTop s =
      (Scheme.ΓSpecIso _).inv (X.left.presheaf.Γgerm x s) := fun s => by
    rw [Scheme.fromSpecStalk_appTop]
    exact map_homOfLE_self (Y := Spec (X.left.presheaf.stalk x)) ⊤ le_rfl
      ((Scheme.ΓSpecIso _).inv (X.left.presheaf.Γgerm x s))
  have hX : X.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) = scal X c :=
    (map_homOfLE_self _ _ _).symm
  refine Eq.trans ?_ hR.symm
  change (Spec.map (CommRingCat.ofHom ψ)).appTop ((X.left.fromSpecStalk x).appTop
    (X.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c))) = _
  rw [hX, hF]
  exact (hψ' _).trans (congrArg _ (hψ c))

/-- Its closed point is `x`. -/
theorem dualPt_closedPoint (x : X.left) (ψ : X.left.presheaf.stalk x →+* DualNumber ℂ)
    (hs : Function.Surjective ψ) (z : Spec (.of (DualNumber ℂ))) : dualPt X x ψ z = x := by
  have : IsLocalHom ψ := IsLocalHom.of_surjective ψ hs
  have h1 : z = closedPoint (DualNumber ℂ) := eq_closedPoint_dual z
  have h2 : Spec.map (CommRingCat.ofHom ψ) (closedPoint (DualNumber ℂ)) =
      closedPoint (X.left.presheaf.stalk x) := IsLocalRing.comap_closedPoint ψ
  rw [h1]
  change X.left.fromSpecStalk x (Spec.map (CommRingCat.ofHom ψ) (closedPoint (DualNumber ℂ))) = x
  rw [h2]
  exact Scheme.fromSpecStalk_closedPoint

/-- It is not constant when `ψ` is onto. -/
theorem dualPt_ne (x : X.left) (ψ : X.left.presheaf.stalk x →+* DualNumber ℂ)
    (hs : Function.Surjective ψ) (g : Spec (.of ℂ) ⟶ X.left)
    (hg : dualClosedPoint ≫ dualPt X x ψ = g) : dualPt X x ψ ≠ dualStructure ≫ g := by
  intro heq
  have h1 : Spec.map (CommRingCat.ofHom ψ) ≫ X.left.fromSpecStalk x =
      (dualStructure ≫ dualClosedPoint ≫ Spec.map (CommRingCat.ofHom ψ)) ≫
        X.left.fromSpecStalk x := by
    rw [Category.assoc, Category.assoc]
    exact heq.trans (congrArg (fun t => dualStructure ≫ t) hg.symm)
  have h2 := (cancel_mono (X.left.fromSpecStalk x)).1 h1
  rw [← Spec.map_comp, ← Spec.map_comp] at h2
  have h3 := congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  obtain ⟨r, hr⟩ := hs DualNumber.eps
  have h4 := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h3 r)
  change (ψ r).snd = (algebraMap ℂ (DualNumber ℂ) ((ψ r).fst)).snd at h4
  rw [hr] at h4
  simp at h4

end Point

section Step1

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)

include hdim hamp in
/-- **The geometric half of step 1.** -/
theorem stalkDualPoint (hsub : MumfordRTwoSuppSub X L) : StalkDualPoint X L := by
  intro a ha p ψ hs hc hann
  let b := dualPt X (a.left p) ψ
  have hb : b ≫ X.hom = dualStructure := dualPt_hom X _ ψ hc
  have hba : dualClosedPoint ≫ b = a.left := by
    let a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X := Over.homMk (dualClosedPoint ≫ b) (by
      rw [Category.assoc, hb, dualClosedPoint_comp_dualStructure']
      rfl)
    have h := eq_of_apply_eq X a' a p p (dualPt_closedPoint X _ ψ hs _)
    exact congrArg CommaMorphism.left h
  refine ⟨b, hb, hba, dualPt_ne X _ ψ hs _ hba, ?_⟩
  -- the point of `b` and its stalk map
  have hloc : IsLocalHom (CommRingCat.ofHom ψ).hom := IsLocalHom.of_surjective ψ hs
  have hE : (SpecToEquivOfLocalRing X.left (CommRingCat.of (DualNumber ℂ))) b =
      ⟨a.left p, ⟨CommRingCat.ofHom ψ, hloc⟩⟩ :=
    (SpecToEquivOfLocalRing X.left (CommRingCat.of (DualNumber ℂ))).apply_symm_apply
      ⟨a.left p, ⟨CommRingCat.ofHom ψ, hloc⟩⟩
  obtain ⟨h₁, h₂⟩ := SpecToEquivOfLocalRing_eq_iff.1 hE
  have h₁' : b (closedPoint (CommRingCat.of (DualNumber ℂ))) = a.left p := h₁
  have h₂' : ∀ r, (Scheme.stalkClosedPointTo b).hom r =
      ψ ((X.left.presheaf.stalkCongr (Inseparable.of_eq h₁')).hom r) := fun r =>
    congrArg (fun φ => φ.hom r) h₂
  have hsurj : Function.Surjective (Scheme.stalkClosedPointTo b).hom := by
    intro d
    obtain ⟨r, rfl⟩ := hs d
    obtain ⟨r', rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (X.left.presheaf.stalkCongr (Inseparable.of_eq h₁')).hom).2 r
    exact ⟨r', h₂' r'⟩
  have hy : b (closedPoint (CommRingCat.of (DualNumber ℂ))) ∈
      _root_.SheafOfModules.supp (R2 X L) := by
    rw [h₁']
    exact mumfordRTwoSuppSuper X L hdim hamp a ha p
  obtain ⟨e, he⟩ := mumfordRTwoFiberCyclic X L hdim hamp hsub _ hy
  have : Module.Finite (X.left.presheaf.stalk (b (closedPoint (CommRingCat.of (DualNumber ℂ)))))
      ((Scheme.Modules.presheaf (R2 X L)).stalk
        (b (closedPoint (CommRingCat.of (DualNumber ℂ))))) := by
    have : (R2 X L).IsCoherent := isCoherent_RPush_mumford X L 2
    have : (R2 X L).IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
    exact Stacks.StalkFiniteType.finite_stalk (R2 X L) _
  refine length_pullback_dual b (R2 X L) hsurj e (cyclic_of_fibre e he) fun r hr => ?_
  rw [h₂']
  exact hann _ (smul_stalkCongr_eq_zero (R2 X L) h₁' r hr)

end Step1

end AbelianPetri.KL.Reduced

namespace AbelianPetri

open KL KL.Reduced

/-- **Step 1 holds on every setting.** -/
theorem openDualPointOfNonReduced : OpenDualPointOfNonReduced := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  have hs : KL.MumfordRTwoSuppDim X L :=
    openKLRqSuppFinite_of openKLMumfordBaseChange openKLFinite X hdim L hamp n hn hh0 hNS 2
  have hsub : MumfordRTwoSuppSub X L := KLBaseChange.mumfordRTwoSuppSub L hdim hamp hNS hs
  exact dualPointOfNonReduced_of X L hsub (stalkDualPoint X L hdim hamp hsub)

end AbelianPetri

namespace AbelianPetri

/-- **`K(L)` is reduced**, on every setting. -/
theorem openKLStalkReduced : OpenKLStalkReduced :=
  openKLStalkReduced_of_dualPoint openDualPointOfNonReduced

/-- **The thesis's theorem, conditional on the one open point left**: Petri failure is a minor
condition on each Brill–Noether stratum. -/
theorem mainTheorem_of_petriClosed (hP : OpenPetriClosedOnStratum) : MainTheorem :=
  mainTheorem_of_openPoints openDualPointOfNonReduced hP

/-- **The full statement** (both clauses of part 2), on the same open point. -/
theorem mainTheoremFull_of_petriClosed (hP : OpenPetriClosedOnStratum) : MainTheoremFull :=
  mainTheoremFull_of_mainTheorem (mainTheorem_of_petriClosed hP)

end AbelianPetri
