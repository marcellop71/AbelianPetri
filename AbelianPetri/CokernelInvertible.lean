/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SardDecomposition

/-!
# The sheaf `N` on the curve is invertible

If `i_*N ≅ coker(𝒪^h → E_{C,A})`, then `N` is invertible (`isInvertible_of_pushforward_iso_cokernel`):
stalkwise `coker ι` is `𝒪_X/(f)` (`nonempty_stalk_cokernel_lmIota`, through
`exists_cokernel_transpose`: for `0 → K → P → R/(f) → 0` over a local ring, `P` projective, `f` a
nonzerodivisor, `K^∨ ↠ R/(f)` with kernel the image of `P^∨`), so `N_z ≅ 𝒪_{C,z}`
(`nonempty_stalk_linearEquiv_of_pushforward`), and `N` is coherent (Stacks 08KS). What is left
of `CokernelClass` is the class (`CokernelClassInv`). `SurfaceBackground57`, `mainTheorem_of_57`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace CanSeq

section ExtAlgebra

/-- **`Ext¹(R/(f), R) ≅ R/(f)` on a presentation**: over a local ring, for `0 → K →j P →φ M → 0`
exact with `P` projective and `M ≅ R/(f)`, `f` a nonzerodivisor, the transpose
`P^∨ → K^∨` has cokernel `R/(f)`. -/
theorem exists_cokernel_transpose {R : Type*} [CommRing R] [IsLocalRing R] {K P M : Type*}
    [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup M] [Module R M] (j : K →ₗ[R] P) (hj : Function.Injective j)
    (φ : P →ₗ[R] M) (hφ : Function.Surjective φ) (hex : LinearMap.range j = LinearMap.ker φ)
    (f : R) (hf : f ∈ nonZeroDivisors R) (e : M ≃ₗ[R] R ⧸ Ideal.span {f}) :
    ∃ π : Module.Dual R K →ₗ[R] R ⧸ Ideal.span {f}, Function.Surjective π ∧
      LinearMap.ker π = LinearMap.range (Module.Dual.transpose (R := R) j) := by
  classical
  have hcan : ∀ a b : R, f * a = f * b → a = b := fun a b h => by
    have : f * (a - b) = 0 := by rw [mul_sub, h, sub_self]
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hf).1 _ this)
  let J : K ≃ₗ[R] LinearMap.range j := LinearEquiv.ofInjective j hj
  have hJ : ∀ (k : K) (y : LinearMap.range j), (y : P) = j k → J.symm y = k := fun k y hy =>
    J.symm_apply_eq.2 (Subtype.ext (hy.trans (LinearEquiv.ofInjective_apply (h := hj) j k).symm))
  by_cases hfu : IsUnit f
  · -- `M = 0`: `j` is an isomorphism
    have htop : Ideal.span {f} = ⊤ := Ideal.span_singleton_eq_top.2 hfu
    have hsub : Subsingleton (R ⧸ Ideal.span {f}) :=
      Ideal.Quotient.subsingleton_iff.2 htop
    have hM : Subsingleton M := e.toEquiv.subsingleton
    refine ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩, ?_⟩
    rw [LinearMap.ker_zero]
    symm
    rw [LinearMap.range_eq_top]
    intro ψ
    have hmem : ∀ v : P, v ∈ LinearMap.range j := fun v => by
      rw [hex, LinearMap.mem_ker]; exact Subsingleton.elim _ _
    refine ⟨ψ ∘ₗ J.symm.toLinearMap ∘ₗ (LinearMap.id.codRestrict _ hmem), ?_⟩
    refine LinearMap.ext fun k => ?_
    change ψ (J.symm ⟨j k, hmem (j k)⟩) = ψ k
    rw [hJ k _ rfl]
  · have hfm : f ∈ IsLocalRing.maximalIdeal R := hfu
    let q : R →ₗ[R] R ⧸ Ideal.span {f} := (Ideal.span {f}).mkQ
    have hq : Function.Surjective q := Submodule.mkQ_surjective _
    have hq0 : ∀ a : R, q a = 0 ↔ ∃ c, a = f * c := fun a => by
      change Ideal.Quotient.mk _ a = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      exact ⟨fun ⟨c, hc⟩ => ⟨c, by rw [← hc, mul_comm]⟩, fun ⟨c, hc⟩ => ⟨c, by rw [hc, mul_comm]⟩⟩
    obtain ⟨l, hl⟩ := Module.projective_lifting_property q (e.toLinearMap ∘ₗ φ) hq
    have hl' : ∀ v, q (l v) = e (φ v) := fun v => LinearMap.congr_fun hl v
    have hker : ∀ v, φ v = 0 ↔ ∃ c, l v = f * c := fun v => by
      rw [← hq0, hl', LinearEquiv.map_eq_zero_iff]
    obtain ⟨p₀, hp₀⟩ := (e.surjective.comp hφ) (q 1)
    -- `l p₀` is a unit
    have hu : IsUnit (l p₀) := by
      by_contra hn
      have h1 : l p₀ ∈ IsLocalRing.maximalIdeal R := hn
      obtain ⟨c, hc⟩ := (hq0 (l p₀ - 1)).1 (by rw [map_sub, hl']; exact sub_eq_zero.2 hp₀)
      have : (1 : R) = l p₀ - f * c := by rw [← hc]; ring
      exact (IsLocalRing.maximalIdeal R).ne_top_iff_one.1 (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (this ▸ Ideal.sub_mem _ h1 (Ideal.mul_mem_right _ _ hfm))
    obtain ⟨u, hu⟩ := hu
    let p : P := (↑u⁻¹ : R) • p₀
    have hlp : l p = 1 := by
      change l ((↑u⁻¹ : R) • p₀) = 1
      rw [map_smul, smul_eq_mul, ← hu, Units.inv_mul]
    have hfp : f • p ∈ LinearMap.range j := by
      rw [hex, LinearMap.mem_ker, hker]; exact ⟨1, by rw [map_smul, hlp, smul_eq_mul]⟩
    let k₀ : K := J.symm ⟨f • p, hfp⟩
    have hk₀ : j k₀ = f • p := by
      have := LinearEquiv.ofInjective_apply (h := hj) j k₀
      rw [show LinearEquiv.ofInjective j hj k₀ = J k₀ from rfl, LinearEquiv.apply_symm_apply] at this
      exact this.symm
    -- `δ k = l (j k) / f`
    have hδ : ∀ k : K, ∃ c, l (j k) = f * c := fun k => by
      rw [← hker, ← LinearMap.mem_ker, ← hex]; exact ⟨k, rfl⟩
    let δ : K →ₗ[R] R :=
      { toFun := fun k => (hδ k).choose
        map_add' := fun a b => hcan _ _ (by
          rw [mul_add, ← (hδ a).choose_spec, ← (hδ b).choose_spec, ← (hδ (a + b)).choose_spec,
            map_add, map_add])
        map_smul' := fun c a => hcan _ _ (by
          change f * (hδ (c • a)).choose = f * (c * (hδ a).choose)
          rw [← (hδ (c • a)).choose_spec, mul_left_comm, ← (hδ a).choose_spec, map_smul, map_smul,
            smul_eq_mul]) }
    have hδs : ∀ k, l (j k) = f * δ k := fun k => (hδ k).choose_spec
    have hδ0 : δ k₀ = 1 := hcan _ _ (by rw [← hδs, hk₀, map_smul, hlp, smul_eq_mul])
    let π : Module.Dual R K →ₗ[R] R ⧸ Ideal.span {f} := q ∘ₗ Module.Dual.eval R K k₀
    have hπ : ∀ ψ, π ψ = q (ψ k₀) := fun _ => rfl
    refine ⟨π, fun y => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := hq y
      exact ⟨a • δ, by rw [hπ, LinearMap.smul_apply, hδ0, smul_eq_mul, mul_one]⟩
    · ext ψ
      rw [LinearMap.mem_ker, hπ, hq0, LinearMap.mem_range]
      constructor
      · rintro ⟨c, hc⟩
        have hmem : ∀ v : P, v - l v • p ∈ LinearMap.range j := fun v => by
          rw [hex, LinearMap.mem_ker, hker]
          exact ⟨0, by rw [map_sub, map_smul, hlp, smul_eq_mul, mul_one, sub_self, mul_zero]⟩
        let τ : P →ₗ[R] LinearMap.range j :=
          (LinearMap.id - l.smulRight p).codRestrict _ hmem
        refine ⟨c • l + ψ ∘ₗ J.symm.toLinearMap ∘ₗ τ, LinearMap.ext fun k => ?_⟩
        change (c • l + ψ ∘ₗ J.symm.toLinearMap ∘ₗ τ) (j k) = ψ k
        have hτ : J.symm (τ (j k)) = k - δ k • k₀ := hJ _ _ (by
          change j k - l (j k) • p = j (k - δ k • k₀)
          rw [map_sub, map_smul, hk₀, hδs, smul_smul (δ k) f p, mul_comm (δ k) f])
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, hτ, map_sub, map_smul, hc, hδs, smul_eq_mul, smul_eq_mul]
        ring
      · rintro ⟨μ, rfl⟩
        refine ⟨μ p, ?_⟩
        change μ (j k₀) = f * μ p
        rw [hk₀, map_smul, smul_eq_mul]

end ExtAlgebra

section CokernelStalk

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

variable {Y : Scheme.{0}}

/-- `stalkHom` as a linear map over `Y.presheaf.stalk y`. -/
noncomputable def stalkHomP {F G : Y.Modules} (f : F ⟶ G) (y : Y) :
    F.presheaf.stalk y →ₗ[Y.presheaf.stalk y] G.presheaf.stalk y where
  toFun := stalkHom f y
  map_add' := (stalkHom f y).map_add
  map_smul' r v := (stalkHom f y).map_smul r v

theorem stalkHom_comp_apply {F G H : Y.Modules} (f : F ⟶ G) (g : G ⟶ H) (y : Y)
    (v : modStalk F y) : stalkHom (f ≫ g) y v = stalkHom g y (stalkHom f y v) :=
  LinearMap.congr_fun (stalkHom_comp f g y) v

theorem stalkHom_eq_zero {F G : Y.Modules} (y : Y) (v : modStalk F y) :
    stalkHom (0 : F ⟶ G) y v = 0 :=
  LinearMap.congr_fun (stalkHom_zero y) v

/-- The stalks of isomorphic modules, as a linear equivalence over `Y.presheaf.stalk y`. -/
noncomputable def stalkIsoP {F G : Y.Modules} (e : F ≅ G) (y : Y) :
    F.presheaf.stalk y ≃ₗ[Y.presheaf.stalk y] G.presheaf.stalk y :=
  { stalkHomP e.hom y with
    invFun := stalkHom e.inv y
    left_inv := fun v => (stalkHom_comp_apply e.hom e.inv y v).symm.trans
      ((congrArg (fun f => stalkHom f y v) e.hom_inv_id).trans
        (LinearMap.congr_fun (stalkHom_id _ y) v))
    right_inv := fun v => (stalkHom_comp_apply e.inv e.hom y v).symm.trans
      ((congrArg (fun f => stalkHom f y v) e.inv_hom_id).trans
        (LinearMap.congr_fun (stalkHom_id _ y) v)) }

/-- **The stalk of `coker ι` at a point of `C` is `𝒪_{X,x}/(f)`**, `f` the local equation of
`C`: it is `Ext¹((i_*A)_x, 𝒪_{X,x})` computed on `0 → (E^∨)_x → 𝒪_{X,x}^h → (i_*A)_x → 0`
(`exists_cokernel_transpose`). -/
theorem nonempty_stalk_cokernel_lmIota {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (z : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) :
    Nonempty ((cokernel (lmIota _ s)).presheaf.stalk (curveι L t z) ≃ₗ[X.left.presheaf.stalk
      (curveι L t z)] (X.left.presheaf.stalk (curveι L t z) ⧸
        RingHom.ker ((curveι L t).stalkMap z).hom)) := by
  have hMc := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left h
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hMc (evalMap _ s)
  have : (kernel (evalMap (pushedLineBundle L t D) s)).IsFinitePresentation :=
    _root_.isFinitePresentation_of_isCoherent (lmDual _ s)
  have : (trivialSheaf X.left h).IsFinitePresentation :=
    _root_.isFinitePresentation_of_isCoherent (trivialSheaf X.left h)
  have hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 ‹_›
  let A := Stacks.Picard.picardRepresentative _ (Stacks.Zeta.divisorClass (curveOf X L t) D)
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 A.obj :=
    A.property.toAlgebraicGeometry
  set x := curveι L t z
  obtain ⟨g, hg, hker⟩ := exists_ker_stalkMap_zeroScheme L t ht z
  obtain ⟨eA⟩ := nonempty_stalk_pushforward_equiv (curveι L t) A.obj z
  let e : (pushedLineBundle L t D).presheaf.stalk x ≃ₗ[X.left.presheaf.stalk x]
      (X.left.presheaf.stalk x ⧸ Ideal.span {g}) :=
    eA.trans (Submodule.quotEquivOfEq _ _ hker)
  have : Module.Free (X.left.presheaf.stalk x) ((trivialSheaf X.left h).presheaf.stalk x) :=
    (freeAndFinite_stalk_trivialSheaf h x).1
  let ev : trivialSheaf X.left h ⟶ pushedLineBundle L t D := evalMap (pushedLineBundle L t D) s
  let KK : X.left.Modules := kernel ev
  let kι : KK ⟶ trivialSheaf X.left h := kernel.ι ev
  have : KK.IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent (lmDual _ s)
  let jP := stalkHomP kι x
  let φP := stalkHomP ev x
  have hj : Function.Injective jP := injective_stalkHom _ (mono_kernel_ι' _) x
  have hφ : Function.Surjective φP := surjective_stalkHom _ hepi x
  have hex : LinearMap.range jP = LinearMap.ker φP := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      exact (stalkHom_comp_apply (kernel.ι ev) ev x a).symm.trans
        ((congrArg (fun f => stalkHom f x a) (kernel.condition ev)).trans (stalkHom_eq_zero x a))
    · intro hv
      exact exists_stalkHom_eq_of_exact (kernel.ι ev) ev (kernel.condition ev)
        (ShortComplex.exact_kernel ev) x v hv
  obtain ⟨π, hπs, hπk⟩ := exists_cokernel_transpose jP hj φP hφ hex g hg e
  let dK := dualStalkEquiv KK x
  let dT := dualStalkEquiv (trivialSheaf X.left h) x
  let Θ :=
    stalkHomP (cokernel.π (lmIota _ s)) x ∘ₗ dK.symm.toLinearMap
  have hΘs : Function.Surjective Θ :=
    (surjective_stalkHom _ (epi_cokernel_π' _) x).comp dK.symm.surjective
  have hnat : ∀ ψ',
      stalkHom (dualMap kι) x (dT.symm ψ') = dK.symm (Module.Dual.transpose jP ψ') :=
    fun ψ' => dualStalkEquiv_stalkHom_dualMap_symm kι x ψ'
  have hΘk : LinearMap.ker Θ = LinearMap.range (Module.Dual.transpose (R := X.left.presheaf.stalk x) jP) := by
    ext ψ
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h0
      obtain ⟨a, ha⟩ := exists_stalkHom_eq_of_exact (lmIota _ s) (cokernel.π _)
        (cokernel.condition _) (ShortComplex.exact_cokernel _) x _ h0
      refine ⟨dT (stalkHom (dualSheafFreeIso X.left (Fin h)).inv x a), ?_⟩
      apply dK.symm.injective
      refine (hnat _).symm.trans ?_
      refine (congrArg (stalkHom (dualMap kι) x) (dT.symm_apply_apply _)).trans ?_
      exact (stalkHom_comp_apply (dualSheafFreeIso X.left (Fin h)).inv
        (dualMap kι) x a).symm.trans ha
    · rintro ⟨ψ', rfl⟩
      change stalkHom (cokernel.π (lmIota _ s)) x (dK.symm (Module.Dual.transpose jP ψ')) = 0
      rw [← hnat]
      exact (stalkHom_comp_apply (dualMap kι) (cokernel.π (lmIota _ s)) x _).symm.trans
        ((congrArg (fun f => stalkHom f x (dT.symm ψ')) (dualMap_comp_cokernel_π _ s)).trans
          (stalkHom_eq_zero x _))
  exact ⟨(Θ.quotKerEquivOfSurjective hΘs).symm.trans ((Submodule.quotEquivOfEq _ _
    (hΘk.trans hπk.symm)).trans ((π.quotKerEquivOfSurjective hπs).trans
      (Submodule.quotEquivOfEq _ _ hker.symm)))⟩

/-- **A module on `C` whose direct image has stalk `𝒪_{X,x}/I_{C,x}` at `x = i z` has stalk
`𝒪_{C,z}` at `z`** (through the comparison `(i_*N)_{i z} ≅ N_z`, Tag 0CU9-style). -/
theorem nonempty_stalk_linearEquiv_of_pushforward {X C : Scheme.{0}} (i : C ⟶ X)
    [IsClosedImmersion i] (N : C.Modules) (z : C)
    (w : ((Scheme.Modules.pushforward i).obj N).presheaf.stalk (i z) ≃ₗ[X.presheaf.stalk (i z)]
      (X.presheaf.stalk (i z) ⧸ RingHom.ker (i.stalkMap z).hom)) :
    Nonempty (ToType (N.presheaf.stalk z) ≃ₗ[C.presheaf.stalk z] C.presheaf.stalk z) := by
  let R := X.presheaf.stalk (i z)
  let c := Stacks.Chow.stalkPushforwardComparison i N z
  have hc : Function.Bijective c :=
    Stacks.Chow.bijective_stalkPushforwardComparison i N z i.isClosedEmbedding.isInducing
  have hc0 : c 0 = 0 := by
    have h := Stacks.Chow.stalkPushforwardComparison_add i N z 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := c 0) (by rw [add_zero]; exact h.symm)
  have hcs : ∀ (r : R) v, c (r • v) = i.stalkMap z r • c v :=
    fun r v => Stacks.Chow.stalkPushforwardComparison_smul i N z r v
  let mk := (RingHom.ker (i.stalkMap z).hom).mkQ
  let v₁ := w.symm (mk 1)
  have hw : ∀ r : R, w.symm (mk r) = r • v₁ := fun r => by
    rw [← map_smul]
    exact congrArg w.symm ((congrArg mk (mul_one r).symm).trans (map_smul mk r 1))
  let m := c v₁
  let ℓ := LinearMap.toSpanSingleton (C.presheaf.stalk z) _ m
  have hℓ : ∀ r : R, ℓ (i.stalkMap z r) = c (r • v₁) := fun r => (hcs r v₁).symm
  have hinj : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨r, rfl⟩ := i.stalkMap_surjective z a
    rw [hℓ, ← hc0] at ha
    have h1 : w.symm (mk r) = 0 := (hw r).trans (hc.1 ha)
    have h2 : mk r = 0 := by simpa using h1
    have h3 : r ∈ RingHom.ker (i.stalkMap z).hom := (Submodule.Quotient.mk_eq_zero _).1 h2
    exact h3
  have hsurj : Function.Surjective ℓ := by
    intro n
    obtain ⟨v, rfl⟩ := hc.2 n
    obtain ⟨r, hr⟩ := Submodule.mkQ_surjective _ (w v)
    refine ⟨i.stalkMap z r, ?_⟩
    rw [hℓ, ← hw]
    exact congrArg c ((congrArg w.symm hr).trans (w.symm_apply_apply v))
  exact ⟨(LinearEquiv.ofBijective ℓ ⟨hinj, hsurj⟩).symm⟩

end CokernelStalk

section Invertible

open Stacks.Zeta

/-- **(1): `N` is invertible.** Whatever `N` on `C` has `i_* N ≅ coker ι`, it is coherent (Stacks
087T, 08KS: `coker ι` is coherent and killed by the ideal of `C`) and its stalks are `𝒪_{C,z}`
(`nonempty_stalk_cokernel_lmIota`, `nonempty_stalk_linearEquiv_of_pushforward`), so it is
invertible. -/
theorem isInvertible_of_pushforward_iso_cokernel {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
    (eN : (Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) :
    Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N := by
  have hMc := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left h
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hMc (evalMap _ s)
  have hEc : (lmE _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.ReflexiveEquivalence.isCoherent_dualSheaf _ _ _ hKc
  have hQc : (cokernel (lmIota _ s)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hT hEc (lmIota _ s)
  have hann := (Stacks.ClosedImmersion.pushforward_essImage_iff (curveι L t)
    (cokernel (lmIota _ s))).1 ⟨N, ⟨eN⟩⟩
  obtain ⟨G, hGc, ⟨eG⟩⟩ := @AlgebraicGeometry.exists_isCoherent_pushforward_iso_of_smul_eq_zero
    _ _ (curveι L t) _ _ _ hQc hann
  let eNG : N ≅ G :=
    (Stacks.ClosedImmersion.fullyFaithfulPushforward (curveι L t)).preimageIso (eN ≪≫ eG.symm)
  have hNc : N.IsCoherent :=
    ObjectProperty.prop_of_iso (P := fun F => SheafOfModules.IsCoherent F) eNG.symm hGc
  exact isInvertibleModule_of_forall_stalk_linearEquiv' N hNc fun z => by
    obtain ⟨w⟩ := nonempty_stalk_cokernel_lmIota L t ht D s hepi z
    exact nonempty_stalk_linearEquiv_of_pushforward (curveι L t) N z ((stalkIsoP eN _).trans w)

/-- **The gap after (1)**: the class of the (invertible) `N` with `i_* N ≅ coker ι`. -/
def CokernelClassInv (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∀ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (hN : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N),
      Nonempty ((Scheme.Modules.pushforward (curveι L t)).obj N ≅ cokernel (lmIota _ s)) →
    ∃ (hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L)),
      (Stacks.SheafOfModules.picardClass _ _ N hN :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) +
          divisorClass (curveOf X L t) D =
        (Stacks.SheafOfModules.picardClass _ _ _ hM :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)

/-- **`CokernelClass` from `CokernelClassInv`**, on a surface: (1) is proved. -/
theorem cokernelClass_of_inv (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (H : CokernelClassInv X L) :
    CokernelClass X L := by
  intro t _ _ _ _ D K s hKc hD hs N ⟨eN⟩
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have ht := ne_zero_of_isCurve X L hdim t
  have hN := isInvertible_of_pushforward_iso_cokernel L t ht D s hs.1 N eN
  obtain ⟨hM, hcl⟩ := H t D K s hKc hD hs N hN ⟨eN⟩
  exact ⟨hN, hM, hcl⟩

end Invertible

end CanSeq
end AbelianPetri

namespace AbelianPetri

/-- The named statements left about `(X, L, n)`, the cokernel's class alone. -/
def SurfaceBackground57 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelClassInv X L ∧ BertiniInput X L n ∧ Sard.ExistsBNFamily X L n ∧
    Sard.TrivialExtends X L ∧ Sard.Pareschi18NormalSpan X L n

/-- **The thesis's theorem from 6 named statements**, the cokernel's sheaf known invertible. -/
theorem mainTheorem_of_57 (hS : Sard.ExistsSmoothPiece)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground57 X L n) :
    MainTheorem :=
  mainTheorem_of_56 hS fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hb, hF, htriv, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨CanSeq.cokernelClass_of_inv X hdim L hc, hb, hF, htriv, hp⟩

end AbelianPetri
