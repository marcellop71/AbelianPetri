/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LMKernel
import AbelianPetri.EvalEpi
import AbelianPetri.BundleDuality
import AbelianPetri.GenericPetri
import AbelianPetri.NoLineBundle
import AbelianPetri.HodgeSymmetry
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedStalk
import StacksFrontier.AlgebraicGeometry.FiberRank.LocallyFree
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkFree
import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral


/-!
# `E^∨_{C,A}` is a vector bundle

`lmDual = ker(𝒪_X^h ↠ i_* A)` is finite locally free (`isFiniteLocallyFree_lmDual`): off `C` its
stalk is `𝒪_{X,x}^h`; at `x ∈ C`, `(i_* A)_x ≅ 𝒪_{X,x}/(f)` with `f` the local equation of `C`
(`nonempty_stalk_pushforward_equiv`, `exists_ker_stalkMap_zeroScheme`), and over a local ring
`ker(R^h ↠ R/(f)) ≅ R^h` for `f` a nonzerodivisor
(`LMDualAlgebra.nonempty_ker_linearEquiv_of_surjective`, an explicit change of coordinates); a
coherent module with free stalks is finite locally free
(`isFiniteLocallyFree_kernel_of_stalk`, Stacks 05P2).

Consequences (`lmDual_invariants`, `chi_lmE`): for every surjective evaluation map, `E^∨` has
rank `h`, `c₁·H = -2n`, `χ = n - deg A`, and `χ(E_{C,A}) = χ(E^∨_{C,A}) = n - deg A` by Serre
duality for vector bundles.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite


namespace AbelianPetri.LMDualAlgebra


open Finset

variable {R : Type*} [CommRing R]

/-- `u ↦ v` with `vᵢ = uᵢ` (`i ≠ j`) and `v_j = b (f u_j - Σ_{i ≠ j} aᵢ uᵢ)`. -/
noncomputable def kerParam {h : ℕ} (a : Fin h → R) (j : Fin h) (b f : R) :
    (Fin h → R) →ₗ[R] (Fin h → R) where
  toFun u i := if i = j then b * (f * u j - ∑ k ∈ univ.erase j, a k * u k) else u i
  map_add' u v := by
    ext i
    by_cases hi : i = j
    · simp only [hi, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    · simp only [hi, ↓reduceIte, Pi.add_apply]
  map_smul' c u := by
    ext i
    by_cases hi : i = j
    · have hs : ∑ k ∈ univ.erase j, a k * (c * u k) = c * ∑ k ∈ univ.erase j, a k * u k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hs]; ring
    · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem kerParam_ne {h : ℕ} (a : Fin h → R) (j : Fin h) (b f : R) (u : Fin h → R) {i : Fin h}
    (hi : i ≠ j) : kerParam a j b f u i = u i := by
  simp [kerParam, hi]

theorem kerParam_self {h : ℕ} (a : Fin h → R) (j : Fin h) (b f : R) (u : Fin h → R) :
    kerParam a j b f u j = b * (f * u j - ∑ k ∈ univ.erase j, a k * u k) := by
  simp [kerParam]

theorem sum_erase_kerParam {h : ℕ} (a : Fin h → R) (j : Fin h) (b f : R) (u : Fin h → R) :
    ∑ k ∈ univ.erase j, a k * kerParam a j b f u k = ∑ k ∈ univ.erase j, a k * u k :=
  Finset.sum_congr rfl fun k hk => by rw [kerParam_ne _ _ _ _ _ (Finset.ne_of_mem_erase hk)]

theorem dot_kerParam {h : ℕ} (a : Fin h → R) (j : Fin h) (b f : R) (hb : a j * b = 1)
    (u : Fin h → R) : ∑ i, a i * kerParam a j b f u i = f * u j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sum_erase_kerParam, kerParam_self,
    ← mul_assoc, hb, one_mul, sub_add_cancel]

/-- **The kernel of `v ↦ [Σ aᵢ vᵢ] ∈ R/(f)`**, `a_j` a unit and `f` a nonzerodivisor, is free of
rank `h`: `kerParam` is an isomorphism `R^h ≅ ker`. -/
theorem nonempty_ker_linearEquiv_of_dot {h : ℕ} (a : Fin h → R) (j : Fin h) (b f : R)
    (hb : a j * b = 1) (hf : ∀ x, f * x = 0 → x = 0)
    (ψ : (Fin h → R) →ₗ[R] R ⧸ Ideal.span {f})
    (hψ : ∀ v, ψ v = Ideal.Quotient.mk _ (∑ i, a i * v i)) :
    Nonempty (LinearMap.ker ψ ≃ₗ[R] (Fin h → R)) := by
  have hmem : ∀ u, kerParam a j b f u ∈ LinearMap.ker ψ := fun u => by
    rw [LinearMap.mem_ker, hψ, dot_kerParam a j b f hb, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.2 ⟨u j, rfl⟩
  let T := (kerParam a j b f).codRestrict (LinearMap.ker ψ) hmem
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : kerParam a j b f u = 0 := congrArg Subtype.val hu
    have hne : ∀ i, i ≠ j → u i = 0 := fun i hi => by
      rw [← kerParam_ne a j b f u hi, hu']; rfl
    have hj : u j = 0 := by
      refine hf _ ?_
      rw [← dot_kerParam a j b f hb, hu']; simp
    funext i
    by_cases hi : i = j
    · subst hi; exact hj
    · exact hne i hi
  have hsurj : Function.Surjective T := by
    rintro ⟨v, hv⟩
    rw [LinearMap.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hv
    obtain ⟨c, hc⟩ := hv
    refine ⟨Function.update v j c, Subtype.ext ?_⟩
    funext i
    change kerParam a j b f _ i = v i
    by_cases hi : i = j
    · subst hi
      rw [kerParam_self, Function.update_self]
      have hs : ∑ k ∈ univ.erase i, a k * Function.update v i c k =
          ∑ k ∈ univ.erase i, a k * v k :=
        Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hs, mul_comm f c, hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        add_sub_cancel_right, ← mul_assoc, mul_comm b, hb, one_mul]
    · rw [kerParam_ne _ _ _ _ _ hi, Function.update_of_ne hi]
  exact ⟨(LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).symm⟩

/-- A linear map with trivial target has the whole source as kernel. -/
theorem nonempty_ker_linearEquiv_of_subsingleton {h : ℕ} {Q : Type*} [AddCommGroup Q]
    [Module R Q] [Subsingleton Q] (φ : (Fin h → R) →ₗ[R] Q) :
    Nonempty (LinearMap.ker φ ≃ₗ[R] (Fin h → R)) := by
  have : LinearMap.ker φ = ⊤ := LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)
  exact ⟨LinearEquiv.ofTop _ this⟩

/-- **`ker(R^h ↠ R/(f)) ≅ R^h`** over a local ring, for `f` a nonzerodivisor (Costruzione, p. 8:
the stalk of `E^∨_{C,A}` at a point of `C`). Any `R`-module `Q ≅ R/(f)` may stand for `R/(f)`. -/
theorem nonempty_ker_linearEquiv_of_surjective [IsLocalRing R] {h : ℕ} (f : R)
    (hf : f ∈ nonZeroDivisors R) {Q : Type*} [AddCommGroup Q] [Module R Q]
    (e : Q ≃ₗ[R] R ⧸ Ideal.span {f}) (φ : (Fin h → R) →ₗ[R] Q)
    (hφ : Function.Surjective φ) : Nonempty (LinearMap.ker φ ≃ₗ[R] (Fin h → R)) := by
  classical
  let ψ : (Fin h → R) →ₗ[R] R ⧸ Ideal.span {f} := (e : Q →ₗ[R] R ⧸ Ideal.span {f}) ∘ₗ φ
  have hker : LinearMap.ker ψ = LinearMap.ker φ := by ext v; simp [ψ]
  suffices H : Nonempty (LinearMap.ker ψ ≃ₗ[R] (Fin h → R)) from
    ⟨(LinearEquiv.ofEq _ _ hker).symm.trans H.some⟩
  by_cases htop : Ideal.span {f} = ⊤
  · have : Subsingleton (R ⧸ Ideal.span {f}) := Ideal.Quotient.subsingleton_iff.2 htop
    exact nonempty_ker_linearEquiv_of_subsingleton ψ
  have hψs : Function.Surjective ψ := e.surjective.comp hφ
  choose a ha using fun i : Fin h =>
    Ideal.Quotient.mk_surjective (I := Ideal.span {f}) (ψ fun k => if i = k then 1 else 0)
  have hψ : ∀ v, ψ v = Ideal.Quotient.mk _ (∑ i, a i * v i) := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ ψ v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ha i, map_mul, mul_comm, Algebra.smul_def]
    rfl
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (a j) := by
    by_contra hall
    simp only [not_exists] at hall
    obtain ⟨v, hv⟩ := hψs 1
    rw [hψ, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq] at hv
    have hm : Ideal.span {f} ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal htop
    have hsum : ∑ i, a i * v i ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hall i))
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have := (IsLocalRing.maximalIdeal R).sub_mem hsum (hm hv)
      rwa [sub_sub_cancel] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨u, hu⟩ := hj
  refine nonempty_ker_linearEquiv_of_dot a j ↑u⁻¹ f (by rw [← hu]; simp) (fun x hx => ?_) ψ hψ
  exact (mem_nonZeroDivisors_iff_right.1 hf) x (by rw [mul_comm]; exact hx)


/-- `nonempty_ker_linearEquiv_of_surjective` with the free source given through a basis. -/
theorem nonempty_ker_linearEquiv_of_surjective' [IsLocalRing R] {h : ℕ} {P : Type*}
    [AddCommGroup P] [Module R P] (b : P ≃ₗ[R] (Fin h → R)) {Q : Type*} [AddCommGroup Q]
    [Module R Q] (φ : P →ₗ[R] Q) (hφ : Function.Surjective φ)
    (hQ : Subsingleton Q ∨ ∃ f : R, f ∈ nonZeroDivisors R ∧ Nonempty (Q ≃ₗ[R] R ⧸ Ideal.span {f})) :
    Nonempty (LinearMap.ker φ ≃ₗ[R] (Fin h → R)) := by
  let ψ := φ ∘ₗ (b.symm : (Fin h → R) →ₗ[R] P)
  have hψ : Function.Surjective ψ := hφ.comp b.symm.surjective
  have hk : (LinearMap.ker φ).map (b : P →ₗ[R] (Fin h → R)) = LinearMap.ker ψ := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, ψ, LinearMap.comp_apply]
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa using hp
    · intro hv; exact ⟨b.symm v, hv, by simp⟩
  have e1 : LinearMap.ker φ ≃ₗ[R] LinearMap.ker ψ := b.ofSubmodules _ _ hk
  obtain H | ⟨f, hf, ⟨e⟩⟩ := hQ
  · exact ⟨e1.trans (nonempty_ker_linearEquiv_of_subsingleton ψ).some⟩
  · exact ⟨e1.trans (nonempty_ker_linearEquiv_of_surjective f hf e ψ hψ).some⟩

end AbelianPetri.LMDualAlgebra

namespace AbelianPetri

local notation "stk" => Stacks.ModuleSkyscraper.modulesStalkFunctor

theorem isFiniteLocallyFree_of_free_stalkFunctor {X : Scheme.{0}} (F : X.Modules)
    [F.IsFinitePresentation]
    (h : ∀ x, Module.Free (X.presheaf.stalk x) ((stk X x).obj F)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (R := X.ringCatSheaf) F := by
  have H := (Scheme.Modules.flat_finitePresentation_locallyFree_fiberRank_tfae F).out 2 4
  exact H.mp ⟨inferInstance, h⟩

theorem freeAndFinite_stalk_trivialSheaf {X : Scheme.{0}} (h : ℕ) (x : X) :
    Module.Free (X.presheaf.stalk x) ((stk X x).obj (trivialSheaf X h)) ∧
      Module.Finite (X.presheaf.stalk x) ((stk X x).obj (trivialSheaf X h)) := by
  have : Stacks.FiniteLocallyFree.IsFiniteLocallyFree (R := X.ringCatSheaf)
      (trivialSheaf X h) :=
    Stacks.FiniteLocallyFree.instIsFiniteLocallyFreeFree.{0, 0, 0} _
  have := Stacks.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree (trivialSheaf X h)
  exact Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree _ x

theorem surjective_stalk_of_epi {X : Scheme.{0}} {P M : X.Modules} (f : P ⟶ M) [Epi f] (x : X) :
    Function.Surjective ((stk X x).map f).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance


theorem stalk_kernel_linearEquiv {X : Scheme.{0}} {P M : X.Modules} (f : P ⟶ M) (x : X) :
    Nonempty (((stk X x).obj (kernel f)) ≃ₗ[X.presheaf.stalk x]
      LinearMap.ker ((stk X x).map f).hom) :=
  ⟨((PreservesKernel.iso (stk X x) f) ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv⟩

open AbelianPetri.LMDualAlgebra in
/-- **A kernel of `𝒪_X^h ↠ M` whose stalks are `0` or `𝒪_{X,x}/(f)`, `f` a nonzerodivisor, is
finite locally free**, as soon as it is of finite presentation (Stacks 05P2): every stalk of the
kernel is `ker(R^n ↠ R/(f)) ≅ R^n`. -/
theorem isFiniteLocallyFree_kernel_of_stalk {X : Scheme.{0}} {h : ℕ} {M : X.Modules}
    (f : trivialSheaf X h ⟶ M) [Epi f] [hfp : (kernel f).IsFinitePresentation]
    (hM : ∀ x : X, Subsingleton ((stk X x).obj M) ∨ ∃ r : X.presheaf.stalk x,
      r ∈ nonZeroDivisors _ ∧
        Nonempty ((stk X x).obj M ≃ₗ[X.presheaf.stalk x] (X.presheaf.stalk x ⧸ Ideal.span {r}))) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (R := X.ringCatSheaf)
      (kernel f) := by
  refine @isFiniteLocallyFree_of_free_stalkFunctor X (kernel f) hfp fun x => ?_
  obtain ⟨hfree, hfin⟩ := freeAndFinite_stalk_trivialSheaf (X := X) h x
  let b := (Module.finBasis (X.presheaf.stalk x) ((stk X x).obj (trivialSheaf X h))).equivFun
  obtain ⟨e⟩ := nonempty_ker_linearEquiv_of_surjective' b _ (surjective_stalk_of_epi f x) (hM x)
  obtain ⟨e0⟩ := stalk_kernel_linearEquiv f x
  exact Module.Free.of_equiv (e0.trans e).symm


/-- **The stalk of `i_* A` at `i z` is `𝒪_{X,i z} / ker(𝒪_{X,i z} → 𝒪_{C,z})`** for `i` a closed
immersion and `A` invertible on `C`. -/
theorem nonempty_stalk_pushforward_equiv {X C : Scheme.{0}} (i : C ⟶ X) [IsClosedImmersion i]
    (A : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 A] (z : C) :
    Nonempty ((stk X (i z)).obj ((Scheme.Modules.pushforward i).obj A) ≃ₗ[X.presheaf.stalk (i z)]
      (X.presheaf.stalk (i z) ⧸ RingHom.ker (i.stalkMap z).hom)) := by
  let R := X.presheaf.stalk (i z)
  let Mx := (stk X (i z)).obj ((Scheme.Modules.pushforward i).obj A)
  let c : Mx → A.presheaf.stalk z := Stacks.Chow.stalkPushforwardComparison i A z
  have hc : Function.Bijective c :=
    Stacks.Chow.bijective_stalkPushforwardComparison i A z i.isClosedEmbedding.isInducing
  have hc0 : c 0 = 0 := by
    have h := Stacks.Chow.stalkPushforwardComparison_add i A z 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := c 0) (by rw [add_zero]; exact h.symm)
  have hcs : ∀ (r : R) (v : Mx), c (r • v) = i.stalkMap z r • c v :=
    fun r v => Stacks.Chow.stalkPushforwardComparison_smul i A z r v
  obtain ⟨eA⟩ := Stacks.InvertibleStalk.nonempty_linearEquiv_stalk A z
  let m : A.presheaf.stalk z := eA.symm 1
  have hm : ∀ s, eA (s • m) = s := fun s => by
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  obtain ⟨v0, hv0⟩ := hc.2 m
  let ℓ : R →ₗ[R] Mx := LinearMap.toSpanSingleton R Mx v0
  have hℓ : ∀ r, c (ℓ r) = i.stalkMap z r • m := fun r => by
    rw [← hv0]; exact hcs r v0
  have hsurj : Function.Surjective ℓ := by
    intro v
    obtain ⟨r, hr⟩ := i.stalkMap_surjective z (eA (c v))
    refine ⟨r, hc.1 ?_⟩
    rw [hℓ, hr]
    exact eA.injective (by rw [hm])
  have hker : LinearMap.ker ℓ = RingHom.ker (i.stalkMap z).hom := by
    ext r
    rw [LinearMap.mem_ker, RingHom.mem_ker]
    constructor
    · intro h
      have := congrArg eA (hℓ r)
      rw [h, hc0, map_zero, hm] at this
      exact this.symm
    · intro h
      apply hc.1
      rw [hℓ, hc0]
      change (i.stalkMap z).hom r • m = 0
      rw [h, zero_smul]
  exact ⟨((LinearMap.quotKerEquivOfSurjective ℓ hsurj).symm.trans
    (Submodule.quotEquivOfEq _ _ hker))⟩


/-- **The ideal of the zero scheme of a nonzero section of an invertible module on an integral
scheme is principal at every point, generated by a nonzerodivisor**: the germ of the local
equation of `t` (Stacks 02OQ, 01WY). -/
theorem exists_ker_stalkMap_zeroScheme {X : Scheme.{0}} [IsIntegral X] (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (z : (Stacks.RegularSectionSequence.zeroScheme X L t).subscheme) :
    ∃ g : X.presheaf.stalk ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι z),
      g ∈ nonZeroDivisors _ ∧
        RingHom.ker ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι.stalkMap z).hom =
          Ideal.span {g} := by
  obtain ⟨V, hxV, -, ⟨b⟩⟩ := exists_affineOpen_dualBasisOne_of_isInvertible L
    ((Stacks.RegularSectionSequence.zeroScheme X L t).subschemeι z) (U := ⊤) trivial
  have hsec : (Stacks.SheafOfModules.sectionsOfTop L t).eval (op ⊤) = t :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top _ t
  have hreg0 := injective_smul_res_of_isRegularSection L (Stacks.SheafOfModules.sectionsOfTop L t)
    (isRegularSection_of_eval_top_ne_zero L _ (by rw [hsec]; exact ht))
  rw [hsec] at hreg0
  have hcreg := isRegular_evalAt_dualBasisOne L t hreg0 b
  set cV := Stacks.AlgebraicGeometry.ReflexiveModules.evalAt L (dualBasisCoord L b)
    (L.presheaf.map (homOfLE le_top).op t)
  refine ⟨X.presheaf.germ V _ hxV cV, ?_, ?_⟩
  · refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    have hc0 : cV = 0 :=
      germ_injective_of_isIntegral X _ hxV (h0.trans (map_zero _).symm)
    have h10 : (1 : Γ(X, (V : X.Opens))) = 0 :=
      hcreg.left (show cV * 1 = cV * 0 by rw [hc0, zero_mul, zero_mul])
    have := congrArg (X.presheaf.germ V _ hxV) h10
    rw [map_one, map_zero] at this
    exact one_ne_zero this
  · rw [Stacks.Chow.ker_stalkMap_subschemeι_eq_stalk, IdealSheafData.stalk_eq_map_germ _ _ V hxV,
      show (Stacks.RegularSectionSequence.zeroScheme X L t).ideal V = _ from
        zeroScheme_ideal_eq_span_evalAt L t V b, Ideal.map_span, Set.image_singleton]


/-- **`E^∨_{C,A}` is a vector bundle.** For `C = Z(t)` a curve cut out by a section `t` of the
invertible `L` on an integral surface `X`, `A = 𝒪_C(D)` and `s` sections of `i_* A` whose
evaluation map is onto (as in `IsLMData`), `lmDual = ker(𝒪_X^h ↠ i_* A)` is finite locally free.
Stalkwise: off `C` the kernel is `𝒪_{X,x}^h`; at `x ∈ C`, `(i_* A)_x ≅ 𝒪_{X,x}/(f)` with `f` the
local equation of `C`, and `ker(R^h ↠ R/(f)) ≅ R^h`. Coherent with free stalks gives finite
locally free (Stacks 05P2). -/
theorem isFiniteLocallyFree_lmDual {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (R := X.left.ringCatSheaf)
      (lmDual _ s) := by
  have hM := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left h
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hM (evalMap _ s)
  have := hKc
  have : (kernel (evalMap (pushedLineBundle L t D) s)).IsFinitePresentation :=
    _root_.isFinitePresentation_of_isCoherent (lmDual _ s)
  have hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 ‹_›
  let A := Stacks.Picard.picardRepresentative _ (Stacks.Zeta.divisorClass (curveOf X L t) D)
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 A.obj :=
    A.property.toAlgebraicGeometry
  refine @isFiniteLocallyFree_kernel_of_stalk X.left h _ (evalMap _ s) hepi this fun x => ?_
  by_cases hx : x ∈ Set.range (curveι L t)
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨g, hg, hker⟩ := exists_ker_stalkMap_zeroScheme L t ht z
    obtain ⟨e⟩ := nonempty_stalk_pushforward_equiv (curveι L t) A.obj z
    exact Or.inr ⟨g, hg, ⟨e.trans (Submodule.quotEquivOfEq _ _ hker)⟩⟩
  · exact Or.inl ⟨fun a b => (pushforward_stalk_eq_zero (curveι L t) A.obj x hx a).trans
      (pushforward_stalk_eq_zero (curveι L t) A.obj x hx b).symm⟩


/-- `isFiniteLocallyFree_lmDual` for the data of the Costruzione (`IsLMData`) on a surface. -/
theorem isFiniteLocallyFree_lmDual_of_isLMData {X : Over (Spec (.of ℂ))} [IsIntegral X.left]
    [IsLocallyNoetherian X.left] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hs : IsLMData L t D s) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (R := X.left.ringCatSheaf)
      (lmDual _ s) :=
  isFiniteLocallyFree_lmDual L t (ne_zero_of_isCurve X L hdim t) D s hs.1

/-- **The invariants of `E^∨_{C,A}`** for any surjective evaluation map of `h⁰(A)` sections:
rank `h⁰(A)`, `c₁·H = -2n`, `χ = n - deg A` (the computation of `lmConstruction_of`, for a
given `s`). -/
theorem lmDual_invariants (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hχ : chi X L = n) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) :
    rk X (lmDual _ s) = h0 (curveOf X L t) D ∧ degH X L (lmDual _ s) = -(2 * n : ℤ) ∧
      chi X (lmDual _ s) = n - divDeg D := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hO := chiStructureZero X hdim L hamp
  have hM := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left (h0 (curveOf X L t) D)
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hM (evalMap _ s)
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι (evalMap (pushedLineBundle L t D) s))
      (evalMap (pushedLineBundle L t D) s) (kernel.condition (evalMap (pushedLineBundle L t D) s))
  have hmono : Mono (kernel.ι (evalMap (pushedLineBundle L t D) s)) := equalizer.ι_mono
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    hmono hepi
  have hrk := rankAdditive X S hS hKc hT hM
  have hdeg := degH_add_of_shortExact L hS hKc hT hM hrk
  have hchi := chi_add_of_shortExact hS hKc hT hM
  change rk X (trivialSheaf X.left _) = rk X (lmDual _ s) + rk X (pushedLineBundle L t D) at hrk
  change degH X L (trivialSheaf X.left _) =
    degH X L (lmDual _ s) + degH X L (pushedLineBundle L t D) at hdeg
  change chi X (trivialSheaf X.left _) = chi X (lmDual _ s) + chi X (pushedLineBundle L t D)
    at hchi
  have hR := pushedRankZero_of L hdim t D
  have hPD := pushedDegree_of L (pushedRankZero_of L hdim) (curveDegree_of X hdim L hamp hO) t D
  have hg : genus (curveOf X L t) = n + 1 :=
    (adjunction_of X hdim L hamp n hO hχ t (ne_zero_of_isCurve X L hdim t) inferInstance).2
  have hPc := chi_pushedLineBundle L t D
  rw [hg] at hPc
  have hTr := rk_trivialSheaf X (h0 (curveOf X L t) D)
  have hTd := trivialDegreeZero_of L hO (h0 (curveOf X L t) D)
  have hTc := chi_trivialSheaf (X := X) (h0 (curveOf X L t) D)
  have h0' : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := hO
  rw [h0', mul_zero] at hTc
  refine ⟨by omega, by rw [hχ] at hPD; linarith, ?_⟩
  push_cast at hPc
  linarith

/-- **`χ(E_{C,A}) = n - deg A`**: `E = (E^∨)^∨` with `E^∨` a vector bundle, and
`χ(F^∨) = χ(F)` for vector bundles on `X` (`chi_dual_eq`). -/
theorem chi_lmE (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hχ : chi X L = n) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) :
    chi X (lmE _ s) = n - divDeg D := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hfree := isFiniteLocallyFree_lmDual L t (ne_zero_of_isCurve X L hdim t) D s hepi
  have h := chi_dual_eq X L hamp hdim (lmDual _ s) hfree
  exact h.trans (lmDual_invariants X hdim L hamp n hχ t D s hepi).2.2

end AbelianPetri
