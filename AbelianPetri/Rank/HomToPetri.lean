/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Rank.LMLocal
import AbelianPetri.KernelsChiZero
import AbelianPetri.CanonicalSequenceProof
import AbelianPetri.LMDualFree
import AbelianPetri.SardLineBundle
import AbelianPetri.CokernelInvertible
import AbelianPetri.TwistFamilyProof
import StacksFrontier.AlgebraicGeometry.Modules.DualSheafStalk.Naturality

/-!
# From a second homomorphism to the kernel of the Petri map (W2a)

Let `0 → 𝒪_X^m → E_{C,A} → i_* 𝒪_C(K - D) → 0` be the canonical sequence, `sᵢ ∈ H⁰(𝒪_C(D))`
the sections defining `E = E_{C,A}`, and `φ : E → i_* 𝒪_C(K - D)` a second homomorphism. The
composite `j ≫ φ : 𝒪_X^m → i_* 𝒪_C(K - D)` is `m` global sections `bᵢ`, read in `L(K - D)`
through `Sard.lineBundleH0`'s frames (`vPart`), and `ρ = dim span(bᵢ)` (`rhoV`).

## Main results

* `jCan`: the canonical `j`, the dual of `ker(ev) ⊂ 𝒪_X^m` after the isomorphism
  `𝒪_X^m ≅ (𝒪_X^m)^∨` sending the basis to the dual basis (`muFree`, `isIso_muFree`).
  `jCan_eq`: it is `lmIota` after an automorphism of `𝒪_X^m`, so `shortExact_jCan` carries the
  canonical sequence over, and `exists_shortExact_jCan` gives it on every abelian surface.
* `sum_mul_vPart_eq_zero`: `Σ sᵢ · bᵢ = 0` in `ℂ(C)` for `j = jCan`. Proved on the stalk at
  the generic point of `C` by W1b (`LMLocal.sum_smul_ev_eq_zero_of_smul_eq_zero`, through
  `sum_smul_comp_eq_zero`) and read in generic coordinates (`sum_mul_genericCoord_eq_zero`).
* `rhoV_eq_zero_iff`: `ρ = 0 ↔ φ ∈ ℂ q`, for any `j` with a short exact sequence `(j, q)`
  (`KernelsChiZero.eq_smul_of_comp_eq_zero`).
* `two_le_rhoV`: `ρ ≥ 2` when `φ ∉ ℂ q`, for `j = jCan`, the `sᵢ` linearly independent in
  `L(D)`.

## Not proved here

* The relation `Σ sᵢ bᵢ = 0` for an arbitrary `j`: it is false in general (replace `j` by `j`
  after an element of `GL_m(ℂ)`), so it is stated for `jCan`. `ρ` and `rhoV_eq_zero_iff` do not
  depend on that choice.
* The linear independence of the `sᵢ` in `L(D)` is a hypothesis of `two_le_rhoV`; it is not
  derived from `IsLMData` here.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Zeta

namespace AbelianPetri.Rank.HomToPetri

section Frame

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- The chosen frame of `𝒪_C(D)`. -/
noncomputable def frame (D : ClosedPoint C →₀ ℤ) :
    Σ' (s : MeromorphicSection C.sheaf (Sard.RR.rep g D))
      (hs : IsRegularMeromorphicSection C.sheaf _ s) (f : C.functionField) (hf : f ≠ 0),
      sectionDivisor g (Sard.RR.rep g D) s hs + divOf g hf = D :=
  let h := Sard.RR.exists_frame g D
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec⟩

/-- `H⁰(C, 𝒪_C(D)) → L(D)` through the chosen frame. -/
noncomputable def toRR (D : ClosedPoint C →₀ ℤ) :
    letI := ffAlg g
    (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
        ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj
          (Sard.RR.rep g D)) ≃ₗ[ℂ] rrSpace g D :=
  letI := ffAlg g
  (Sard.RR.sectionsEquivRR g (Sard.RR.rep g D) (frame g D).1 (frame g D).2.1
    (frame g D).2.2.2.1).trans (LinearEquiv.ofEq _ _ (congrArg (rrSpace g) (frame g D).2.2.2.2))

theorem toRR_apply (D : ClosedPoint C →₀ ℤ) (τ) :
    letI := ffAlg g
    (toRR g D τ : C.functionField) = (frame g D).2.2.1⁻¹ *
      genericCoord C (Sard.RR.rep g D) (frame g D).1 (frame g D).2.1 τ := rfl

end Frame

section Stalk

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open CanSeq

variable {Y : Scheme.{0}}

theorem stalkHom_unitHomEquiv_symm (M : Y.Modules) (σ : M.sections) (x : Y) :
    stalkHom (M.unitHomEquiv.symm σ) x (oneGerm Y x) =
      germAt M ⊤ x trivial (σ.val (op ⊤)) :=
  (stalkHom_germAt (M.unitHomEquiv.symm σ) x ⊤ trivial (oneSection Y ⊤)).trans
    (congrArg (germAt M ⊤ x trivial)
      ((SheafOfModules.unitHomEquiv_apply_coe M (M.unitHomEquiv.symm σ) (op ⊤)).symm.trans
        (congrArg (fun τ : M.sections => τ.val (op ⊤)) (M.unitHomEquiv.apply_symm_apply σ))))

/-- The `k`-th basis germ of `𝒪^m` at `x`. -/
noncomputable def eGerm {m : ℕ} (x : Y) (k : Fin m) : modStalk (trivialSheaf Y m) x :=
  stalkHom (freeι k) x (oneGerm Y x)

/-- The `k`-th coordinate on the stalk of `𝒪^m` at `x`. -/
noncomputable def cGerm {m : ℕ} (x : Y) (k : Fin m) :
    modStalk (trivialSheaf Y m) x →ₗ[ringStalk Y.sheaf x] ringStalk Y.sheaf x :=
  (unitStalkEquiv Y x).symm.toLinearMap ∘ₗ stalkHom (freeπ k) x

theorem stalkHom_freeHomEquiv_symm (M : Y.Modules) {m : ℕ} (s : Fin m → M.sections) (x : Y)
    (i : Fin m) :
    stalkHom (M.freeHomEquiv.symm s) x (eGerm x i) = germAt M ⊤ x trivial ((s i).val (op ⊤)) := by
  have h : (freeι i : SheafOfModules.unit Y.ringCatSheaf ⟶ trivialSheaf Y m) ≫
      M.freeHomEquiv.symm s = M.unitHomEquiv.symm (s i) := by
    have := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (M.freeHomEquiv.symm s) i
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  refine (stalkHom_comp_apply (freeι i) (M.freeHomEquiv.symm s) x (oneGerm Y x)).symm.trans ?_
  exact (congrArg (fun f => stalkHom f x (oneGerm Y x)) h).trans
    (stalkHom_unitHomEquiv_symm M (s i) x)

theorem eq_sum_cGerm {m : ℕ} (x : Y) (v : modStalk (trivialSheaf Y m) x) :
    v = ∑ k, cGerm x k v • eGerm x k := by
  have hc : ∀ k, stalkHom (freeπ k) x v = cGerm x k v • oneGerm Y x := fun k =>
    ((unitStalkEquiv Y x).apply_symm_apply _).symm
  calc v = stalkHom (𝟙 (trivialSheaf Y m)) x v := (LinearMap.congr_fun (stalkHom_id _ x) v).symm
    _ = stalkHom (∑ k : Fin m, freeπ (X := Y) k ≫ freeι k : trivialSheaf Y m ⟶ trivialSheaf Y m) x
        v := congrArg (fun f => stalkHom f x v) (sum_freeπ_ιFree (X := Y) (h := m)).symm
    _ = ∑ k : Fin m, stalkHom (freeπ (X := Y) k ≫ freeι k) x v :=
        (LinearMap.congr_fun (stalkHom_sum _ _ x) v).trans (LinearMap.sum_apply _ _ _)
    _ = ∑ k, cGerm x k v • eGerm x k := Finset.sum_congr rfl fun k _ =>
        (LinearMap.congr_fun (stalkHom_comp _ _ x) v).trans
          ((congrArg (stalkHom (freeι k) x) (hc k)).trans (map_smul _ _ _))

theorem freeι_comp_freeπ {m : ℕ} (i k : Fin m) :
    (freeι i : SheafOfModules.unit Y.ringCatSheaf ⟶ trivialSheaf Y m) ≫ freeπ k =
      if i = k then 𝟙 _ else 0 :=
  Sigma.ι_comp_desc _ i

theorem cGerm_eGerm {m : ℕ} (x : Y) (i k : Fin m) :
    cGerm x k (eGerm x i) = if i = k then 1 else 0 := by
  change (unitStalkEquiv Y x).symm (stalkHom (freeπ k) x (stalkHom (freeι i) x (oneGerm Y x))) = _
  rw [← stalkHom_comp_apply (freeι i) (freeπ k) x (oneGerm Y x)]
  have h := congrArg (fun f => stalkHom f x (oneGerm Y x)) (freeι_comp_freeπ (Y := Y) i k)
  refine (congrArg (unitStalkEquiv Y x).symm h).trans ?_
  split_ifs
  · refine (congrArg (unitStalkEquiv Y x).symm (LinearMap.congr_fun (stalkHom_id _ x) _)).trans ?_
    exact (unitStalkEquiv Y x).symm_apply_eq.mpr
      ((one_smul (ringStalk Y.sheaf x) (oneGerm Y x)).symm.trans
        (unitStalkEquiv_apply (X := Y) x 1).symm)
  · refine (congrArg (unitStalkEquiv Y x).symm (stalkHom_eq_zero x _)).trans ?_
    exact map_zero _

theorem stalkHom_oneDualHom (x : Y) :
    stalkHom (TwistFam.oneDualHom Y) x (oneGerm Y x) =
      germAt (dualSheaf (structureModule Y)) ⊤ x trivial (TwistFam.oneDual Y) := by
  refine (stalkHom_unitHomEquiv_symm _ _ x).trans ?_
  congr 1

variable [(structureModule Y).IsFinitePresentation]

theorem dualStalkEquiv_oneDualHom (x : Y) (w : modStalk (structureModule Y) x) :
    dualStalkEquiv (structureModule Y) x (stalkHom (TwistFam.oneDualHom Y) x (oneGerm Y x)) w =
      (unitStalkEquiv Y x).symm w := by
  obtain ⟨r, rfl⟩ := (unitStalkEquiv Y x).surjective w
  rw [LinearEquiv.symm_apply_apply, unitStalkEquiv_apply]
  refine ((dualStalkEquiv (structureModule Y) x
    (stalkHom (TwistFam.oneDualHom Y) x (oneGerm Y x))).map_smul r (oneGerm Y x)).trans ?_
  erw [stalkHom_oneDualHom]
  have h := dualStalkEquiv_germAt (structureModule Y) x ⊤ trivial (TwistFam.oneDual Y)
    (TwistFam.oneU Y ⊤)
  erw [h]
  change r * ringGermAt Y ⊤ x trivial 1 = r
  exact (congrArg (r * ·) (map_one (Y.presheaf.germ ⊤ x trivial).hom)).trans (mul_one r)

variable (Y) in
/-- `𝒪^m → (𝒪^m)^∨`, the basis to the dual basis. -/
noncomputable def muFree (m : ℕ) : trivialSheaf Y m ⟶ dualSheaf (trivialSheaf Y m) :=
  ∑ k : Fin m, freeπ k ≫ TwistFam.oneDualHom Y ≫ dualMap (freeπ k)

theorem dualStalkEquiv_muFree {m : ℕ} [(trivialSheaf Y m).IsFinitePresentation] (x : Y)
    (v w : modStalk (trivialSheaf Y m) x) :
    dualStalkEquiv (trivialSheaf Y m) x (stalkHom (muFree Y m) x v) w =
      ∑ k, cGerm x k v * cGerm x k w := by
  set y := stalkHom (TwistFam.oneDualHom Y) x (oneGerm Y x)
  have hc : ∀ k, stalkHom (freeπ k) x v = cGerm x k v • oneGerm Y x := fun k =>
    ((unitStalkEquiv Y x).apply_symm_apply _).symm
  have hk : ∀ k, stalkHom (freeπ k ≫ TwistFam.oneDualHom Y ≫ dualMap (freeπ k)) x v =
      cGerm x k v • stalkHom (dualMap (freeπ k)) x y := fun k =>
    (stalkHom_comp_apply _ _ x v).trans ((stalkHom_comp_apply _ _ x _).trans
      ((congrArg (fun z => stalkHom (dualMap (freeπ k)) x (stalkHom (TwistFam.oneDualHom Y) x z))
        (hc k)).trans ((congrArg (stalkHom (dualMap (freeπ k)) x)
          ((stalkHom (TwistFam.oneDualHom Y) x).map_smul _ _)).trans
          ((stalkHom (dualMap (freeπ k)) x).map_smul _ _))))
  have h1 : stalkHom (muFree Y m) x v = ∑ k, cGerm x k v • stalkHom (dualMap (freeπ k)) x y :=
    (LinearMap.congr_fun (stalkHom_sum _ _ x) v).trans
      ((LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => hk k))
  have h2 : ∀ k, dualStalkEquiv (trivialSheaf Y m) x (stalkHom (dualMap (freeπ k)) x y) w =
      cGerm x k w :=
    fun k => (dualStalkEquiv_stalkHom_dualMap (freeπ k) x y w).trans
      (dualStalkEquiv_oneDualHom x _)
  refine (congrArg (fun z => dualStalkEquiv (trivialSheaf Y m) x z w) h1).trans ?_
  refine (LinearMap.congr_fun (map_sum (dualStalkEquiv (trivialSheaf Y m) x) _ _) w).trans ?_
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  refine (LinearMap.congr_fun ((dualStalkEquiv (trivialSheaf Y m) x).map_smul _ _) w).trans ?_
  exact congrArg (cGerm x k v * ·) (h2 k)

omit [(structureModule Y).IsFinitePresentation] in
theorem sum_cGerm_eGerm_mul {m : ℕ} (x : Y) (i : Fin m) (w : modStalk (trivialSheaf Y m) x) :
    ∑ k, cGerm x k (eGerm x i) * cGerm x k w = cGerm x i w := by
  simp only [cGerm_eGerm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem dualStalkEquiv_muFree_eGerm {m : ℕ} [(trivialSheaf Y m).IsFinitePresentation] (x : Y)
    (v : modStalk (trivialSheaf Y m) x) (i : Fin m) :
    dualStalkEquiv (trivialSheaf Y m) x (stalkHom (muFree Y m) x v) (eGerm x i) = cGerm x i v :=
  (dualStalkEquiv_muFree x v _).trans
    ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (sum_cGerm_eGerm_mul x i v))

/-- `muFree` is an isomorphism on every stalk: the basis goes to the dual basis. -/
theorem bijective_stalkHom_muFree {m : ℕ} [(trivialSheaf Y m).IsFinitePresentation] (x : Y) :
    Function.Bijective (stalkHom (muFree Y m) x) := by
  let Dl := dualStalkEquiv (trivialSheaf Y m) x
  refine ⟨fun v v' h => ?_, fun y => ?_⟩
  · have hc : ∀ i, cGerm x i v = cGerm x i v' := fun i =>
      (dualStalkEquiv_muFree_eGerm x v i).symm.trans
        ((congrArg (fun z => Dl z (eGerm x i)) h).trans (dualStalkEquiv_muFree_eGerm x v' i))
    rw [eq_sum_cGerm x v, eq_sum_cGerm x v']
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]
  · let ℓ : modStalk (trivialSheaf Y m) x →ₗ[ringStalk Y.sheaf x] ringStalk Y.sheaf x :=
      { toFun := Dl y
        map_add' := (Dl y).map_add
        map_smul' := (Dl y).map_smul }
    let v : modStalk (trivialSheaf Y m) x := ∑ k, ℓ (eGerm x k) • eGerm x k
    refine ⟨v, Dl.injective (LinearMap.ext fun w => ?_)⟩
    have hcv : ∀ k, cGerm x k v = ℓ (eGerm x k) := fun k => by
      refine (map_sum (cGerm x k) _ _).trans ?_
      refine (Finset.sum_congr rfl fun j _ => (cGerm x k).map_smul _ _).trans ?_
      simp only [cGerm_eGerm, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have hw : ℓ w = ∑ k, cGerm x k w * ℓ (eGerm x k) := by
      conv_lhs => rw [eq_sum_cGerm x w]
      refine (map_sum ℓ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      exact (ℓ.map_smul _ _).trans (smul_eq_mul _ _)
    refine (dualStalkEquiv_muFree x v w).trans (Eq.trans ?_ hw.symm)
    exact Finset.sum_congr rfl fun k _ => by rw [hcv k, mul_comm]

theorem isIso_muFree {m : ℕ} [(trivialSheaf Y m).IsFinitePresentation] :
    IsIso (muFree Y m) :=
  isIso_of_bijective_stalkHom _ fun x => bijective_stalkHom_muFree x

end Stalk

section Core

open LMLocal

/-- **The local identity**, abstractly: `T` with a basis-like family `e` and coordinates `c`,
`φP : T → F` with `φP(eᵢ) = aᵢ • u` where `u` has annihilator `(g)`, `jP : K → T` landing in
`ker φP`, and `ψ : K^∨ → G` with `G` killed by `g`. Then `Σ aᵢ • ψ(cᵢ ∘ jP) = 0`. This is
`LMLocal.sum_smul_ev_eq_zero_of_smul_eq_zero` transported along `K → Edual a g`. -/
theorem sum_smul_comp_eq_zero {R T F G Km : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G] [AddCommGroup Km] [Module R Km]
    {m : ℕ} (e : Fin m → T) (c : Fin m → T →ₗ[R] R) (he : ∀ v, v = ∑ k, c k v • e k)
    (φP : T →ₗ[R] F) (jP : Km →ₗ[R] T) (hj : ∀ k, φP (jP k) = 0) (u : F) (a : Fin m → R)
    (ha : ∀ i, φP (e i) = a i • u) {g : R} (hg : g ∈ nonZeroDivisors R)
    (hu : ∀ r : R, r • u = 0 → r ∈ Ideal.span {g}) (hG : ∀ w : G, g • w = 0)
    (ψ : Module.Dual R Km →ₗ[R] G) :
    ∑ i, a i • ψ ((c i).comp jP) = 0 := by
  have hmem : ∀ k : Km, (fun i => c i (jP k)) ∈ Edual a g := by
    intro k
    rw [mem_Edual]
    have h0 : (∑ i, a i * c i (jP k)) • u = 0 := by
      have h1 := hj k
      rw [he (jP k), map_sum] at h1
      simp_rw [map_smul, ha, smul_smul] at h1
      rw [← Finset.sum_smul] at h1
      simpa [mul_comm] using h1
    simpa [Ideal.span, Submodule.mem_span_singleton] using hu _ h0
  let θ : Km →ₗ[R] Edual a g :=
    { toFun := fun k => ⟨fun i => c i (jP k), hmem k⟩
      map_add' := fun k k' => Subtype.ext (funext fun i => by simp)
      map_smul' := fun r k => Subtype.ext (funext fun i => by simp) }
  have hθ : ∀ i, (ev a g i).comp θ = (c i).comp jP := fun i => LinearMap.ext fun k => rfl
  let ψ' : E a g →ₗ[R] G := ψ ∘ₗ (LinearMap.lcomp R R θ)
  have h := sum_smul_ev_eq_zero_of_smul_eq_zero a hg hG ψ'
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun f => a i • ψ f) (hθ i).symm

end Core

section Canonical

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open CanSeq

variable {X : Over (Spec (.of ℂ))}

/-- **The canonical `j : 𝒪_X^m → E`**: the dual of `E^∨ = ker(ev) ⊂ 𝒪_X^m`, after
`𝒪_X^m → (𝒪_X^m)^∨` sending the basis to the dual basis (`muFree`). -/
noncomputable def jCan (M : X.left.Modules) {m : ℕ} (s : Fin m → M.sections) :
    trivialSheaf X.left m ⟶ lmE M s :=
  muFree X.left m ≫ dualMap (kernel.ι (evalMap M s))

theorem dualStalkEquiv_jCan (M : X.left.Modules) {m : ℕ} (s : Fin m → M.sections)
    [(structureModule X.left).IsFinitePresentation]
    [(trivialSheaf X.left m).IsFinitePresentation] [(lmDual M s).IsFinitePresentation]
    (x : X.left) (i : Fin m) (k : modStalk (lmDual M s) x) :
    dualStalkEquiv (lmDual M s) x (stalkHom (jCan M s) x (eGerm x i)) k =
      cGerm x i (stalkHom (kernel.ι (evalMap M s)) x k) := by
  have : (kernel (evalMap M s)).IsFinitePresentation := ‹(lmDual M s).IsFinitePresentation›
  refine (congrArg (fun z => dualStalkEquiv (lmDual M s) x z k)
    (stalkHom_comp_apply (muFree X.left m) (dualMap (kernel.ι (evalMap M s))) x _)).trans ?_
  refine (dualStalkEquiv_stalkHom_dualMap (kernel.ι (evalMap M s)) x _ k).trans ?_
  exact (dualStalkEquiv_muFree x _ _).trans (sum_cGerm_eGerm_mul x i _)

/-- `jCan` is `lmIota` precomposed with an automorphism of `𝒪_X^m`. -/
theorem jCan_eq (M : X.left.Modules) {m : ℕ} (s : Fin m → M.sections) :
    jCan M s = (muFree X.left m ≫ (dualSheafFreeIso X.left (Fin m)).hom) ≫ lmIota M s :=
  ((Category.assoc _ _ _).trans
    (congrArg (muFree X.left m ≫ ·) (Iso.hom_inv_id_assoc _ _))).symm

/-- A short exact sequence through `lmIota` gives one through `jCan`, with the same `q`. -/
theorem shortExact_jCan [IsLocallyNoetherian X.left] (M : X.left.Modules) {m : ℕ}
    (s : Fin m → M.sections) {Q : X.left.Modules} (q : lmE M s ⟶ Q) (w : lmIota M s ≫ q = 0)
    (hS : (ShortComplex.mk (lmIota M s) q w).ShortExact) :
    ∃ w' : jCan M s ≫ q = 0, (ShortComplex.mk (jCan M s) q w').ShortExact := by
  have := trivialSheaf_isCoherent X.left m
  have : (trivialSheaf X.left m).IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent _
  have hμ : IsIso (muFree X.left m) := isIso_muFree
  let α : trivialSheaf X.left m ⟶ trivialSheaf X.left m :=
    muFree X.left m ≫ (dualSheafFreeIso X.left (Fin m)).hom
  have hα : IsIso α := @IsIso.comp_isIso _ _ _ _ _ _ _ hμ _
  have w' : jCan M s ≫ q = 0 :=
    (congrArg (· ≫ q) (jCan_eq M s)).trans
      ((Category.assoc _ _ _).trans ((congrArg (α ≫ ·) w).trans comp_zero))
  refine ⟨w', ShortComplex.shortExact_of_iso ?_ hS⟩
  refine ShortComplex.isoMk (asIso α).symm (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (congrArg (inv α ≫ ·) (jCan_eq M s)).trans
      ((IsIso.inv_hom_id_assoc α _).trans (Category.comp_id _).symm)
  · exact (Category.id_comp q).trans (Category.comp_id q).symm

end Canonical

section Relation

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open CanSeq

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] [IsLocallyNoetherian X.left]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L] {t : Γ(L, ⊤)}
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- **The relation on the curve, in generic coordinates.** At the generic point `z` of `C`,
`x = i z`, the stalk of `𝒪_X^m → E → i_* 𝒪_C(K - D)` is the local situation of
`sum_smul_comp_eq_zero` (W1b): the kernel of `𝒪_{X,x} → 𝒪_{C,z}` is `(g)`, the `sᵢ` give
`aᵢ • u`, and `g` kills the stalk of `i_* 𝒪_C(K - D)`. Read in the frames `σA`, `σB` of
`𝒪_C(D)`, `𝒪_C(K - D)`, the identity `Σ π(aᵢ) • cB(bᵢ) = 0` is `Σ ρAᵢ ρBᵢ = 0`. -/
theorem sum_mul_genericCoord_eq_zero (ht : t ≠ 0)
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {m : ℕ} (s : Fin m → (pushedLineBundle L t D).sections)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (σA : MeromorphicSection (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf
      (Sard.RR.rep (curveOf X L t) D))
    (hσA : IsRegularMeromorphicSection _ _ σA)
    (σB : MeromorphicSection (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf
      (Sard.RR.rep (curveOf X L t) (K - D)))
    (hσB : IsRegularMeromorphicSection _ _ σB) :
    ∑ i, genericCoord _ (Sard.RR.rep (curveOf X L t) D) σA hσA ((s i).val (op ⊤)) *
      genericCoord _ (Sard.RR.rep (curveOf X L t) (K - D)) σB hσB
        (((pushedLineBundle L t (K - D)).freeHomEquiv (jCan _ s ≫ φ) i).val (op ⊤)) = 0 := by
  classical
  let i := curveι L t
  let A := Sard.RR.rep (curveOf X L t) D
  let B := Sard.RR.rep (curveOf X L t) (K - D)
  let z : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme := genericPoint _
  let x : X.left := i z
  have hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 ‹_›
  obtain ⟨g, hg, hker⟩ := exists_ker_stalkMap_zeroScheme L t ht z
  -- finite presentation
  have hM := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left m
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hM (evalMap _ s)
  have := hKc
  have : (lmDual _ s).IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent _
  have : (kernel (evalMap (pushedLineBundle L t D) s)).IsFinitePresentation :=
    _root_.isFinitePresentation_of_isCoherent (lmDual _ s)
  have := hT
  have : (trivialSheaf X.left m).IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent _
  have hUc : (structureModule X.left).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have : (structureModule X.left).IsFinitePresentation :=
    _root_.isFinitePresentation_of_isCoherent _
  -- the comparison maps at the generic point of the curve
  let π := (i.stalkMap z).hom
  have hπ : Function.Surjective π := i.stalkMap_surjective z
  let cA := Stacks.Chow.stalkPushforwardComparison i A z
  have hcA : Function.Bijective cA :=
    Stacks.Chow.bijective_stalkPushforwardComparison i A z i.isClosedEmbedding.isInducing
  let cB := Stacks.Chow.stalkPushforwardComparison i B z
  have hcB : Function.Bijective cB :=
    Stacks.Chow.bijective_stalkPushforwardComparison i B z i.isClosedEmbedding.isInducing
  have hc0 : ∀ {N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules},
      Stacks.Chow.stalkPushforwardComparison i N z 0 = 0 := by
    intro N
    have h := Stacks.Chow.stalkPushforwardComparison_add i N z 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := Stacks.Chow.stalkPushforwardComparison i N z 0)
      (by rw [add_zero]; exact h.symm)
  -- the frame of `A` at the generic point
  let vA := genericValue _ A σA
  let vB := genericValue _ B σB
  let ρA : Fin m → _ := fun j => genericCoord _ A σA hσA ((s j).val (op ⊤))
  let bsec : Fin m → (pushedLineBundle L t (K - D)).sections :=
    fun j => (pushedLineBundle L t (K - D)).freeHomEquiv (jCan _ s ≫ φ) j
  let ρB : Fin m → _ := fun j => genericCoord _ B σB hσB ((bsec j).val (op ⊤))
  obtain ⟨u, hu⟩ := hcA.2 vA
  choose a ha using fun j => hπ (ρA j)
  have hgermA : ∀ j, cA (germAt (pushedLineBundle L t D) ⊤ x trivial ((s j).val (op ⊤))) =
      ρA j • vA := fun j =>
    (Stacks.Chow.stalkPushforwardComparison_germ i A z ⊤ trivial _).trans
      (genericCoord_spec _ A σA hσA _)
  have hgermB : ∀ j, cB (germAt (pushedLineBundle L t (K - D)) ⊤ x trivial
      ((bsec j).val (op ⊤))) = ρB j • vB := fun j =>
    (Stacks.Chow.stalkPushforwardComparison_germ i B z ⊤ trivial _).trans
      (genericCoord_spec _ B σB hσB _)
  have hσ : ∀ j, stalkHom (evalMap _ s) x (eGerm x j) = a j • u := by
    intro j
    apply hcA.1
    refine (congrArg cA (stalkHom_freeHomEquiv_symm _ s x j)).trans ?_
    refine (hgermA j).trans ?_
    refine Eq.trans ?_ (Stacks.Chow.stalkPushforwardComparison_smul i A z (a j) u).symm
    change ρA j • vA = π (a j) • cA u
    rw [ha j]
    exact congrArg (ρA j • ·) hu.symm
  have hann : ∀ r : X.left.presheaf.stalk x, r • u = 0 → r ∈ Ideal.span {g} := by
    intro r hr
    have h1 : π r • vA = 0 := by
      rw [← hu]
      exact (Stacks.Chow.stalkPushforwardComparison_smul i A z r u).symm.trans
        ((congrArg cA hr).trans hc0)
    have h2 : π r = 0 := (genericBasisEquiv _ A σA hσA).injective
      (h1.trans (genericBasisEquiv _ A σA hσA).map_zero.symm)
    rw [← hker]
    exact h2
  have hπg : π g = 0 := by
    have : g ∈ RingHom.ker (i.stalkMap z).hom := hker ▸ Ideal.mem_span_singleton_self g
    exact this
  have hG : ∀ w : (pushedLineBundle L t (K - D)).presheaf.stalk x, g • w = 0 := by
    intro w
    apply hcB.1
    refine (Stacks.Chow.stalkPushforwardComparison_smul i B z g w).trans ?_
    refine Eq.trans ?_ hc0.symm
    exact (congrArg (· • cB w) hπg).trans (zero_smul _ _)
  -- the local identity at `x`
  let ι := kernel.ι (evalMap (pushedLineBundle L t D) s)
  let dK := dualStalkEquiv (lmDual (pushedLineBundle L t D) s) x
  let ψ := (stalkHomP φ x) ∘ₗ dK.symm.toLinearMap
  let cP : Fin m → (trivialSheaf X.left m).presheaf.stalk x →ₗ[X.left.presheaf.stalk x]
      X.left.presheaf.stalk x := fun k =>
    { toFun := cGerm x k
      map_add' := (cGerm x k).map_add
      map_smul' := (cGerm x k).map_smul }
  let jP : (lmDual (pushedLineBundle L t D) s).presheaf.stalk x →ₗ[X.left.presheaf.stalk x]
      (trivialSheaf X.left m).presheaf.stalk x := stalkHomP ι x
  have hj : ∀ k, stalkHomP (evalMap _ s) x (jP k) = 0 := fun k =>
    (stalkHom_comp_apply ι (evalMap _ s) x k).symm.trans
      ((congrArg (fun f => stalkHom f x k)
        (kernel.condition (evalMap (pushedLineBundle L t D) s))).trans (stalkHom_eq_zero x k))
  let e : Fin m → (trivialSheaf X.left m).presheaf.stalk x := fun k => eGerm x k
  have he : ∀ v : (trivialSheaf X.left m).presheaf.stalk x, v = ∑ k, cP k v • e k :=
    fun v => eq_sum_cGerm x v
  have hcore := sum_smul_comp_eq_zero e cP he
    (stalkHomP (evalMap _ s) x) jP hj u a hσ hg hann hG ψ
  have hψ : ∀ j, ψ ((cP j).comp jP) =
      germAt (pushedLineBundle L t (K - D)) ⊤ x trivial ((bsec j).val (op ⊤)) := by
    intro j
    have h1 : dK.symm ((cP j).comp jP) = stalkHom (jCan _ s) x (eGerm x j) := by
      apply dK.injective
      rw [LinearEquiv.apply_symm_apply]
      exact LinearMap.ext fun k => (dualStalkEquiv_jCan _ s x j k).symm
    change stalkHom φ x (dK.symm ((cP j).comp jP)) = _
    rw [h1, ← stalkHom_comp_apply]
    have h2 := stalkHom_freeHomEquiv_symm (pushedLineBundle L t (K - D))
      ((pushedLineBundle L t (K - D)).freeHomEquiv (jCan _ s ≫ φ)) x j
    rw [Equiv.symm_apply_apply] at h2
    exact h2
  let gB : Fin m → (pushedLineBundle L t (K - D)).presheaf.stalk x := fun j =>
    germAt (pushedLineBundle L t (K - D)) ⊤ x trivial ((bsec j).val (op ⊤))
  have hsum : ∑ j, a j • gB j = 0 := by
    refine Eq.trans ?_ hcore
    exact Finset.sum_congr rfl fun j _ => congrArg (a j • ·) (hψ j).symm
  let cBadd : (pushedLineBundle L t (K - D)).presheaf.stalk x →+ B.presheaf.stalk z :=
    AddMonoidHom.mk' cB (Stacks.Chow.stalkPushforwardComparison_add i B z)
  have h3 : (∑ j, ρA j * ρB j) • vB = 0 := by
    have h4 := congrArg cBadd hsum
    rw [map_sum, map_zero] at h4
    refine Eq.trans ?_ h4
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = cB (a j • gB j)
    exact (mul_smul _ _ _).trans ((congrArg (ρA j • ·) (hgermB j).symm).trans
      ((congrArg (· • cB (gB j)) (ha j).symm).trans
        (Stacks.Chow.stalkPushforwardComparison_smul i B z (a j) (gB j)).symm))
  exact (genericBasisEquiv _ B σB hσB).injective
    (h3.trans (genericBasisEquiv _ B σB hσB).map_zero.symm)

end Relation

section Setting

open CanSeq

/-- **The canonical sequence through `jCan`**, on every abelian surface of the setting:
`0 → 𝒪_X^h → E_{C,A} → i_* 𝒪_C(K - D) → 0` with first map `jCan` and `q ≠ 0`. The proof is
that of `CanSeq.canonicalSequence_of_cokernelOnCurve` (for `lmIota`), with `CokernelOnCurve` from
the chain behind `KernelsChiZero.canonicalSequence`, then `shortExact_jCan`. -/
theorem exists_shortExact_jCan {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) {L : X.left.Modules}
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hKc : IsCanonicalDivisor (curveOf X L t) K) (hD : IsBasePointFree (curveOf X L t) D)
    (hs : IsLMData L t D s) :
    ∃ (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : jCan _ s ≫ q = 0),
      (ShortComplex.mk (jCan _ s) q w).ShortExact ∧ q ≠ 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hq : CokernelOnCurve X L :=
    cokernelOnCurve_of_class X hdim L (cokernelClass_of_inv X hdim L
      (cokernelClassInv_of_twistMap X hdim L hamp n hh0
        (twistMap_of_family X L (TwistFam.twistFamily X hdim L))))
  obtain ⟨N, hN, hM, hcl, ⟨e⟩⟩ := hq t D K s hKc hD hs
  obtain ⟨hM', hK⟩ := divisorClass_canonical_eq_restriction X hdim L hamp n hh0 t K hKc
  have hNcl : (Stacks.SheafOfModules.picardClass _ _ N hN :
      Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) =
      divisorClass (curveOf X L t) (K - D) := by
    rw [map_sub]; exact eq_sub_of_add_eq (hcl.trans (by exact hK))
  let B := Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) (K - D))
  have hB : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property B.obj :=
    B.property
  have hBcl : Stacks.SheafOfModules.picardClass _ _ B.obj hB =
      divisorClass (curveOf X L t) (K - D) :=
    Stacks.Picard.classOf_picardRepresentative _ _
  obtain ⟨eNB⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ N B.obj hN hB).1
    (hNcl.trans hBcl.symm)
  let Bm : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules := B.obj
  let e' : N ≅ Bm := eNB
  let E2 : cokernel (lmIota _ s) ≅ pushedLineBundle L t (K - D) :=
    e ≪≫ (Scheme.Modules.pushforward (curveι L t)).mapIso e'
  have ht := ne_zero_of_isCurve X L hdim t
  have hmono := mono_lmIota L t ht D s
  obtain ⟨w, hS⟩ := shortExact_cokernel_iso (lmIota _ s) hmono E2
  obtain ⟨w', hS'⟩ := shortExact_jCan _ s _ w hS
  refine ⟨cokernel.π (lmIota _ s) ≫ E2.hom, w', hS', ?_⟩
  have hBag : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 B.obj :=
    B.property.toAlgebraicGeometry
  exact ne_zero_of_epi_of_not_isZero _ hS.epi_g (not_isZero_pushforward (curveι L t) B.obj)

end Setting

section Zero

/-- The components of the zero map `𝒪^m → M` vanish on `⊤`. -/
theorem freeHomEquiv_zero_val {Y : Scheme.{0}} (M : Y.Modules) {m : ℕ} (i : Fin m) :
    ((M.freeHomEquiv (0 : trivialSheaf Y m ⟶ M)) i).val (op ⊤) = 0 := by
  have h := SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (0 : trivialSheaf Y m ⟶ M) i
  rw [Equiv.symm_apply_eq] at h
  refine (congrArg (fun τ : M.sections => τ.val (op ⊤)) h).trans ?_
  refine (SheafOfModules.unitHomEquiv_apply_coe M _ (op ⊤)).trans ?_
  erw [comp_zero]
  rfl

end Zero

section Targets

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {t : Γ(L, ⊤)}
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

variable (L t) in
/-- A global section of `i_* 𝒪_C(D)` as an element of `L(D)`, through the chosen frame. -/
noncomputable def secRR
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (σ : (pushedLineBundle L t D).sections) :
    letI := ffAlg (curveOf X L t)
    rrSpace (curveOf X L t) D :=
  toRR (curveOf X L t) D (σ.val (op ⊤))

/-- **`bᵢ ∈ L(K - D)`**: the `i`-th component of `j ≫ φ : 𝒪_X^m → i_* 𝒪_C(K - D)`, a global
section of `i_* 𝒪_C(K - D)`, read in `L(K - D)`. -/
noncomputable def vPart
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {M : X.left.Modules} {m : ℕ} (j : trivialSheaf X.left m ⟶ M)
    (φ : M ⟶ pushedLineBundle L t (K - D)) (i : Fin m) :
    letI := ffAlg (curveOf X L t)
    rrSpace (curveOf X L t) (K - D) :=
  secRR L t (K - D) ((pushedLineBundle L t (K - D)).freeHomEquiv (j ≫ φ) i)

/-- **`ρ`**, the dimension of the span of the `bᵢ` (the tensor rank of `Σ sᵢ ⊗ bᵢ` when the
`sᵢ` are independent). -/
noncomputable def rhoV
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {M : X.left.Modules} {m : ℕ} (j : trivialSheaf X.left m ⟶ M)
    (φ : M ⟶ pushedLineBundle L t (K - D)) : ℕ :=
  letI := ffAlg (curveOf X L t)
  Module.finrank ℂ (Submodule.span ℂ (Set.range (vPart (D := D) j φ)))

/-- **`Σ sᵢ · bᵢ = 0`** in the function field of `C`, for the canonical `j` (`jCan`): the
relation behind the map from a second homomorphism to the kernel of the Petri map. -/
theorem sum_mul_vPart_eq_zero [IsIntegral X.left] [IsLocallyNoetherian X.left]
    [Stacks.Ample.IsInvertibleModule X.left L] (ht : t ≠ 0)
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {m : ℕ} (s : Fin m → (pushedLineBundle L t D).sections)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) :
    ∑ i, (secRR L t D (s i) :
      Scheme.functionField (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) *
        (vPart (jCan _ s) φ i : _) = 0 := by
  let fA := (frame (curveOf X L t) D).2.2.1
  let fB := (frame (curveOf X L t) (K - D)).2.2.1
  have h := sum_mul_genericCoord_eq_zero ht s φ (frame (curveOf X L t) D).1
    (frame (curveOf X L t) D).2.1 (frame (curveOf X L t) (K - D)).1
    (frame (curveOf X L t) (K - D)).2.1
  calc _ = ∑ i, (fA⁻¹ * genericCoord _ (Sard.RR.rep (curveOf X L t) D)
          (frame (curveOf X L t) D).1 (frame (curveOf X L t) D).2.1 ((s i).val (op ⊤))) *
        (fB⁻¹ * genericCoord _ (Sard.RR.rep (curveOf X L t) (K - D))
          (frame (curveOf X L t) (K - D)).1 (frame (curveOf X L t) (K - D)).2.1
          (((pushedLineBundle L t (K - D)).freeHomEquiv (jCan _ s ≫ φ) i).val (op ⊤))) := rfl
    _ = (fA⁻¹ * fB⁻¹) * ∑ i, genericCoord _ (Sard.RR.rep (curveOf X L t) D)
          (frame (curveOf X L t) D).1 (frame (curveOf X L t) D).2.1 ((s i).val (op ⊤)) *
        genericCoord _ (Sard.RR.rep (curveOf X L t) (K - D))
          (frame (curveOf X L t) (K - D)).1 (frame (curveOf X L t) (K - D)).2.1
          (((pushedLineBundle L t (K - D)).freeHomEquiv (jCan _ s ≫ φ) i).val (op ⊤)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h, mul_zero]

/-- `ρ = 0` exactly when every `bᵢ` vanishes. -/
theorem rhoV_eq_zero_iff_vPart
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {M : X.left.Modules} {m : ℕ} (j : trivialSheaf X.left m ⟶ M)
    (φ : M ⟶ pushedLineBundle L t (K - D)) :
    rhoV (D := D) j φ = 0 ↔ ∀ i, vPart (D := D) j φ i = 0 := by
  let := ffAlg (curveOf X L t)
  let : AddCommGroup
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.functionField :=
    Ring.toAddCommGroup
  let : Module.IsTorsionFree ℂ (rrSpace (curveOf X L t) (K - D)) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have hfin : Module.Finite ℂ (Submodule.span ℂ (Set.range (vPart (D := D) j φ))) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  unfold rhoV
  exact Submodule.finrank_eq_zero.trans (Submodule.span_eq_bot.trans Set.forall_mem_range)

/-- `ρ = 0` exactly when `j ≫ φ = 0`. -/
theorem rhoV_eq_zero_iff_comp
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {M : X.left.Modules} {m : ℕ} (j : trivialSheaf X.left m ⟶ M)
    (φ : M ⟶ pushedLineBundle L t (K - D)) :
    rhoV (D := D) j φ = 0 ↔ j ≫ φ = 0 := by
  let := ffAlg (curveOf X L t)
  let Q := pushedLineBundle L t (K - D)
  have h2 : ∀ i, vPart (D := D) j φ i = 0 ↔ (Q.freeHomEquiv (j ≫ φ) i).val (op ⊤) = 0 :=
    fun i => (toRR (curveOf X L t) (K - D)).map_eq_zero_iff
  rw [rhoV_eq_zero_iff_vPart]
  simp only [h2]
  constructor
  · intro h
    apply Q.freeHomEquiv.injective
    funext i
    exact Scheme.Modules.sections_ext_of_eval_top
      ((h i).trans (freeHomEquiv_zero_val Q i).symm)
  · intro h i
    exact (congrArg (fun f => (Q.freeHomEquiv f i).val (op ⊤)) h).trans
      (freeHomEquiv_zero_val Q i)

attribute [local instance] AlgebraicGeometry.modulesLinear in
/-- **`ρ = 0` exactly on the multiples of `q`**, for any `j` that makes
`0 → 𝒪_X^m → M → i_* 𝒪_C(K - D) → 0` exact with quotient `q`. -/
theorem rhoV_eq_zero_iff [GrpObj X] [IsAbelianVariety ℂ X]
    [IsLocallyNoetherian X.left] [Stacks.Ample.IsInvertibleModule X.left L]
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {M : X.left.Modules} {m : ℕ} (j : trivialSheaf X.left m ⟶ M)
    (q : M ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : M ⟶ pushedLineBundle L t (K - D)) :
    rhoV (D := D) j φ = 0 ↔ ∃ c : ℂ, φ = c • q := by
  rw [rhoV_eq_zero_iff_comp]
  constructor
  · exact KernelsChiZero.eq_smul_of_comp_eq_zero t (K - D) j q w hS φ
  · rintro ⟨c, rfl⟩
    rw [Linear.comp_smul, w, smul_zero]

attribute [local instance] AlgebraicGeometry.modulesLinear in
/-- **`ρ ≥ 2`** for a `φ` that is not a multiple of `q`, the sequence being the one through
`jCan` and the `sᵢ` independent in `L(D)`: a `ρ = 1` would give `(Σ cᵢ sᵢ) · b = 0`. -/
theorem two_le_rhoV [GrpObj X] [IsAbelianVariety ℂ X]
    [IsLocallyNoetherian X.left] [Stacks.Ample.IsInvertibleModule X.left L] (ht : t ≠ 0)
    {D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    {m : ℕ} (s : Fin m → (pushedLineBundle L t D).sections)
    (hind : letI := ffAlg (curveOf X L t); LinearIndependent ℂ fun i => secRR L t D (s i))
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : jCan _ s ≫ q = 0)
    (hS : (ShortComplex.mk (jCan _ s) q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    2 ≤ rhoV (D := D) (jCan _ s) φ := by
  let := ffAlg (curveOf X L t)
  let : AddCommGroup
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.functionField :=
    Ring.toAddCommGroup
  have h0 : rhoV (D := D) (jCan _ s) φ ≠ 0 := fun h =>
    let ⟨c, hc⟩ := (rhoV_eq_zero_iff _ q w hS φ).1 h
    hφ c hc
  by_contra hlt
  have h1 : rhoV (D := D) (jCan _ s) φ ≤ 1 := by omega
  let V := Submodule.span ℂ (Set.range (vPart (D := D) (jCan _ s) φ))
  have hfin : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hfree : Module.Free ℂ V := Module.Free.of_divisionRing ℂ V
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h1
  choose c hc using fun i =>
    hv ⟨vPart (D := D) (jCan _ s) φ i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hb : ∀ i, (vPart (D := D) (jCan _ s) φ i : Scheme.functionField
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) =
      c i • (((v : rrSpace (curveOf X L t) (K - D))) : _) := fun i => by
    have h := congrArg (fun y : V => ((y : rrSpace (curveOf X L t) (K - D)) : Scheme.functionField
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)) (hc i)
    simp only [Submodule.coe_smul] at h
    exact h.symm
  have hsum : (∑ i, c i • (secRR L t D (s i) : Scheme.functionField
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)) *
      ((v : rrSpace (curveOf X L t) (K - D)) : _) = 0 := by
    rw [Finset.sum_mul]
    refine Eq.trans ?_ (sum_mul_vPart_eq_zero ht s φ)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb i, smul_mul_assoc, mul_smul_comm]
  apply h0
  rw [rhoV_eq_zero_iff_vPart]
  intro i
  apply Subtype.ext
  refine (hb i).trans ?_
  rcases mul_eq_zero.1 hsum with h | h
  · have h' : ∑ i, c i • secRR L t D (s i) = 0 := by
      apply Subtype.ext
      simpa using h
    have hc0 := linearIndependent_iff'.1 hind Finset.univ c h' i (Finset.mem_univ i)
    rw [hc0, zero_smul]
    rfl
  · rw [h, smul_zero]
    rfl

end Targets

end AbelianPetri.Rank.HomToPetri
