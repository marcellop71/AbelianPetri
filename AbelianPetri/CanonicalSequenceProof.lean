/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.BogomolovProof
import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
import StacksFrontier.AlgebraicGeometry.Modules.DualFreeFinite
import StacksFrontier.AlgebraicGeometry.Modules.DualBiproduct

/-!
# The canonical sequence, up to its cokernel on the curve

`ι : 𝒪_X^h → E_{C,A}` is the dual of `E^∨ ⊂ 𝒪_X^h` (`lmIota`), and it is a monomorphism
(`mono_lmIota`: every stalk of `𝒪^h` is torsion modulo `E^∨`, since multiplication by `t` kills
`i_*A`; a dual map is mono when the source has a nonzero multiple in the image at each stalk,
`mono_dualMap_of_smul`). `χ(coker ι) = n - deg A` (`chi_cokernel_lmIota`). If its cokernel is
`i_*N` with `N` invertible and `[N] + [A] = [L|_C]` (`CokernelOnCurve`, classically
`𝓔xt¹(i_*A, 𝒪_X) ≅ i_*(A^∨ ⊗ L|_C)`), then `N ≅ 𝒪_C(K - D)` (G1) and
`0 → 𝒪^h → E → i_*𝒪_C(K - D) → 0` is the canonical sequence
(`canonicalSequence_of_cokernelOnCurve`). `SurfaceBackground50`, `mainTheorem_of_50`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option synthInstance.maxHeartbeats 200000

/-- The tensor product sheaf as a monoidal structure (as in `CanonicalMapProof.lean`). -/
noncomputable local instance canseqModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace CanSeq

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

section Stalk

variable {X : Scheme.{0}}

theorem stalkHom_add {F G : X.Modules} (f g : F ⟶ G) (x : X) :
    stalkHom (f + g) x = stalkHom f x + stalkHom g x := by
  refine linearMap_ext fun W hxW t => ?_
  refine (stalkHom_germAt (f + g) x W hxW t).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (stalkHom_germAt f x W hxW t).symm
    (stalkHom_germAt g x W hxW t).symm)
  exact germAt_add (Rc := X.sheaf) G hxW _ _

theorem stalkHom_sum {F G : X.Modules} {ι : Type*} (s : Finset ι) (f : ι → (F ⟶ G)) (x : X) :
    stalkHom (∑ k ∈ s, f k) x = ∑ k ∈ s, stalkHom (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stalkHom_zero (E := F) (F := G) x
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, stalkHom_add, ih]

/-- The coordinate projections of `𝒪_X^h`. -/
noncomputable def freeπ0 {h : ℕ} (k : Fin h) :
    (SheafOfModules.free (R := X.ringCatSheaf) (Fin h) : X.Modules) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  Sigma.desc fun k' => if k' = k then 𝟙 _ else 0

theorem sum_freeπ0_ιFree {h : ℕ} :
    (∑ k : Fin h, freeπ0 (X := X) k ≫ SheafOfModules.ιFree k) = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun k' => ?_
  refine (Preadditive.comp_sum _ _ _).trans ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine (Finset.sum_eq_single k' (fun b _ hb => ?_) (fun h' => absurd (Finset.mem_univ k') h')).trans ?_
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ SheafOfModules.ιFree b) (Sigma.ι_desc _ k')).trans ?_
    rw [if_neg (fun h' => hb h'.symm)]
    exact zero_comp
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ SheafOfModules.ιFree k') (Sigma.ι_desc _ k')).trans ?_
    rw [if_pos rfl]
    exact Category.id_comp _

/-- The coordinate projections of `𝒪_X^h`, at the `X.Modules` spelling. -/
noncomputable def freeπ {h : ℕ} (k : Fin h) :
    trivialSheaf X h ⟶ SheafOfModules.unit X.ringCatSheaf := freeπ0 k

/-- The coordinate inclusions of `𝒪_X^h`, at the `X.Modules` spelling. -/
noncomputable def freeι {h : ℕ} (k : Fin h) :
    SheafOfModules.unit X.ringCatSheaf ⟶ trivialSheaf X h := SheafOfModules.ιFree k

theorem sum_freeπ_ιFree {h : ℕ} :
    (∑ k : Fin h, freeπ (X := X) k ≫ freeι k : trivialSheaf X h ⟶ trivialSheaf X h) = 𝟙 _ :=
  sum_freeπ0_ιFree

/-- **The dual of `j` is a monomorphism** as soon as every element of a stalk of the target has a
nonzero multiple in the image of `j` (on an integral scheme: `Hom(-, 𝒪)` kills torsion). -/
theorem mono_dualMap_of_smul [IsIntegral X] {F V : X.Modules} [F.IsFinitePresentation]
    [V.IsFinitePresentation] (j : F ⟶ V)
    (H : ∀ (x : X) (v : modStalk V x), ∃ r : ringStalk X.sheaf x, r ≠ 0 ∧
      ∃ m : modStalk F x, stalkHom j x m = r • v) : Mono (dualMap j) := by
  have hinj : ∀ x : X, Function.Injective (stalkHom (dualMap j) x) := by
    intro x
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    let ψ := dualStalkEquiv V x φ
    have hψ : ψ = 0 := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨r, hr, m, hm⟩ := H x v
      have h1 := dualStalkEquiv_stalkHom_dualMap j x φ m
      have h0 : dualStalkEquiv F x (stalkHom (dualMap j) x φ) = 0 := by
        rw [hφ]; exact map_zero _
      have h1' : ψ (stalkHom j x m) = 0 := by rw [← h1, h0]; rfl
      let r' : X.presheaf.stalk x := r
      have h2 : ψ (stalkHom j x m) = r' * ψ v := by rw [hm]; exact ψ.map_smul r' v
      have h3 : r' * ψ v = 0 := h2.symm.trans h1'
      exact (mul_eq_zero.1 h3).resolve_left hr
    exact (LinearEquiv.map_eq_zero_iff (dualStalkEquiv V x)).1 hψ
  refine (AlgebraicGeometry.SheafOfModules.mono_iff_injective_stalkMap
    (O := structureSheaf X.sheaf) (dualMap j)).2 fun x a b hab => hinj x ?_
  exact (stalkMap_apply_eq_stalkHom (dualMap j) x a).symm.trans
    (hab.trans (stalkMap_apply_eq_stalkHom (dualMap j) x b))

theorem unitStalkEquiv_apply (x : X) (r : ringStalk X.sheaf x) :
    unitStalkEquiv X x r = r • oneGerm X x := rfl

/-- **Torsion of the cokernel**: if a monomorphism `ρ : M → 𝒪_X` is killed by every map
`𝒪_X → P`, then every element of a stalk of `𝒪_X^h` has a nonzero multiple in the stalk of
`ker(ev : 𝒪_X^h → P)`. -/
theorem exists_smul_mem_kernel [IsIntegral X] {h : ℕ} {P M : X.Modules}
    (ev : trivialSheaf X h ⟶ P)
    (ρ : M ⟶ SheafOfModules.unit X.ringCatSheaf) (hρm : Mono ρ)
    (hρ : ∀ g : SheafOfModules.unit X.ringCatSheaf ⟶ P, ρ ≫ g = 0)
    (x : X) (m₀ : modStalk M x) (hm₀ : m₀ ≠ 0)
    (v : modStalk (trivialSheaf X h) x) :
    ∃ r : ringStalk X.sheaf x, r ≠ 0 ∧
      ∃ m : modStalk (kernel ev) x, stalkHom (kernel.ι ev) x m = r • v := by
  let τ := stalkHom ρ x m₀
  have hτ : τ ≠ 0 := fun h0 =>
    hm₀ (injective_stalkHom ρ hρm x (h0.trans (map_zero (stalkHom ρ x)).symm))
  let r : ringStalk X.sheaf x := (unitStalkEquiv X x).symm τ
  have hrτ : τ = r • oneGerm X x := ((unitStalkEquiv X x).apply_symm_apply τ).symm
  have hr : r ≠ 0 := fun h0 => hτ (by rw [hrτ, h0, zero_smul])
  let μ : Fin h → (M ⟶ kernel ev) := fun k =>
    kernel.lift ev (ρ ≫ freeι k) ((Category.assoc _ _ _).trans (hρ _))
  let e : Fin h → modStalk (trivialSheaf X h) x := fun k =>
    stalkHom (freeι k) x (oneGerm X x)
  have hμ : ∀ k, stalkHom (kernel.ι ev) x (stalkHom (μ k) x m₀) = r • e k := by
    intro k
    have e1 : μ k ≫ kernel.ι ev = ρ ≫ freeι k := kernel.lift_ι _ _ _
    calc stalkHom (kernel.ι ev) x (stalkHom (μ k) x m₀)
        = stalkHom (μ k ≫ kernel.ι ev) x m₀ :=
          (LinearMap.congr_fun (stalkHom_comp (μ k) (kernel.ι ev) x) m₀).symm
      _ = stalkHom (ρ ≫ freeι k) x m₀ := congrArg (fun f => stalkHom f x m₀) e1
      _ = stalkHom (freeι k) x τ :=
          LinearMap.congr_fun (stalkHom_comp ρ (freeι k) x) m₀
      _ = stalkHom (freeι k) x (r • oneGerm X x) := congrArg _ hrτ
      _ = r • e k := map_smul _ _ _
  let c : Fin h → ringStalk X.sheaf x := fun k =>
    (unitStalkEquiv X x).symm (stalkHom (freeπ k) x v)
  have hc : ∀ k, stalkHom (freeπ k) x v = c k • oneGerm X x := fun k =>
    ((unitStalkEquiv X x).apply_symm_apply _).symm
  have hv : v = ∑ k, c k • e k := by
    calc v = stalkHom (𝟙 (trivialSheaf X h)) x v := (LinearMap.congr_fun (stalkHom_id _ x) v).symm
      _ = stalkHom (∑ k : Fin h, freeπ (X := X) k ≫ freeι k : trivialSheaf X h ⟶ trivialSheaf X h) x v :=
          congrArg (fun f => stalkHom f x v) (sum_freeπ_ιFree (X := X) (h := h)).symm
      _ = ∑ k : Fin h, stalkHom (freeπ (X := X) k ≫ freeι k) x v :=
          (LinearMap.congr_fun (stalkHom_sum _ _ x) v).trans (LinearMap.sum_apply _ _ _)
      _ = ∑ k, c k • e k := Finset.sum_congr rfl fun k _ =>
          (LinearMap.congr_fun (stalkHom_comp _ _ x) v).trans
            ((congrArg (stalkHom (freeι k) x) (hc k)).trans (map_smul _ _ _))
  refine ⟨r, hr, ∑ k, c k • stalkHom (μ k) x m₀, ?_⟩
  calc stalkHom (kernel.ι ev) x (∑ k, c k • stalkHom (μ k) x m₀)
      = ∑ k, stalkHom (kernel.ι ev) x (c k • stalkHom (μ k) x m₀) := map_sum _ _ _
    _ = ∑ k, c k • (r • e k) := Finset.sum_congr rfl fun k _ =>
        (map_smul _ _ _).trans (congrArg _ (hμ k))
    _ = r • ∑ k, c k • e k := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = r • v := congrArg _ hv.symm

end Stalk


section Iota

theorem mono_comp' {C : Type*} [Category C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (hf : Mono f)
    (hg : Mono g) : Mono (f ≫ g) := mono_comp f g

theorem mono_iso_hom {C : Type*} [Category C] {A B : C} (e : A ≅ B) : Mono e.hom := inferInstance

theorem mono_iso_inv {C : Type*} [Category C] {A B : C} (e : A ≅ B) : Mono e.inv := inferInstance

/-- **`ι : 𝒪_X^h → E_{C,A}`**: the dual of the inclusion `E^∨ = ker(𝒪_X^h → M) ⊂ 𝒪_X^h`,
after `(𝒪_X^h)^∨ ≅ 𝒪_X^h` (`dualSheafFreeIso`). -/
noncomputable def lmIota {X : Over (Spec (.of ℂ))} (M : X.left.Modules) {h : ℕ}
    (s : Fin h → M.sections) : trivialSheaf X.left h ⟶ lmE M s :=
  (dualSheafFreeIso X.left (Fin h)).inv ≫ dualMap (kernel.ι (evalMap M s))

/-- **Multiplication by `t`**, `L^{-1} → 𝒪_X`: a monomorphism, with nonzero stalks, killed by
every map `𝒪_X → i_* A'` from a module on `C = Z(t)` (`mulSection`, `mulSection_comp_eq_zero`). -/
theorem exists_mulSection (X : Over (Spec (.of ℂ))) [IsIntegral X.left] (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    ∃ (M : X.left.Modules) (ρ : M ⟶ SheafOfModules.unit X.left.ringCatSheaf), Mono ρ ∧
      (∀ x : X.left, ∃ m : modStalk M x, m ≠ 0) ∧
      ∀ (A' : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
        (g : SheafOfModules.unit X.left.ringCatSheaf ⟶ (Scheme.Modules.pushforward
          (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι).obj A'),
        ρ ≫ g = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (Opposite.op ⊤) = t :=
    ⟨_, Stacks.SheafOfModules.sectionsOfTop_eval_top L t⟩
  have hs := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L s ht
  have hLag : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hIag : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 (invL X L) := inferInstance
  have hIst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property (invL X L) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hIag
  refine ⟨invL X L, mulSection L s (invL X L) (invLTensorIso X L), ?_, ?_, ?_⟩
  · obtain ⟨_, hS⟩ := AlgebraicGeometry.shortExact_zeroScheme_twist_of_isRegularSection
      X.left L s hs (invL X L)
    exact mono_comp' _ _ hS.mono_f (mono_iso_hom _)
  · intro x
    obtain ⟨e⟩ := Stacks.InvertibleStalk.nonempty_linearEquiv_stalk (invL X L) x
    refine ⟨e.symm 1, fun h0 => one_ne_zero (e.symm.injective (h0.trans (map_zero _).symm))⟩
  · intro A' g
    exact mulSection_comp_eq_zero L s hs (invL X L) (invLTensorIso X L) A' g

/-- **`ι` is a monomorphism**: `Hom(-, 𝒪_X)` of `E^∨ ⊂ 𝒪_X^h`, whose cokernel `i_* A` is killed
by `t`, is injective. -/
theorem mono_lmIota {X : Over (Spec (.of ℂ))} [IsIntegral X.left] [IsLocallyNoetherian X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) {h : ℕ} (s : Fin h → (pushedLineBundle L t D).sections) :
    Mono (lmIota _ s) := by
  obtain ⟨M, ρ, hρm, hM, hρ⟩ := exists_mulSection X L t ht
  have hMc := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left h
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hMc (evalMap _ s)
  have : (kernel (evalMap (pushedLineBundle L t D) s)).IsFinitePresentation :=
    _root_.isFinitePresentation_of_isCoherent (lmDual _ s)
  have hd : Mono (dualMap (kernel.ι (evalMap (pushedLineBundle L t D) s))) :=
    mono_dualMap_of_smul _ fun x v => by
      obtain ⟨m₀, hm₀⟩ := hM x
      exact exists_smul_mem_kernel (evalMap _ s) ρ hρm (fun g => hρ _ g) x m₀ hm₀ v
  exact mono_comp' _ _ (mono_iso_inv _) hd

end Iota


section Reduction

theorem shortExact_cokernel_iso {C : Type*} [Category C] [Abelian C] {A B Q : C} (f : A ⟶ B)
    (hf : Mono f) (e : cokernel f ≅ Q) :
    ∃ w : f ≫ (cokernel.π f ≫ e.hom) = 0,
      (ShortComplex.mk f (cokernel.π f ≫ e.hom) w).ShortExact := by
  have w : f ≫ (cokernel.π f ≫ e.hom) = 0 := by simp
  refine ⟨w, ?_⟩
  have hex : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).Exact :=
    ShortComplex.exact_cokernel f
  let φ : ShortComplex.mk f (cokernel.π f) (cokernel.condition f) ≅
      ShortComplex.mk f (cokernel.π f ≫ e.hom) w :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)
  exact { exact := (ShortComplex.exact_iff_of_iso φ).1 hex
          mono_f := hf
          epi_g := epi_comp _ _ }

theorem ne_zero_of_epi_of_not_isZero {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {A Q : C} (g : A ⟶ Q) (hg : Epi g) (hQ : ¬ IsZero Q) : g ≠ 0 := by
  intro h0
  refine hQ ((IsZero.iff_id_eq_zero Q).2 ?_)
  exact (cancel_epi g).1 (by rw [Category.comp_id, h0, comp_zero])

local notation "stk" => Stacks.ModuleSkyscraper.modulesStalkFunctor

/-- **`i_* B ≠ 0`** for `B` invertible on a nonempty closed subscheme. -/
theorem not_isZero_pushforward {Y C : Scheme.{0}} (i : C ⟶ Y) [IsClosedImmersion i]
    [Nonempty C] (B : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 B] :
    ¬ IsZero ((Scheme.Modules.pushforward i).obj B) := by
  intro hz
  let z : C := Classical.arbitrary C
  obtain ⟨e⟩ := nonempty_stalk_pushforward_equiv i B z
  have h1 : IsZero ((stk Y (i z)).obj ((Scheme.Modules.pushforward i).obj B)) :=
    Functor.map_isZero _ hz
  have hsub : Subsingleton ((stk Y (i z)).obj ((Scheme.Modules.pushforward i).obj B)) :=
    (ModuleCat.isZero_iff_subsingleton).1 h1
  have hq : Subsingleton (Y.presheaf.stalk (i z) ⧸ RingHom.ker (i.stalkMap z).hom) :=
    e.symm.toEquiv.subsingleton
  have hker : (1 : Y.presheaf.stalk (i z)) ∈ RingHom.ker (i.stalkMap z).hom :=
    (Ideal.Quotient.eq_zero_iff_mem).1 (Subsingleton.elim _ _)
  rw [RingHom.mem_ker, map_one] at hker
  exact one_ne_zero hker

end Reduction


section Setting

open Stacks.Zeta

/-- **The remaining gap** (`𝓔xt¹(i_*A, 𝒪_X) ≅ i_*(A^∨ ⊗ L|_C)`, in the form needed): the cokernel
of `ι = (E^∨ ⊂ 𝒪_X^h)^∨ : 𝒪_X^h → E_{C,A}` is `i_* N` for an invertible `N` on `C` with
`[N] + [A] = [L|_C]`. -/
def CokernelOnCurve (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    IsLMData L t D s →
    ∃ (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules)
      (hN : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property N)
      (hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L)),
      (Stacks.SheafOfModules.picardClass _ _ N hN :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) +
          divisorClass (curveOf X L t) D =
        (Stacks.SheafOfModules.picardClass _ _ _ hM :
          Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) ∧
      Nonempty (cokernel (lmIota _ s) ≅ (Scheme.Modules.pushforward (curveι L t)).obj N)

/-- **`CanonicalSequence` from `CokernelOnCurve`** in the setting: `ι` is a monomorphism
(`mono_lmIota`), its cokernel is `i_* N` with `[N] = [L|_C] - [D] = [K - D]` (G1,
`divisorClass_canonical_eq_restriction`), so `N ≅ 𝒪_C(K - D)` and the cokernel map is the
canonical map, onto `pushedLineBundle L t (K - D) ≠ 0`. -/
theorem canonicalSequence_of_cokernelOnCurve (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hq : CokernelOnCurve X L) : P315.CanonicalSequence X L := by
  intro t _ _ _ _ D K s hKc hD hs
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
  refine ⟨h0 (curveOf X L t) D, lmIota _ s, cokernel.π (lmIota _ s) ≫ E2.hom, w, hS, ?_⟩
  have hBag : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 B.obj :=
    B.property.toAlgebraicGeometry
  have : IsIntegral (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    inferInstance
  exact ne_zero_of_epi_of_not_isZero _ hS.epi_g (not_isZero_pushforward (curveι L t) B.obj)

end Setting


section Numerics

open Stacks.Zeta

/-- **`χ(coker ι) = n - deg A`**: additivity on `0 → 𝒪_X^h → E → coker ι → 0`, with
`χ(E) = n - deg A` (`chi_lmE`) and `χ(𝒪_X) = 0`. -/
theorem chi_cokernel_lmIota (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hχ : chi X L = n) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) :
    chi X (cokernel (lmIota _ s)) = n - divDeg D := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have ht := ne_zero_of_isCurve X L hdim t
  obtain ⟨w, hS⟩ := shortExact_cokernel_iso (lmIota _ s) (mono_lmIota L t ht D s) (Iso.refl _)
  have hM := pushedCoherent X L t D
  have hT := trivialSheaf_isCoherent X.left (h0 (curveOf X L t) D)
  have hKc : (lmDual _ s).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hT hM (evalMap _ s)
  have hEc : (lmE _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.ReflexiveEquivalence.isCoherent_dualSheaf _ _ _ hKc
  have hQc : (cokernel (lmIota _ s)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hT hEc (lmIota _ s)
  have hadd := chi_add_of_shortExact hS hT hEc hQc
  have hE := chi_lmE X hdim L hamp n hχ t D s hepi
  have hO : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := chiStructureZero X hdim L hamp
  have hTr := chi_trivialSheaf (X := X) (h0 (curveOf X L t) D)
  rw [hO, mul_zero] at hTr
  change chi X (lmE _ s) = chi X (trivialSheaf X.left _) + chi X (cokernel (lmIota _ s)) at hadd
  rw [hTr, zero_add] at hadd
  rw [← hadd, hE]

/-- **Numerical check of the target**: `χ(coker ι) = χ(i_* 𝒪_C(K - D))` for `K` numerically
canonical (`g = n + 1`, `deg K = 2g - 2`, Riemann–Roch on `C`). -/
theorem chi_cokernel_lmIota_eq (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hχ : chi X L = n) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hepi : Epi (evalMap _ s)) (hK : IsCanonicalDivisor (curveOf X L t) K) :
    chi X (cokernel (lmIota _ s)) = chi X (pushedLineBundle L t (K - D)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have ht := ne_zero_of_isCurve X L hdim t
  have hO : ChiStructureZero X := chiStructureZero X hdim L hamp
  have hg := (adjunction_of X hdim L hamp n hO hχ t ht inferInstance).2
  rw [chi_cokernel_lmIota X hdim L hamp n hχ t D s hepi, chi_pushedLineBundle L t (K - D),
    divDeg_sub, hK.1, hg]
  push_cast
  ring

end Numerics

end CanSeq
end AbelianPetri

namespace AbelianPetri

/-- The 3 named statements left: `ChiEndFormula`, `CokernelOnCurve` (in place of
`CanonicalSequence`), chapter 1. -/
def SurfaceBackground50 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Bogo.ChiEndFormula X L ∧ CanSeq.CokernelOnCurve X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from 3 named statements**, the canonical sequence reduced to its
cokernel on the curve. -/
theorem mainTheorem_of_50
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground50 X L n) :
    MainTheorem :=
  mainTheorem_of_49 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hC, hq, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hC, CanSeq.canonicalSequence_of_cokernelOnCurve X hdim L hamp n hh0 hq, h1⟩

end AbelianPetri
