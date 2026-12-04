/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge
import AbelianPetri.Petri.PullMulComp
import AbelianPetri.Petri.PetriModel
import AbelianPetri.Petri.PetriPairing
import AbelianPetri.Petri.PetriSplit
import AbelianPetri.Petri.PetriRank
import AbelianPetri.Petri.PetriAssemble
import AbelianPetri.Petri.PetriGeneral

/-!
# `KernelMulModelHolds` from the coherence of the comparison along a composite

* `PullCompMul` (step 4, proved below): for `Y'' -h→ Y' -f→ Y`, the comparisons
  `pbTensorObj` along `f`, `h` and `h ≫ f` are compatible with `Scheme.Modules.pullbackComp`,
  on products of global sections.
* `kernelMulModelHolds : PullCompMul → KernelMulModelHolds` (proved): steps 1, 2, 3, 5.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct Matrix

namespace AbelianPetri
namespace Sard
namespace KernelMul

open PullMul Stacks.Zeta

/-! ### Sections of morphisms of modules -/

section Sections

variable {Z : Scheme.{0}}

theorem app_comp {M N K : Z.Modules} (a : M ⟶ N) (b : N ⟶ K) (x : Γ(M, ⊤)) :
    (a ≫ b).app ⊤ x = b.app ⊤ (a.app ⊤ x) := rfl

theorem app_id (M : Z.Modules) (x : Γ(M, ⊤)) : (𝟙 M : M ⟶ M).app ⊤ x = x := rfl

theorem iso_hom_inv {M N : Z.Modules} (e : M ≅ N) (x : Γ(M, ⊤)) :
    e.inv.app ⊤ (e.hom.app ⊤ x) = x := by
  rw [← app_comp, e.hom_inv_id, app_id]

theorem iso_inv_hom {M N : Z.Modules} (e : M ≅ N) (x : Γ(N, ⊤)) :
    e.hom.app ⊤ (e.inv.app ⊤ x) = x := by
  rw [← app_comp, e.inv_hom_id, app_id]

theorem app_add {M N : Z.Modules} (a : M ⟶ N) (x y : Γ(M, ⊤)) :
    a.app ⊤ (x + y) = a.app ⊤ x + a.app ⊤ y :=
  (a.app ⊤).hom.map_add x y

theorem app_zero {M N : Z.Modules} (a : M ⟶ N) : a.app ⊤ (0 : Γ(M, ⊤)) = 0 :=
  (a.app ⊤).hom.map_zero

theorem app_smul {M N : Z.Modules} (a : M ⟶ N) (r : Γ(Z, ⊤)) (x : Γ(M, ⊤)) :
    a.app ⊤ (r • x) = r • a.app ⊤ x :=
  (a.val.app (op ⊤)).hom.map_smul r x

/-- The sections of an isomorphism, as an additive equivalence. -/
noncomputable def isoAdd {M N : Z.Modules} (e : M ≅ N) : Γ(M, ⊤) ≃+ Γ(N, ⊤) where
  toFun x := e.hom.app ⊤ x
  invFun y := e.inv.app ⊤ y
  left_inv := iso_hom_inv e
  right_inv := iso_inv_hom e
  map_add' := app_add e.hom

theorem tmul_add_aux {R : Type} [CommRing R] (M N : ModuleCat.{0} R) (m : M) (n n' : N) :
    m ⊗ₜ[R] (n + n') = m ⊗ₜ[R] n + m ⊗ₜ[R] n' :=
  TensorProduct.tmul_add m n n'

theorem mulSec_add_right (L N : Z.Modules) (m : Γ(L, ⊤)) (n n' : Γ(N, ⊤)) :
    mulSec L N m (n + n') = mulSec L N m n + mulSec L N m n' := by
  unfold mulSec
  exact (congrArg (fun z => (PresheafOfModules.tensorSheafUnit L N).app (op ⊤) z)
    (tmul_add_aux (L.val.obj (op ⊤)) (N.val.obj (op ⊤)) m n n')).trans
    (map_add ((PresheafOfModules.tensorSheafUnit L N).app (op ⊤)).hom _ _)

theorem tmul_smul_aux {R : Type} [CommRing R] (M N : ModuleCat.{0} R) (r : R) (m : M) (n : N) :
    m ⊗ₜ[R] (r • n) = r • (m ⊗ₜ[R] n) :=
  TensorProduct.tmul_smul r m n

theorem mulSec_smul_right (L N : Z.Modules) (m : Γ(L, ⊤)) (r : Γ(Z, ⊤)) (n : Γ(N, ⊤)) :
    mulSec L N m (r • n) = r • mulSec L N m n := by
  unfold mulSec
  exact (congrArg (fun z => (PresheafOfModules.tensorSheafUnit L N).app (op ⊤) z)
        (tmul_smul_aux (L.val.obj (op ⊤)) (N.val.obj (op ⊤)) r m n)).trans
        (map_smul ((PresheafOfModules.tensorSheafUnit L N).app (op ⊤)).hom _ _)

theorem mulSec_eq (L N : Z.Modules) (m : Γ(L, ⊤)) (n : Γ(N, ⊤)) :
    PetriPairing.mulSec L N m n = mulSec L N m n := rfl

end Sections

/-! ### Naturality of pullback of sections -/

section Nat

variable {Y'' Y' Y : Scheme.{0}}

theorem pbs_nat (f : Y' ⟶ Y) {M N : Y.Modules} (b : M ⟶ N) (x : Γ(M, ⊤))
    (h : (⊤ : Y'.Opens) ≤ f ⁻¹ᵁ ⊤) :
    pullbackSectionHom f N ⊤ ⊤ h (b.app ⊤ x) =
      ((Scheme.Modules.pullback f).map b).app ⊤ (pullbackSectionHom f M ⊤ ⊤ h x) := by
  rw [pbs_top, pbs_top]
  exact congrArg (fun k => Scheme.Modules.Hom.app k ⊤ x)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality b)

theorem pc_nat (h : Y'' ⟶ Y') (f : Y' ⟶ Y) {M N : Y.Modules} (c : M ⟶ N)
    (z : Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback f).obj M), ⊤)) :
    ((Scheme.Modules.pullbackComp h f).hom.app N).app ⊤
        (((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback f).map c)).app ⊤ z) =
      ((Scheme.Modules.pullback (h ≫ f)).map c).app ⊤
        (((Scheme.Modules.pullbackComp h f).hom.app M).app ⊤ z) :=
  congrArg (fun k => Scheme.Modules.Hom.app k ⊤ z)
    ((Scheme.Modules.pullbackComp h f).hom.naturality c)

/-- **The comparison along a composite, on products of sections** (named, true; step 4):
`f^*`, then `h^*`, then `pullbackComp`, is `(h ≫ f)^*`, compatibly with the three comparisons
`pbTensorObj`. -/
def PullCompMul : Prop :=
  ∀ {Y'' Y' Y : Scheme.{0}} (h : Y'' ⟶ Y') (f : Y' ⟶ Y) (A B : Y.Modules)
    (s : Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback f).obj A), ⊤))
    (t : Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback f).obj B), ⊤)),
    ((Scheme.Modules.pullbackComp h f).hom.app (Scheme.Modules.tensorObj A B)).app ⊤
        (((Scheme.Modules.pullback h).map (pbTensorObj f A B).inv).app ⊤
          ((pbTensorObj h ((Scheme.Modules.pullback f).obj A)
            ((Scheme.Modules.pullback f).obj B)).inv.app ⊤ (mulSec _ _ s t))) =
      (pbTensorObj (h ≫ f) A B).inv.app ⊤
        (mulSec _ _ (((Scheme.Modules.pullbackComp h f).hom.app A).app ⊤ s)
          (((Scheme.Modules.pullbackComp h f).hom.app B).app ⊤ t))

/-- `f^*A₃ ≅ f^*A₁ ⊗ f^*A₂` for `A₃ ≅ A₁ ⊗ A₂`. -/
noncomputable def alphaIso {A₁ A₂ A₃ : Y.Modules} (a : A₃ ≅ Scheme.Modules.tensorObj A₁ A₂)
    (f : Y' ⟶ Y) :
    (Scheme.Modules.pullback f).obj A₃ ≅
      Scheme.Modules.tensorObj ((Scheme.Modules.pullback f).obj A₁)
        ((Scheme.Modules.pullback f).obj A₂) :=
  (Scheme.Modules.pullback f).mapIso a ≪≫ pbTensorObj f A₁ A₂

theorem alphaIso_inv_app {A₁ A₂ A₃ : Y.Modules} (a : A₃ ≅ Scheme.Modules.tensorObj A₁ A₂)
    (f : Y' ⟶ Y) (x : Γ(Scheme.Modules.tensorObj ((Scheme.Modules.pullback f).obj A₁)
      ((Scheme.Modules.pullback f).obj A₂), ⊤)) :
    (alphaIso a f).inv.app ⊤ x =
      ((Scheme.Modules.pullback f).map a.inv).app ⊤ ((pbTensorObj f A₁ A₂).inv.app ⊤ x) := rfl

/-- `PullCompMul`, solved for the product of the transported sections. -/
theorem mul_PC (H : PullCompMul) (h : Y'' ⟶ Y') (f : Y' ⟶ Y) (A B : Y.Modules)
    (s : Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback f).obj A), ⊤))
    (t : Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback f).obj B), ⊤)) :
    mulSec _ _ (((Scheme.Modules.pullbackComp h f).hom.app A).app ⊤ s)
        (((Scheme.Modules.pullbackComp h f).hom.app B).app ⊤ t) =
      (pbTensorObj (h ≫ f) A B).hom.app ⊤
        (((Scheme.Modules.pullbackComp h f).hom.app (Scheme.Modules.tensorObj A B)).app ⊤
          ((alphaIso (pbTensorObj f A B) h).inv.app ⊤ (mulSec _ _ s t))) := by
  rw [alphaIso_inv_app, H h f A B s t, iso_inv_hom]

/-- **The product in `f^*A₃` commutes with a further pullback** (proved from `PullCompMul`). -/
theorem claimM (H : PullCompMul) {A₁ A₂ A₃ : Y.Modules}
    (a : A₃ ≅ Scheme.Modules.tensorObj A₁ A₂) (h : Y'' ⟶ Y') (f : Y' ⟶ Y)
    (s : Γ((Scheme.Modules.pullback f).obj A₁, ⊤)) (t : Γ((Scheme.Modules.pullback f).obj A₂, ⊤))
    (hle : (⊤ : Y''.Opens) ≤ h ⁻¹ᵁ ⊤) :
    (alphaIso a (h ≫ f)).inv.app ⊤
        (mulSec _ _
          (((Scheme.Modules.pullbackComp h f).hom.app A₁).app ⊤
            (pullbackSectionHom h _ ⊤ ⊤ hle s))
          (((Scheme.Modules.pullbackComp h f).hom.app A₂).app ⊤
            (pullbackSectionHom h _ ⊤ ⊤ hle t))) =
      ((Scheme.Modules.pullbackComp h f).hom.app A₃).app ⊤
        (pullbackSectionHom h _ ⊤ ⊤ hle ((alphaIso a f).inv.app ⊤ (mulSec _ _ s t))) := by
  have e1 : pullbackSectionHom h _ ⊤ ⊤ hle (mulSec _ _ s t) =
      (pbTensorObj h _ _).inv.app ⊤
        (mulSec _ _ (pullbackSectionHom h _ ⊤ ⊤ hle s) (pullbackSectionHom h _ ⊤ ⊤ hle t)) := by
    rw [← pullback_mulSec h _ _ s t hle, iso_hom_inv]
  rw [alphaIso_inv_app, alphaIso_inv_app, ← H h f A₁ A₂, ← pc_nat, ← e1, pbs_nat, pbs_nat]

end Nat

/-! ### Section models -/

section Model

variable {S P : Scheme.{0}} (q : P ⟶ S)

/-- `ψ ∘ v` in the kernel of `D ⊗ B'`. -/
def kerMap {A : Type} [CommRing A] {r β : ℕ} (D : Matrix (Fin β) (Fin r) A) {B B' : Type}
    [CommRing B] [CommRing B'] (φ : A →+* B) (ψ : B →+* B')
    (v : LinearMap.ker (Matrix.mulVecLin (D.map φ))) :
    LinearMap.ker (Matrix.mulVecLin (D.map (ψ.comp φ))) :=
  ⟨ψ ∘ (v : Fin r → B), by
    have hv := v.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    funext i
    have h := RingHom.map_mulVec ψ (D.map φ) (v : Fin r → B) i
    rw [hv, Pi.zero_apply, map_zero, Matrix.map_map] at h
    exact h.symm⟩

/-- The output of `FreeModel.kernelModel_at`, as a structure. -/
structure SecModel (F : P.Modules) {A : Type} [CommRing A] (U : Spec (.of A) ⟶ S) where
  g : A
  r : ℕ
  β : ℕ
  D : Matrix (Fin β) (Fin r) A
  Φ : ∀ {B : Type} [CommRing B] (φ : A →+* B) (_ : IsUnit (φ g)) {X' : Scheme.{0}}
      {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
      (_ : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ))),
      @LinearEquiv B B _ _ (RingHom.id B) (RingHom.id B) _ _
        (LinearMap.ker (Matrix.mulVecLin (D.map φ)))
        Γ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F), ⊤)
        _ _ _
        (Stacks.Cech.sectionsModule f'
          ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F)) ⊤)
  nat : ∀ {B B' : Type} [CommRing B] [CommRing B'] (φ : A →+* B) (ψ : B →+* B')
      (hg : IsUnit (φ g)) {X' X'' : Scheme.{0}} {f' : X' ⟶ Spec (.of B)}
      {f'' : X'' ⟶ Spec (.of B')} {g' : X' ⟶ pullback q U} {g'' : X'' ⟶ X'}
      (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
      (hsq' : IsPullback g'' f'' f' (Spec.map (CommRingCat.ofHom ψ)))
      (v : LinearMap.ker (Matrix.mulVecLin (D.map φ))),
      ((Scheme.Modules.pullbackComp g'' g').hom.app
          ((Scheme.Modules.pullback (pullback.fst q U)).obj F)).app ⊤
          (AlgebraicGeometry.pullbackSectionHom g''
            ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F))
            ⊤ ⊤ (by simp) (Φ φ hg hsq v)) =
        Φ (ψ.comp φ) (hg.map ψ)
          (Stacks.Cech.isPullback_comp_specMap φ ψ (pullback.snd q U) f' f'' g' g'' hsq hsq')
          (kerMap D φ ψ v)

theorem exists_secModel [IsProper q] [Flat q] (F : P.Modules)
    [Stacks.Ample.IsInvertibleModule P F] {A : Type} [CommRing A] [IsNoetherianRing A]
    (U : Spec (.of A) ⟶ S) (y : Spec (.of A)) :
    ∃ M : SecModel q F U, M.g ∉ y.asIdeal := by
  obtain ⟨g, hg, r, β, D, Φ, nat⟩ := FreeModel.kernelModel_at q F U y
  exact ⟨⟨g, r, β, D, Φ, nat⟩, hg⟩

variable {q} {F₁ F₂ : P.Modules} {A : Type} [CommRing A] {U : Spec (.of A) ⟶ S}

/-- The scalar action of `Stacks.Cech.sectionsModule`. -/
theorem sm_smul {Z : Scheme.{0}} {B : Type} [CommRing B] (f' : Z ⟶ Spec (.of B))
    (M : Z.Modules) (b : B) (x : Γ(M, ⊤)) :
    (letI := Stacks.Cech.sectionsModule f' M ⊤; b • x) =
      (Stacks.Cech.baseRingHom f' ⊤).hom b • x := rfl

/-- The comparison used for the third model. -/
noncomputable abbrev aIso (q : P ⟶ S) (U : Spec (.of A) ⟶ S) (F₁ F₂ : P.Modules) :
    (Scheme.Modules.pullback (pullback.fst q U)).obj (Scheme.Modules.tensorObj F₁ F₂) ≅
      Scheme.Modules.tensorObj ((Scheme.Modules.pullback (pullback.fst q U)).obj F₁)
        ((Scheme.Modules.pullback (pullback.fst q U)).obj F₂) :=
  pbTensorObj (pullback.fst q U) F₁ F₂

/-- **The product in kernel coordinates on a square**: `Φ₃⁻¹(Φ₁ v · Φ₂ w)`. -/
noncomputable def core (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B : Type} [CommRing B] (φ : A →+* B)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g)) {X' : Scheme.{0}}
    {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
    (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
    (v : LinearMap.ker (Matrix.mulVecLin (M₁.D.map φ)))
    (w : LinearMap.ker (Matrix.mulVecLin (M₂.D.map φ))) :
    LinearMap.ker (Matrix.mulVecLin (M₃.D.map φ)) :=
  (M₃.Φ φ h3 hsq).symm ((alphaIso (aIso q U F₁ F₂) g').inv.app ⊤
    (mulSec _ _ (M₁.Φ φ h1 hsq v) (M₂.Φ φ h2 hsq w)))

theorem phi_core (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B : Type} [CommRing B] (φ : A →+* B)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g)) {X' : Scheme.{0}}
    {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
    (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
    (v : LinearMap.ker (Matrix.mulVecLin (M₁.D.map φ)))
    (w : LinearMap.ker (Matrix.mulVecLin (M₂.D.map φ))) :
    M₃.Φ φ h3 hsq (core M₁ M₂ M₃ φ h1 h2 h3 hsq v w) =
      (alphaIso (aIso q U F₁ F₂) g').inv.app ⊤
        (mulSec _ _ (M₁.Φ φ h1 hsq v) (M₂.Φ φ h2 hsq w)) :=
  (M₃.Φ φ h3 hsq).apply_symm_apply _

theorem core_add (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B : Type} [CommRing B] (φ : A →+* B)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g)) {X' : Scheme.{0}}
    {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
    (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
    (v : LinearMap.ker (Matrix.mulVecLin (M₁.D.map φ)))
    (w w' : LinearMap.ker (Matrix.mulVecLin (M₂.D.map φ))) :
    core M₁ M₂ M₃ φ h1 h2 h3 hsq v (w + w') =
      core M₁ M₂ M₃ φ h1 h2 h3 hsq v w + core M₁ M₂ M₃ φ h1 h2 h3 hsq v w' := by
  apply (M₃.Φ φ h3 hsq).injective
  rw [map_add, phi_core, phi_core, phi_core, map_add, mulSec_add_right, app_add]

theorem core_smul (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B : Type} [CommRing B] (φ : A →+* B)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g)) {X' : Scheme.{0}}
    {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
    (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
    (v : LinearMap.ker (Matrix.mulVecLin (M₁.D.map φ))) (c : B)
    (w : LinearMap.ker (Matrix.mulVecLin (M₂.D.map φ))) :
    core M₁ M₂ M₃ φ h1 h2 h3 hsq v (c • w) = c • core M₁ M₂ M₃ φ h1 h2 h3 hsq v w := by
  apply (M₃.Φ φ h3 hsq).injective
  have e2 : M₂.Φ φ h2 hsq (c • w) =
      (Stacks.Cech.baseRingHom f' ⊤).hom c • M₂.Φ φ h2 hsq w := (M₂.Φ φ h2 hsq).map_smul c w
  have e3 : M₃.Φ φ h3 hsq (c • core M₁ M₂ M₃ φ h1 h2 h3 hsq v w) =
      (Stacks.Cech.baseRingHom f' ⊤).hom c • M₃.Φ φ h3 hsq (core M₁ M₂ M₃ φ h1 h2 h3 hsq v w) :=
    (M₃.Φ φ h3 hsq).map_smul c _
  rw [e3, phi_core, phi_core, e2, mulSec_smul_right, app_smul]

/-- Naturality of the product in kernel coordinates, on a pasted square. -/
theorem core_nat (H : PullCompMul) (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B B' : Type} [CommRing B] [CommRing B']
    (φ : A →+* B) (ψ : B →+* B')
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g)) {X' X'' : Scheme.{0}}
    {f' : X' ⟶ Spec (.of B)} {f'' : X'' ⟶ Spec (.of B')} {g' : X' ⟶ pullback q U}
    {g'' : X'' ⟶ X'}
    (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
    (hsq' : IsPullback g'' f'' f' (Spec.map (CommRingCat.ofHom ψ)))
    (v : LinearMap.ker (Matrix.mulVecLin (M₁.D.map φ)))
    (w : LinearMap.ker (Matrix.mulVecLin (M₂.D.map φ))) :
    core M₁ M₂ M₃ (ψ.comp φ) (h1.map ψ) (h2.map ψ) (h3.map ψ)
        (Stacks.Cech.isPullback_comp_specMap φ ψ (pullback.snd q U) f' f'' g' g'' hsq hsq')
        (kerMap M₁.D φ ψ v) (kerMap M₂.D φ ψ w) =
      kerMap M₃.D φ ψ (core M₁ M₂ M₃ φ h1 h2 h3 hsq v w) := by
  apply (M₃.Φ (ψ.comp φ) (h3.map ψ)
    (Stacks.Cech.isPullback_comp_specMap φ ψ (pullback.snd q U) f' f'' g' g'' hsq hsq')).injective
  rw [← M₃.nat φ ψ h3 hsq hsq', phi_core, phi_core, ← M₁.nat φ ψ h1 hsq hsq',
    ← M₂.nat φ ψ h2 hsq hsq']
  exact claimM H (aIso q U F₁ F₂) g'' g' _ _ _

/-- The same, with the second square, the ring map and the vectors up to equality. -/
theorem core_nat' (H : PullCompMul) (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B B' : Type} [CommRing B] [CommRing B']
    (φ : A →+* B) (ψ : B →+* B') (φ₂ : A →+* B') (hφ : φ₂ = ψ.comp φ)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g))
    (k1 : IsUnit (φ₂ M₁.g)) (k2 : IsUnit (φ₂ M₂.g)) (k3 : IsUnit (φ₂ M₃.g))
    {X' X'' : Scheme.{0}}
    {f' : X' ⟶ Spec (.of B)} {f'' : X'' ⟶ Spec (.of B')} {g' : X' ⟶ pullback q U}
    {g'' : X'' ⟶ X'}
    (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
    (hsq' : IsPullback g'' f'' f' (Spec.map (CommRingCat.ofHom ψ)))
    (g₁ : X'' ⟶ pullback q U) (e : g'' ≫ g' = g₁)
    (hsq₁ : IsPullback g₁ f'' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ₂)))
    (v : LinearMap.ker (Matrix.mulVecLin (M₁.D.map φ)))
    (w : LinearMap.ker (Matrix.mulVecLin (M₂.D.map φ)))
    (v₂ : LinearMap.ker (Matrix.mulVecLin (M₁.D.map φ₂)))
    (w₂ : LinearMap.ker (Matrix.mulVecLin (M₂.D.map φ₂)))
    (hv : (v₂ : Fin M₁.r → B') = ψ ∘ (v : Fin M₁.r → B))
    (hw : (w₂ : Fin M₂.r → B') = ψ ∘ (w : Fin M₂.r → B)) :
    (core M₁ M₂ M₃ φ₂ k1 k2 k3 hsq₁ v₂ w₂ : Fin M₃.r → B') =
      ψ ∘ (core M₁ M₂ M₃ φ h1 h2 h3 hsq v w : Fin M₃.r → B) := by
  subst hφ
  subst e
  obtain rfl : v₂ = kerMap M₁.D φ ψ v := Subtype.ext hv
  obtain rfl : w₂ = kerMap M₂.D φ ψ w := Subtype.ext hw
  exact congrArg Subtype.val (core_nat H M₁ M₂ M₃ φ ψ h1 h2 h3 hsq hsq' v w)

end Model

/-! ### The product on the canonical square, and the theorem -/

section Mu

theorem spec_comp {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] (φ : A →+* B)
    (ψ : B →+* B') :
    Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem mem_ker_of {B : Type} [CommRing B] {r β : ℕ} (D : Matrix (Fin β) (Fin r) B)
    (v : Fin r → B) (h : D *ᵥ v = 0) : v ∈ LinearMap.ker D.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact h

theorem ker_eq {B : Type} [CommRing B] {r β : ℕ} (D : Matrix (Fin β) (Fin r) B)
    (v : LinearMap.ker D.mulVecLin) : D *ᵥ (v : Fin r → B) = 0 := by
  have h := v.2
  rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h

/-- A square over `ψ ∘ φ` factors through the canonical square over `φ`. -/
theorem exists_lift_sq {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {Q : Scheme.{0}}
    (f : Q ⟶ Spec (.of A)) (φ : A →+* B) (ψ : B →+* B') {X'' : Scheme.{0}}
    {f'' : X'' ⟶ Spec (.of B')} {g₁ : X'' ⟶ Q}
    (hsq₁ : IsPullback g₁ f'' f (Spec.map (CommRingCat.ofHom (ψ.comp φ)))) :
    ∃ g'' : X'' ⟶ pullback f (Spec.map (CommRingCat.ofHom φ)),
      g'' ≫ pullback.fst f (Spec.map (CommRingCat.ofHom φ)) = g₁ ∧
      IsPullback g'' f'' (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))
        (Spec.map (CommRingCat.ofHom ψ)) := by
  have hw : g₁ ≫ f = (f'' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [Category.assoc, ← spec_comp]; exact hsq₁.w
  refine ⟨pullback.lift g₁ (f'' ≫ Spec.map (CommRingCat.ofHom ψ)) hw, pullback.lift_fst _ _ _,
    IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)⟩
  rw [pullback.lift_fst, ← spec_comp]
  exact hsq₁

variable {S P : Scheme.{0}} {q : P ⟶ S} {F₁ F₂ : P.Modules} {A : Type} [CommRing A]
  {U : Spec (.of A) ⟶ S}

/-- **`μ`**: the product in kernel coordinates on the canonical square (zero off the kernels). -/
noncomputable def mu (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B : Type} [CommRing B] (φ : A →+* B)
    (v : Fin M₁.r → B) (w : Fin M₂.r → B) : Fin M₃.r → B := by
  classical
  exact if h : (IsUnit (φ M₁.g) ∧ IsUnit (φ M₂.g) ∧ IsUnit (φ M₃.g)) ∧
      M₁.D.map φ *ᵥ v = 0 ∧ M₂.D.map φ *ᵥ w = 0 then
    (core M₁ M₂ M₃ φ h.1.1 h.1.2.1 h.1.2.2
      (IsPullback.of_hasPullback (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
      ⟨v, mem_ker_of _ _ h.2.1⟩ ⟨w, mem_ker_of _ _ h.2.2⟩ : Fin M₃.r → B)
  else 0

theorem mu_eq (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B : Type} [CommRing B] (φ : A →+* B)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g))
    (v : Fin M₁.r → B) (w : Fin M₂.r → B) (hv : M₁.D.map φ *ᵥ v = 0)
    (hw : M₂.D.map φ *ᵥ w = 0) :
    mu M₁ M₂ M₃ φ v w =
      (core M₁ M₂ M₃ φ h1 h2 h3
        (IsPullback.of_hasPullback (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
        ⟨v, mem_ker_of _ _ hv⟩ ⟨w, mem_ker_of _ _ hw⟩ : Fin M₃.r → B) := by
  unfold mu
  exact dite_eq_left ⟨⟨h1, h2, h3⟩, hv, hw⟩

theorem mu_add (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B : Type} [CommRing B] (φ : A →+* B)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g))
    (v : Fin M₁.r → B) (w w' : Fin M₂.r → B) (hv : M₁.D.map φ *ᵥ v = 0)
    (hw : M₂.D.map φ *ᵥ w = 0) (hw' : M₂.D.map φ *ᵥ w' = 0) :
    mu M₁ M₂ M₃ φ v (w + w') = mu M₁ M₂ M₃ φ v w + mu M₁ M₂ M₃ φ v w' := by
  have hadd : M₂.D.map φ *ᵥ (w + w') = 0 := by rw [Matrix.mulVec_add, hw, hw', add_zero]
  rw [mu_eq M₁ M₂ M₃ φ h1 h2 h3 v (w + w') hv hadd, mu_eq M₁ M₂ M₃ φ h1 h2 h3 v w hv hw,
    mu_eq M₁ M₂ M₃ φ h1 h2 h3 v w' hv hw']
  exact congrArg Subtype.val (core_add M₁ M₂ M₃ φ h1 h2 h3 _ ⟨v, mem_ker_of _ _ hv⟩
    ⟨w, mem_ker_of _ _ hw⟩ ⟨w', mem_ker_of _ _ hw'⟩)

theorem mu_smul (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B : Type} [CommRing B] (φ : A →+* B)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g))
    (v : Fin M₁.r → B) (c : B) (w : Fin M₂.r → B) (hv : M₁.D.map φ *ᵥ v = 0)
    (hw : M₂.D.map φ *ᵥ w = 0) :
    mu M₁ M₂ M₃ φ v (c • w) = c • mu M₁ M₂ M₃ φ v w := by
  have hsm : M₂.D.map φ *ᵥ (c • w) = 0 := by rw [Matrix.mulVec_smul, hw, smul_zero]
  rw [mu_eq M₁ M₂ M₃ φ h1 h2 h3 v (c • w) hv hsm, mu_eq M₁ M₂ M₃ φ h1 h2 h3 v w hv hw]
  exact congrArg Subtype.val (core_smul M₁ M₂ M₃ φ h1 h2 h3 _ ⟨v, mem_ker_of _ _ hv⟩ c
    ⟨w, mem_ker_of _ _ hw⟩)

theorem mu_nat (H : PullCompMul) (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) {B B' : Type} [CommRing B] [CommRing B']
    (φ : A →+* B) (ψ : B →+* B')
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g))
    (v : Fin M₁.r → B) (w : Fin M₂.r → B) (hv : M₁.D.map φ *ᵥ v = 0)
    (hw : M₂.D.map φ *ᵥ w = 0) :
    mu M₁ M₂ M₃ (ψ.comp φ) (ψ ∘ v) (ψ ∘ w) = ψ ∘ mu M₁ M₂ M₃ φ v w := by
  have hv' := ker_eq _ (kerMap M₁.D φ ψ ⟨v, mem_ker_of _ _ hv⟩)
  have hw' := ker_eq _ (kerMap M₂.D φ ψ ⟨w, mem_ker_of _ _ hw⟩)
  rw [mu_eq M₁ M₂ M₃ (ψ.comp φ) (h1.map ψ) (h2.map ψ) (h3.map ψ) (ψ ∘ v) (ψ ∘ w) hv' hw',
    mu_eq M₁ M₂ M₃ φ h1 h2 h3 v w hv hw]
  obtain ⟨g'', hg1, hg2⟩ := exists_lift_sq (pullback.snd q U) φ ψ
    (IsPullback.of_hasPullback (pullback.snd q U) (Spec.map (CommRingCat.ofHom (ψ.comp φ))))
  exact core_nat' H M₁ M₂ M₃ φ ψ (ψ.comp φ) rfl h1 h2 h3 _ _ _ _ hg2 _ hg1 _ _ _ _ _ rfl rfl

/-- The base ring acts on global sections through `globalAlgebraMap`. -/
theorem base_top {Z : Scheme.{0}} (f' : Z ⟶ Spec (.of ℂ)) (c : ℂ) :
    (Stacks.Cech.baseRingHom f' ⊤).hom c = globalAlgebraMap f' c := by
  unfold Stacks.Cech.baseRingHom
  rw [show (homOfLE le_top : (⊤ : Z.Opens) ⟶ ⊤) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Z.presheaf.map_id, Category.comp_id]
  rfl

/-- The sections of an isomorphism, `ℂ`-linear from the `sectionsModule` structure to the
`restrictScalars (globalAlgebraMap f')` structure (step 5). -/
noncomputable def secLin {Z : Scheme.{0}} (f' : Z ⟶ Spec (.of ℂ)) {M N : Z.Modules}
    (e : M ≅ N) :
    @LinearEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ Γ(M, ⊤)
      ((ModuleCat.restrictScalars (globalAlgebraMap f')).obj
        ((_root_.SheafOfModules.evaluation Z.ringCatSheaf (op (⊤ : Z.Opens))).obj N))
      _ _ (Stacks.Cech.sectionsModule f' M ⊤) _ := by
  letI := Stacks.Cech.sectionsModule f' M ⊤
  exact
    { toFun := fun x => e.hom.app ⊤ x
      invFun := fun y => e.inv.app ⊤ y
      left_inv := iso_hom_inv e
      right_inv := iso_inv_hom e
      map_add' := app_add e.hom
      map_smul' := fun c x => by
        change e.hom.app ⊤ ((Stacks.Cech.baseRingHom f' ⊤).hom c • x) =
          globalAlgebraMap f' c • e.hom.app ⊤ x
        rw [app_smul, base_top] }

theorem secLin_apply {Z : Scheme.{0}} (f' : Z ⟶ Spec (.of ℂ)) {M N : Z.Modules}
    (e : M ≅ N) (x : Γ(M, ⊤)) : secLin f' e x = e.hom.app ⊤ x := rfl

/-- **The fibre clause** (steps 2 and 5). -/
theorem mu_fib (H : PullCompMul) (M₁ : SecModel q F₁ U) (M₂ : SecModel q F₂ U)
    (M₃ : SecModel q (Scheme.Modules.tensorObj F₁ F₂) U) (φ : A →+* ℂ)
    (h1 : IsUnit (φ M₁.g)) (h2 : IsUnit (φ M₂.g)) (h3 : IsUnit (φ M₃.g)) {C : Scheme.{0}}
    {f' : C ⟶ Spec (.of ℂ)} {g' : C ⟶ pullback q U}
    (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
    (j : C ⟶ P) (e : g' ≫ pullback.fst q U = j)
    (E₁ : Matrix (Fin M₁.β) (Fin M₁.r) ℂ) (hE₁ : E₁ = M₁.D.map φ)
    (E₂ : Matrix (Fin M₂.β) (Fin M₂.r) ℂ) (hE₂ : E₂ = M₂.D.map φ) :
    ∃ (Φ₁ : LinearMap.ker E₁.mulVecLin ≃ₗ[ℂ]
          (ModuleCat.restrictScalars (globalAlgebraMap f')).obj
            ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj
              ((Scheme.Modules.pullback j).obj F₁)))
      (Φ₂ : LinearMap.ker E₂.mulVecLin ≃ₗ[ℂ]
          (ModuleCat.restrictScalars (globalAlgebraMap f')).obj
            ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj
              ((Scheme.Modules.pullback j).obj F₂))),
      ∀ (d' : ℕ) (v : Fin d' → LinearMap.ker E₁.mulVecLin)
        (w : Fin d' → LinearMap.ker E₂.mulVecLin),
        ∑ i, PetriPairing.mulSec ((Scheme.Modules.pullback j).obj F₁)
            ((Scheme.Modules.pullback j).obj F₂) (Φ₁ (v i)) (Φ₂ (w i)) = 0 ↔
          ∑ i, mu M₁ M₂ M₃ φ (v i : Fin M₁.r → ℂ) (w i : Fin M₂.r → ℂ) = 0 := by
  subst e hE₁ hE₂
  refine ⟨(M₁.Φ φ h1 hsq).trans
      (secLin f' ((Scheme.Modules.pullbackComp g' (pullback.fst q U)).app F₁)),
    (M₂.Φ φ h2 hsq).trans
      (secLin f' ((Scheme.Modules.pullbackComp g' (pullback.fst q U)).app F₂)), fun d' v w => ?_⟩
  have key : ∀ i, PetriPairing.mulSec
      ((Scheme.Modules.pullback (g' ≫ pullback.fst q U)).obj F₁)
      ((Scheme.Modules.pullback (g' ≫ pullback.fst q U)).obj F₂)
      (((M₁.Φ φ h1 hsq).trans
        (secLin f' ((Scheme.Modules.pullbackComp g' (pullback.fst q U)).app F₁))) (v i))
      (((M₂.Φ φ h2 hsq).trans
        (secLin f' ((Scheme.Modules.pullbackComp g' (pullback.fst q U)).app F₂))) (w i)) =
      isoAdd ((Scheme.Modules.pullbackComp g' (pullback.fst q U)).app
          (Scheme.Modules.tensorObj F₁ F₂) ≪≫ pbTensorObj (g' ≫ pullback.fst q U) F₁ F₂)
        (M₃.Φ φ h3 hsq (core M₁ M₂ M₃ φ h1 h2 h3 hsq (v i) (w i))) := by
    intro i
    rw [phi_core]
    exact mul_PC H g' (pullback.fst q U) F₁ F₂ _ _
  have key2 : ∀ i, (core M₁ M₂ M₃ φ h1 h2 h3 hsq (v i) (w i) : Fin M₃.r → ℂ) =
      mu M₁ M₂ M₃ φ (v i : Fin M₁.r → ℂ) (w i : Fin M₂.r → ℂ) := by
    intro i
    have hsq_id : IsPullback g' f' (pullback.snd q U)
        (Spec.map (CommRingCat.ofHom ((RingHom.id ℂ).comp φ))) := by
      rw [RingHom.id_comp]; exact hsq
    obtain ⟨g'', hg1, hg2⟩ := exists_lift_sq (pullback.snd q U) φ (RingHom.id ℂ) hsq_id
    rw [mu_eq M₁ M₂ M₃ φ h1 h2 h3 _ _ (ker_eq _ (v i)) (ker_eq _ (w i))]
    exact core_nat' H M₁ M₂ M₃ φ (RingHom.id ℂ) φ (RingHom.id_comp φ).symm h1 h2 h3 h1 h2 h3
      _ hg2 _ hg1 hsq _ _ (v i) (w i) rfl rfl
  rw [Finset.sum_congr rfl fun i _ => key i, ← map_sum, ← map_sum,
    EmbeddingLike.map_eq_zero_iff, EmbeddingLike.map_eq_zero_iff, ← Submodule.coe_eq_zero,
    Submodule.coe_sum, Finset.sum_congr rfl fun i _ => key2 i]

set_option maxHeartbeats 1600000 in
-- the elaboration of this proof is long
/-- **`KernelMulModelHolds` from the coherence along a composite** (proved: steps 1, 2, 3, 5). -/
theorem kernelMulModelHolds (H : PullCompMul) : KernelMulModelHolds := by
  intro S P q _ _ _ F₁ F₂ _ _ x
  obtain ⟨A, _, _, U, _, y, rfl⟩ := FreeModel.exists_chart x
  have : Stacks.Ample.IsInvertibleModule P (Scheme.Modules.tensorObj F₁ F₂) := by
    have i1 : Stacks.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property F₁ :=
      Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
    have i2 : Stacks.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property F₂ :=
      Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
    exact (Stacks.SheafOfModules.isInvertible_tensorSheaf P.sheaf.obj P.ringCatSheaf.property
      F₁ F₂).toAlgebraicGeometry
  obtain ⟨M₁, hg₁⟩ := exists_secModel q F₁ U y
  obtain ⟨M₂, hg₂⟩ := exists_secModel q F₂ U y
  obtain ⟨M₃, hg₃⟩ := exists_secModel q (Scheme.Modules.tensorObj F₁ F₂) U y
  obtain ⟨g, hgdef⟩ : ∃ g : A, g = M₁.g * M₂.g * M₃.g := ⟨_, rfl⟩
  have hgy : g ∉ y.asIdeal := by
    rw [hgdef]
    exact fun h => (y.isPrime.mem_or_mem h).elim
      (fun h' => (y.isPrime.mem_or_mem h').elim hg₁ hg₂) hg₃
  have hu : ∀ {B : Type} [CommRing B] (φ' : Localization.Away g →+* B),
      IsUnit ((φ'.comp (algebraMap A (Localization.Away g))) M₁.g) ∧
      IsUnit ((φ'.comp (algebraMap A (Localization.Away g))) M₂.g) ∧
      IsUnit ((φ'.comp (algebraMap A (Localization.Away g))) M₃.g) := by
    intro B _ φ'
    have h0 : IsUnit ((φ'.comp (algebraMap A (Localization.Away g))) g) :=
      (IsLocalization.Away.algebraMap_isUnit g).map φ'
    rw [show (φ'.comp (algebraMap A (Localization.Away g))) g =
        (φ'.comp (algebraMap A (Localization.Away g))) M₁.g *
          (φ'.comp (algebraMap A (Localization.Away g))) M₂.g *
          (φ'.comp (algebraMap A (Localization.Away g))) M₃.g from by
      rw [← map_mul, ← map_mul, ← hgdef]] at h0
    exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h0),
      isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h0), isUnit_of_mul_isUnit_right h0⟩
  have hmm : ∀ {B : Type} [CommRing B] (φ' : Localization.Away g →+* B) {r β : ℕ}
      (D : Matrix (Fin β) (Fin r) A),
      (D.map (algebraMap A (Localization.Away g))).map φ' =
        D.map (φ'.comp (algebraMap A (Localization.Away g))) := by
    intro B _ φ' r β D
    rw [Matrix.map_map]; rfl
  refine ⟨Localization.Away g, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ U, inferInstance, ?_,
    M₁.r, M₁.β, M₂.r, M₂.β, M₃.r, M₁.D.map (algebraMap A (Localization.Away g)),
    M₂.D.map (algebraMap A (Localization.Away g)),
    fun {B} _ φ' v w => mu M₁ M₂ M₃ (φ'.comp (algebraMap A (Localization.Away g))) v w,
    ?_, ?_, ?_, ?_⟩
  · have hy : y ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) := hgy
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away g) g] at hy
    obtain ⟨y', hy'⟩ := hy
    exact ⟨y', congrArg U.base hy'⟩
  · intro B _ φ' v w w' hv hw hw'
    rw [hmm] at hv hw hw'
    exact mu_add M₁ M₂ M₃ _ (hu φ').1 (hu φ').2.1 (hu φ').2.2 v w w' hv hw hw'
  · intro B _ φ' v c w hv hw
    rw [hmm] at hv hw
    exact mu_smul M₁ M₂ M₃ _ (hu φ').1 (hu φ').2.1 (hu φ').2.2 v c w hv hw
  · intro B B' _ _ φ' ψ v w hv hw
    rw [hmm] at hv hw
    exact mu_nat H M₁ M₂ M₃ _ ψ (hu φ').1 (hu φ').2.1 (hu φ').2.2 v w hv hw
  · intro φ' C f' j hj
    have hw' : j ≫ q = (f' ≫ Spec.map (CommRingCat.ofHom
        (φ'.comp (algebraMap A (Localization.Away g))))) ≫ U := by
      rw [hj.w, spec_comp (algebraMap A (Localization.Away g)) φ']; simp only [Category.assoc]
    obtain ⟨g', hg'1, hg'2⟩ : ∃ g' : C ⟶ pullback q U, g' ≫ pullback.fst q U = j ∧
        g' ≫ pullback.snd q U = f' ≫ Spec.map (CommRingCat.ofHom
          (φ'.comp (algebraMap A (Localization.Away g)))) :=
      ⟨pullback.lift j _ hw', pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    have hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom
        (φ'.comp (algebraMap A (Localization.Away g))))) :=
      IsPullback.of_right (by
        rw [hg'1, spec_comp (algebraMap A (Localization.Away g)) φ', Category.assoc]
        exact hj) hg'2
        (IsPullback.of_hasPullback q U)
    exact mu_fib H M₁ M₂ M₃ _ (hu φ').1 (hu φ').2.1 (hu φ').2.2 hsq j hg'1 _ (hmm φ' M₁.D) _
      (hmm φ' M₂.D)

end Mu

/-! ### `PullCompMul` from the coherence of morphisms -/

section Coh

theorem tensorHom_mulSec {Z : Scheme.{0}} {M M' N N' : Z.Modules} (a : M ⟶ M') (b : N ⟶ N')
    (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) :
    (PullMul.tensorHom a b).app ⊤ (mulSec M N s t) = mulSec M' N' (a.app ⊤ s) (b.app ⊤ t) :=
  Stacks.TensorSheafWorld.tensorSheafBifunctor_map_val_app_tensorSheafUnit _ _ _ a b (op ⊤) s t

set_option maxHeartbeats 1000000 in
-- the elaboration of this proof is long
/-- **Step 4 on sections** (proved, from `pbTensorObj_comp`). -/
theorem pullCompMul : PullCompMul := by
  intro Y'' Y' Y h f A B s t
  have hc : (pbTensorObj (h ≫ f) A B).hom.app ⊤
      (((Scheme.Modules.pullbackComp h f).hom.app (Scheme.Modules.tensorObj A B)).app ⊤
        (((Scheme.Modules.pullback h).map (pbTensorObj f A B).inv).app ⊤
          ((pbTensorObj h _ _).inv.app ⊤ (mulSec _ _ s t)))) =
      (PullMul.tensorHom ((Scheme.Modules.pullbackComp h f).hom.app A)
          ((Scheme.Modules.pullbackComp h f).hom.app B)).app ⊤
        ((pbTensorObj h _ _).hom.app ⊤
          (((Scheme.Modules.pullback h).map (pbTensorObj f A B).hom).app ⊤
            (((Scheme.Modules.pullback h).map (pbTensorObj f A B).inv).app ⊤
              ((pbTensorObj h _ _).inv.app ⊤ (mulSec _ _ s t))))) :=
    congrArg (fun k => Scheme.Modules.Hom.app k ⊤
      (((Scheme.Modules.pullback h).map (pbTensorObj f A B).inv).app ⊤
        ((pbTensorObj h _ _).inv.app ⊤ (mulSec _ _ s t)))) (pbTensorObj_comp h f A B)
  have e1 : ((Scheme.Modules.pullback h).map (pbTensorObj f A B).hom).app ⊤
      (((Scheme.Modules.pullback h).map (pbTensorObj f A B).inv).app ⊤
        ((pbTensorObj h _ _).inv.app ⊤ (mulSec _ _ s t))) =
      (pbTensorObj h _ _).inv.app ⊤ (mulSec _ _ s t) :=
    iso_inv_hom ((Scheme.Modules.pullback h).mapIso (pbTensorObj f A B)) _
  rw [e1, iso_inv_hom] at hc
  have hc' := hc.trans (tensorHom_mulSec ((Scheme.Modules.pullbackComp h f).hom.app A)
    ((Scheme.Modules.pullbackComp h f).hom.app B) s t)
  rw [← hc', iso_hom_inv]

/-- **`KernelMulModelHolds`** (proved). -/
theorem kernelMulModelHolds' : KernelMulModelHolds := kernelMulModelHolds pullCompMul

end Coh

end KernelMul
end Sard
end AbelianPetri

namespace AbelianPetri

/-- **`PetriClosedOnStratum` on every setting from the complementary family alone** (proved). -/
theorem openPetriClosedOnStratum_of_complement (hB : OpenComplementFamily) :
    OpenPetriClosedOnStratum :=
  openPetriClosedOnStratum_of_general Sard.KernelMul.kernelMulModelHolds' hB

end AbelianPetri
