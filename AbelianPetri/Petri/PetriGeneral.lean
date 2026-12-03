/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import AbelianPetri.Petri.PetriModel
import AbelianPetri.Petri.PetriPairing
import AbelianPetri.Petri.PetriSplit
import AbelianPetri.Petri.PetriRank
import AbelianPetri.Petri.PetriAssemble

/-!
# `PetriKernelPairing` from two statements with no Petri map in them

* `KernelMulModel q F₁ F₂` (named): for a proper flat `q : P ⟶ S` and invertible `F₁, F₂`, the
  multiplication `Γ(F₁|fibre) × Γ(F₂|fibre) → Γ(F₁ ⊗ F₂|fibre)` is, locally on `S`, a map in
  kernel coordinates natural in the base ring.  No curve, no surface.
* `ComplementFamily X L n` (named): on an atlas there is an invertible `ℬ` with
  `[𝒜_w] + [ℬ_w] = [i^*L]` on every fibre (`ℬ = 𝒜^∨ ⊗ pr_X^*L`).
* `petriKernelPairing_of_general` (proved): the two give `PetriKernelPairing`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct Matrix

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

/-- **Multiplication of sections in kernel coordinates, for a proper flat family** (named, true
for `q` proper flat over a locally noetherian base and `F₁, F₂` invertible): near every point
of `S` an affine open `Spec A'`, matrices `D₁, D₂` over `A'` and `μ φ : B^{a₁} → B^{a₂} → B^{a₃}`
for `φ : A' → B`, additive and homogeneous in the second variable on the kernels, commuting with
base change, such that on every fibre `C` over a `ℂ`-point `φ` there are linear isomorphisms
`ker D_i(φ) ≃ Γ(C, F_i|_C)` under which `∑ Φ₁(vᵢ)·Φ₂(wᵢ) = 0` iff `∑ μ φ vᵢ wᵢ = 0`. -/
def KernelMulModel {S P : Scheme.{0}} (q : P ⟶ S) (F₁ F₂ : P.Modules) : Prop :=
  ∀ x : S, ∃ (A' : Type) (_ : CommRing A') (U : Spec (.of A') ⟶ S) (_ : IsOpenImmersion U),
    x ∈ Set.range U.base ∧
    ∃ (a₁ β₁ a₂ β₂ a₃ : ℕ) (D₁ : Matrix (Fin β₁) (Fin a₁) A') (D₂ : Matrix (Fin β₂) (Fin a₂) A')
      (μ : ∀ {B : Type} [CommRing B], (A' →+* B) → (Fin a₁ → B) → (Fin a₂ → B) → (Fin a₃ → B)),
      (∀ {B : Type} [CommRing B] (φ : A' →+* B) (v : Fin a₁ → B) (w w' : Fin a₂ → B),
        D₁.map φ *ᵥ v = 0 → D₂.map φ *ᵥ w = 0 → D₂.map φ *ᵥ w' = 0 →
        μ φ v (w + w') = μ φ v w + μ φ v w') ∧
      (∀ {B : Type} [CommRing B] (φ : A' →+* B) (v : Fin a₁ → B) (c : B) (w : Fin a₂ → B),
        D₁.map φ *ᵥ v = 0 → D₂.map φ *ᵥ w = 0 → μ φ v (c • w) = c • μ φ v w) ∧
      (∀ {B B' : Type} [CommRing B] [CommRing B'] (φ : A' →+* B) (ψ : B →+* B')
        (v : Fin a₁ → B) (w : Fin a₂ → B), D₁.map φ *ᵥ v = 0 → D₂.map φ *ᵥ w = 0 →
        μ (ψ.comp φ) (ψ ∘ v) (ψ ∘ w) = ψ ∘ μ φ v w) ∧
      ∀ (φ : A' →+* ℂ) {C : Scheme.{0}} (f' : C ⟶ Spec (.of ℂ)) (j : C ⟶ P),
        IsPullback j f' q (Spec.map (CommRingCat.ofHom φ) ≫ U) →
        ∃ (Φ₁ : LinearMap.ker (D₁.map φ).mulVecLin ≃ₗ[ℂ]
              (ModuleCat.restrictScalars (globalAlgebraMap f')).obj
                ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj
                  ((Scheme.Modules.pullback j).obj F₁)))
          (Φ₂ : LinearMap.ker (D₂.map φ).mulVecLin ≃ₗ[ℂ]
              (ModuleCat.restrictScalars (globalAlgebraMap f')).obj
                ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj
                  ((Scheme.Modules.pullback j).obj F₂))),
          ∀ (d' : ℕ) (v : Fin d' → LinearMap.ker (D₁.map φ).mulVecLin)
            (w : Fin d' → LinearMap.ker (D₂.map φ).mulVecLin),
            ∑ i, PetriPairing.mulSec ((Scheme.Modules.pullback j).obj F₁)
                ((Scheme.Modules.pullback j).obj F₂) (Φ₁ (v i)) (Φ₂ (w i)) = 0 ↔
              ∑ i, μ φ (v i : Fin a₁ → ℂ) (w i : Fin a₂ → ℂ) = 0

/-- `KernelMulModel` for every proper flat family over a locally noetherian base and every pair
of invertible sheaves (named, true). -/
def KernelMulModelHolds : Prop :=
  ∀ {S P : Scheme.{0}} (q : P ⟶ S) [IsProper q] [Flat q] [IsLocallyNoetherian S]
    (F₁ F₂ : P.Modules) [Stacks.Ample.IsInvertibleModule P F₁]
    [Stacks.Ample.IsInvertibleModule P F₂], KernelMulModel q F₁ F₂

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- **The complementary family** (named, true: `ℬ = 𝒜^∨ ⊗ pr_X^*L`): on every atlas an
invertible `ℬ` whose restriction to every fibre `C_c` has class `[i^*L] - [𝒜|_{C_c}]`. -/
def ComplementFamily : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (d : ℕ) (A : PicardAtlas X L n b d),
    ∃ (ℬ : (pullback (univQ b) A.p).Modules) (_ : Stacks.Ample.IsInvertibleModule _ ℬ),
      ∀ (c : Fin n → ℂ)
        (jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
          pullback (univQ b) A.p),
        jW ≫ pullback.fst (univQ b) A.p ≫ (univCurve b).subschemeι ≫
            pullback.fst X.hom (affStr n) =
          (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι →
        ∀ (hM : Stacks.SheafOfModules.IsInvertible
            (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme.sheaf.obj
            (Stacks.RegularSectionSequence.zeroScheme X.left L
              (comb X L b c)).subscheme.ringCatSheaf.property
            ((Scheme.Modules.pullback (curveι L (comb X L b c))).obj L)),
          ∃ (h𝒜 : Stacks.SheafOfModules.IsInvertible _ _ ((Scheme.Modules.pullback jW).obj A.𝒜))
            (hℬ : Stacks.SheafOfModules.IsInvertible _ _ ((Scheme.Modules.pullback jW).obj ℬ)),
            Stacks.SheafOfModules.picardClass _ _ _ h𝒜 +
                Stacks.SheafOfModules.picardClass _ _ _ hℬ =
              Stacks.SheafOfModules.picardClass _ _ _ hM

/-- **`PetriKernelPairing` from the general model and the complementary family** (proved). -/
theorem petriKernelPairing_of_general [Stacks.Ample.IsInvertibleModule X.left L]
    (hK : KernelMulModelHolds) (hB : ComplementFamily X L n) : PetriKernelPairing X L n := by
  intro b r d A x
  obtain ⟨ℬ, hℬinv, hcomp⟩ := hB b d A
  haveI := A.proper
  haveI := A.flat
  haveI := A.inv
  haveI : LocallyOfFiniteType A.s := A.ft
  haveI : IsLocallyNoetherian A.W := LocallyOfFiniteType.isLocallyNoetherian A.s
  obtain ⟨A', _, U, _, hx, a₁, β₁, a₂, β₂, a₃, D₁, D₂, μ, hadd, hsmul, hnat, hfib⟩ :=
    hK (pullback.snd (univQ b) A.p) A.𝒜 ℬ x
  refine ⟨A', inferInstance, U, inferInstance, hx, a₁, β₁, a₂, β₂, a₃, D₁, D₂, μ, hadd, hsmul,
    hnat, ?_⟩
  intro φ _ _ c hc _ _ _ _ hM
  obtain ⟨ι', hι, hPB⟩ := exists_curve_isPullback (L := L) b c
  let jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
      pullback (univQ b) A.p :=
    pullback.lift ι' (curveOf X L (comb X L b c) ≫ Spec.map (CommRingCat.ofHom φ) ≫ U)
      (by rw [hPB.w, Category.assoc, hc])
  have hj1 : jW ≫ pullback.snd (univQ b) A.p =
      curveOf X L (comb X L b c) ≫ Spec.map (CommRingCat.ofHom φ) ≫ U :=
    pullback.lift_snd _ _ _
  have hj2 : jW ≫ pullback.fst (univQ b) A.p = ι' := pullback.lift_fst _ _ _
  have hj3 : jW ≫ pullback.fst (univQ b) A.p ≫ (univCurve b).subschemeι ≫
      pullback.fst X.hom (affStr n) =
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι := by
    rw [reassoc_of% hj2]; exact hι
  have S2 : IsPullback jW (curveOf X L (comb X L b c)) (pullback.snd (univQ b) A.p)
      (Spec.map (CommRingCat.ofHom φ) ≫ U) :=
    IsPullback.of_right (by rw [hj2, hc]; exact hPB) hj1 (IsPullback.of_hasPullback _ _)
  obtain ⟨Φ₁, Φ₂, hmul⟩ := hfib φ (curveOf X L (comb X L b c)) jW S2
  obtain ⟨h𝒜, hℬ, hsum⟩ := hcomp c jW hj3 hM
  refine ⟨(Scheme.Modules.pullback jW).obj A.𝒜, (Scheme.Modules.pullback jW).obj ℬ, h𝒜, hℬ,
    fun D hF => ?_, hsum, Φ₁, Φ₂, hmul⟩
  obtain ⟨E⟩ := hF jW hj1 hj3
  exact ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ h𝒜
    (Stacks.Picard.picardRepresentative _
      (divisorClass (curveOf X L (comb X L b c)) D)).property).2 ⟨E⟩).trans
    (Stacks.Picard.classOf_picardRepresentative _ _)

end Sard

/-- The complementary family on every setting (named, true). -/
def OpenComplementFamily : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ComplementFamily X L n

/-- **`PetriClosedOnStratum` on every setting from the two statements** (proved). -/
theorem openPetriClosedOnStratum_of_general (hK : Sard.KernelMulModelHolds)
    (hB : OpenComplementFamily) : OpenPetriClosedOnStratum :=
  openPetriClosedOnStratum_of_kernelPairing fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.petriKernelPairing_of_general hK (hB X hdim L hamp n hn hh0 hNS)


end AbelianPetri
