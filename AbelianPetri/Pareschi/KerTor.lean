/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.R1
import AbelianPetri.Pareschi.Tor

/-!
# `KerRestrictClass` from the Tor computation

`kerR ⊗ N ≅ A` (`N = i^*L`, `A = 𝒪_C(D)`) by `Tor.nonempty_kernel_pullback_iso` on the evaluation
sequence and `Tor.nonempty_kernel_pullback_whiskerRight`; then `kerR ≅ A ⊗ N^∨`
(`KerRestrictIso`) and `KerRestrictClass`. One named input: `MonoTwFree` (`s·` is injective on
`𝒪_X^h`, `𝒪^h` being flat).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance ktModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance ktModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace KerTor

open Stacks.Zeta Costr

/-- **Named: multiplication by a regular section is injective on `𝒪_X^h`** (`𝒪^h` is flat; the
case `h = 1` is the regularity itself). -/
def MonoTwFree (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] : Prop :=
  ∀ (σ : L.sections), IsRegularSection X.left.sheaf.obj X.left.ringCatSheaf.property σ →
    ∀ h : ℕ, Mono (Tor.tw L σ (SheafOfModules.free (R := X.left.ringCatSheaf) (Fin h)))

theorem evSeq_shortExact {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) (hs : IsLMData L t D s) :
    (evSeq L t D s).ShortExact := by
  have : Epi (evSeq L t D s).g := hs.1
  refine { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _), mono_f := ?_ }
  exact equalizer.ι_mono

/-- **`ker r ⊗ i^*L ≅ 𝒪_C(D)`.** -/
theorem nonempty_kerR_tensor_iso {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (hfree : MonoTwFree X L) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections) (hs : IsLMData L t D s) :
    Nonempty (R1.kerR L t D s ⊗ InfBN.normalBundle L t ≅ lineBundle L t D) := by
  obtain ⟨σ, rfl⟩ : ∃ σ : L.sections, σ.eval (op ⊤) = t :=
    ⟨_, Stacks.SheafOfModules.sectionsOfTop_eval_top L t⟩
  have hreg := isRegularSection_of_eval_top_ne_zero L σ (ne_zero_of_isCurve X L hdim _)
  have hS := evSeq_shortExact L _ D s hs
  obtain ⟨e1⟩ := Tor.nonempty_kernel_pullback_iso L σ (evSeq L _ D s) hS (lineBundle L _ D)
    (Iso.refl _) (hfree σ hreg _)
  have : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ L ‹_›
  haveI : SheafOfModules.IsInvertible
      (AlgebraicGeometry.zeroScheme X.left L (σ.eval (op ⊤))).subscheme.sheaf.obj
      (AlgebraicGeometry.zeroScheme X.left L (σ.eval (op ⊤))).subscheme.ringCatSheaf.property
      ((Scheme.Modules.pullback (Tor.iz L σ)).obj L) :=
    (Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj (Tor.iz L σ) L).toAlgebraicGeometry
  obtain ⟨e2⟩ := Tor.nonempty_kernel_pullback_whiskerRight (Tor.iz L σ) (evSeq L _ D s).f L
  exact ⟨e2.symm ≪≫ e1⟩

/-- **`KerRestrictIso`** (and so `KerRestrictClass`) from `MonoTwFree`. -/
theorem kerRestrictIso_of {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (hfree : MonoTwFree X L) : KerRestrictIso X L := by
  intro t _ _ _ _ D s hs
  obtain ⟨e⟩ := nonempty_kerR_tensor_iso hdim L hfree t D s hs
  have : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ L ‹_›
  let C := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
  have hM : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (InfBN.normalBundle L t) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj (curveι L t) L
  refine ⟨hM, ?_⟩
  let cl : ∀ (M : C.Modules), Stacks.SheafOfModules.IsInvertible C.sheaf.obj
      C.ringCatSheaf.property M → Stacks.Picard.ofScheme C :=
    fun M hM => Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property M hM
  let Nv := Stacks.Picard.picardRepresentative C.toRingedSpace (-(cl _ hM))
  have hNv : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property Nv.obj :=
    Nv.property
  have hNvcl : cl Nv.obj hNv = -(cl _ hM) := Stacks.Picard.classOf_picardRepresentative _ _
  have hT := Stacks.SheafOfModules.isInvertible_tensorSheaf C.sheaf.obj C.ringCatSheaf.property
    (InfBN.normalBundle L t) Nv.obj
  have hsum : cl _ hM + cl Nv.obj hNv = cl _ hT :=
    Stacks.SheafOfModules.picardClass_tensorSheaf _ _ _ Nv.obj hM hNv hT
  have h0 : cl _ hT = cl _ (Stacks.SheafOfModules.isInvertible_unit _ _) := by
    rw [← hsum, hNvcl, add_neg_cancel]
    exact (Stacks.SheafOfModules.picardClass_zero C.sheaf.obj C.ringCatSheaf.property).symm
  obtain ⟨u⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hT
    (Stacks.SheafOfModules.isInvertible_unit _ _)).1 h0
  let u' : InfBN.normalBundle L t ⊗ Nv.obj ≅ 𝟙_ C.Modules := u
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ u'.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e _⟩

theorem kerRestrictClass_of {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
    (hfree : MonoTwFree X L) : KerRestrictClass X L :=
  R1.kerRestrictClass_of_iso L (kerRestrictIso_of hdim L hfree)

end KerTor
end AbelianPetri
