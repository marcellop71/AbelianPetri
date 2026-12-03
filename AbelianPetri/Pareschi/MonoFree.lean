/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.KerTor

/-!
# `MonoTwFree`: multiplication by a regular section is injective on `𝒪^h`

By induction on `h` through `𝒪^{k+1} ≅ 𝒪 ⊞ 𝒪^k` (`trivialSheafSuccIso`): `tw` is natural, the
biproduct sequence is short exact, `- ⊗ L` keeps it short exact, and `mono_τ₂_of_exact_of_mono`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance mfModulesMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance mfModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace MonoFree

theorem tw_unit_eq {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {L : 𝒞} (σ : 𝟙_ 𝒞 ⟶ L) :
    (ρ_ (𝟙_ 𝒞)).inv ≫ 𝟙_ 𝒞 ◁ σ = σ ≫ (λ_ L).inv := by
  rw [← unitors_inv_equal, leftUnitor_inv_naturality]

theorem mono_comp_lambda_inv {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A L : 𝒞}
    (f : A ⟶ L) (hf : Mono f) : Mono (f ≫ (λ_ L).inv) := inferInstance

variable {Y : Scheme.{0}} (L : Y.Modules)
  [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] (s : L.sections)

/-- `s·` is mono in the middle of a short exact sequence if it is at the ends. -/
theorem mono_tw_of_shortExact (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (h₁ : Mono (Tor.tw L s S.X₁)) (h₃ : Mono (Tor.tw L s S.X₃)) : Mono (Tor.tw L s S.X₂) := by
  have := Tor.isEquivalence_tensorRight L
  let T := S.map (tensorRight L)
  have hT : T.ShortExact := hS.map_of_exact (tensorRight L)
  let φ : S ⟶ T :=
    { τ₁ := Tor.tw L s S.X₁
      τ₂ := Tor.tw L s S.X₂
      τ₃ := Tor.tw L s S.X₃
      comm₁₂ := Tor.tw_naturality L s S.f
      comm₂₃ := Tor.tw_naturality L s S.g }
  have := hS.mono_f
  have := hT.mono_f
  exact ShortComplex.mono_τ₂_of_exact_of_mono φ hS.exact

omit [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] in
theorem mono_tw_of_iso {A B : Y.Modules} (e : A ≅ B) (h : Mono (Tor.tw L s B)) :
    Mono (Tor.tw L s A) := by
  have hn := Tor.tw_naturality L s e.inv
  have hA : Tor.tw L s A = e.hom ≫ (Tor.tw L s B ≫ (whiskerRightIso e.symm L).hom) := by
    change _ = e.hom ≫ (Tor.tw L s B ≫ e.inv ▷ L)
    rw [hn, Iso.hom_inv_id_assoc]
  rw [hA]
  have h2 : Mono (Tor.tw L s B ≫ (whiskerRightIso e.symm L).hom) :=
    @mono_comp _ _ _ _ _ _ h _ inferInstance
  exact @mono_comp _ _ _ _ _ _ inferInstance _ h2

theorem mono_tw_biprod (A B : Y.Modules) (hA : Mono (Tor.tw L s A)) (hB : Mono (Tor.tw L s B)) :
    Mono (Tor.tw L s (A ⊞ B)) :=
  mono_tw_of_shortExact L s (ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd biprod.inl_snd)
    (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact hA hB

theorem mono_tw_trivialSheaf (hreg : Mono (L.unitHomEquiv.symm s)) (h : ℕ) :
    Mono (Tor.tw L s (trivialSheaf Y h)) := by
  induction h with
  | zero => exact ⟨fun _ _ _ => (isZero_trivialSheaf_zero Y).eq_of_tgt _ _⟩
  | succ k ih =>
    refine mono_tw_of_iso L s (trivialSheafSuccIso Y k) (mono_tw_biprod L s _ _ ?_ ih)
    have h1 : Tor.tw L s (structureModule Y) = L.unitHomEquiv.symm s ≫ (λ_ L).inv :=
      tw_unit_eq (𝒞 := Y.Modules) (L.unitHomEquiv.symm s)
    rw [h1]
    exact mono_comp_lambda_inv (𝒞 := Y.Modules) _ hreg

end MonoFree

/-- **`MonoTwFree` holds.** -/
theorem KerTor.monoTwFree (X : Over (Spec (.of ℂ))) (L : X.left.Modules)
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] :
    KerTor.MonoTwFree X L :=
  fun σ hreg h => MonoFree.mono_tw_trivialSheaf L σ hreg h

/-- **`KerRestrictClass` with no named input.** -/
theorem KerTor.kerRestrictClass {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L]
    [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] :
    KerRestrictClass X L :=
  KerTor.kerRestrictClass_of hdim L (KerTor.monoTwFree X L)

end AbelianPetri
