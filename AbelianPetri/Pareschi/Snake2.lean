/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Snake

/-!
# The Tor map covers `ker(coker τ₁ → coker τ₂)`

For `φ : S₁ ⟶ S₂` of short exact sequences with `τ₂` mono, `τ₃ = 0`, and `τ : S₁.X₂ → S₂.X₁`
a lift of `τ₂` through `S₂.f`, the map `S₁.X₂ → ker(coker τ₁ → coker τ₂)`, `x ↦ [τ x]`, is epi
(it is `S₁.g` followed by the snake isomorphism `S₁.X₃ ≅ ker`).
-/

open CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Snake

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {S₁ S₂ : ShortComplex 𝒜}
  (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)

theorem lift_comp_cokernelMap (τ : S₁.X₂ ⟶ S₂.X₁) (hτ : τ ≫ S₂.f = φ.τ₂) :
    (τ ≫ cokernel.π φ.τ₁) ≫ cokernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂ = 0 := by
  rw [Category.assoc, cokernel.π_desc, ← Category.assoc, hτ, cokernel.condition]

include h₁ h₂ in
theorem epi_lift_kernel_cokernelMap [Mono φ.τ₂] (h₃ : φ.τ₃ = 0) (τ : S₁.X₂ ⟶ S₂.X₁)
    (hτ : τ ≫ S₂.f = φ.τ₂) :
    Epi (kernel.lift _ (τ ≫ cokernel.π φ.τ₁) (lift_comp_cokernelMap φ τ hτ)) := by
  let SI := snakeInput h₁ h₂ φ
  have hδ : Mono SI.L₂'.f := SI.mono_δ (isZero_kernel_of_mono φ.τ₂)
  have hex := SI.L₂'_exact
  have hE : Epi (kernel.lift SI.L₂'.g SI.L₂'.f SI.L₂'.zero) :=
    (ShortComplex.exact_iff_epi_kernel_lift _).1 hex
  have hg : S₁.g ≫ φ.τ₃ = 0 := by rw [h₃, comp_zero]
  have hι : IsIso (kernel.ι φ.τ₃) := by
    rw [h₃]; infer_instance
  have hl : Epi (kernel.lift φ.τ₃ S₁.g hg) := by
    have : kernel.lift φ.τ₃ S₁.g hg = S₁.g ≫ inv (kernel.ι φ.τ₃) := by
      rw [← cancel_mono (kernel.ι φ.τ₃), kernel.lift_ι, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
    rw [this]
    have := h₁.epi_g
    infer_instance
  -- the snake map on `S₁.g`
  have key : kernel.lift φ.τ₃ S₁.g hg ≫ SI.δ = τ ≫ cokernel.π φ.τ₁ := by
    let p : S₁.X₂ ⟶ SI.P := pullback.lift (𝟙 _) (kernel.lift φ.τ₃ S₁.g hg) (by
      change 𝟙 _ ≫ S₁.g = kernel.lift φ.τ₃ S₁.g hg ≫ kernel.ι φ.τ₃
      rw [kernel.lift_ι, Category.id_comp])
    have hp : p ≫ SI.φ₁ = τ := by
      have hm := h₂.mono_f
      refine hm.right_cancellation _ _ ?_
      erw [Category.assoc, SI.φ₁_L₂_f]
      rw [hτ]
      erw [pullback.lift_fst_assoc, Category.id_comp]
      rfl
    have h1 : kernel.lift φ.τ₃ S₁.g hg = p ≫ pullback.snd _ _ := by
      exact (pullback.lift_snd _ _ _).symm
    rw [h1]
    erw [Category.assoc, SI.snd_δ]
    rw [← Category.assoc, hp]
    rfl
  have heq : kernel.lift _ (τ ≫ cokernel.π φ.τ₁) (lift_comp_cokernelMap φ τ hτ) =
      kernel.lift φ.τ₃ S₁.g hg ≫ kernel.lift SI.L₂'.g SI.L₂'.f SI.L₂'.zero := by
    apply (cancel_mono (kernel.ι (cokernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂))).1
    rw [kernel.lift_ι]
    erw [Category.assoc, kernel.lift_ι]
    exact key.symm
  rw [heq]
  exact @epi_comp _ _ _ _ _ _ hl _ hE

end Snake
end AbelianPetri
