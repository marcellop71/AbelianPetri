/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# `ker(coker τ₁ → coker τ₂) ≅ S₁.X₃` when `τ₃ = 0`

For a morphism `φ : S₁ ⟶ S₂` of short exact sequences in an abelian category with `τ₁`, `τ₂`
mono and `τ₃ = 0`, the snake lemma gives `0 → S₁.X₃ → coker τ₁ → coker τ₂` exact
(`nonempty_kernel_cokernelMap_iso`). With `S₂ = (E^∨ → 𝒪^h → i_*A)`, `S₁ = S₂ ⊗ L⁻¹` and
`φ = t·`, this is `ker r = Tor₁(i_*A, 𝒪_C) = i_*A ⊗ L⁻¹`, the algebraic core of Lemma 1.6.
-/

open CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Snake

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {S₁ S₂ : ShortComplex 𝒜}
  (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)

/-- The snake input of a morphism of short exact sequences. -/
noncomputable def snakeInput : ShortComplex.SnakeInput 𝒜 where
  L₀ :=
    { f := kernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂
      g := kernel.map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃
      zero := by ext; simp }
  L₁ := S₁
  L₂ := S₂
  L₃ :=
    { f := cokernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂
      g := cokernel.map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃
      zero := by ext; simp }
  v₀₁ :=
    { τ₁ := kernel.ι _
      τ₂ := kernel.ι _
      τ₃ := kernel.ι _ }
  v₁₂ := φ
  v₂₃ :=
    { τ₁ := cokernel.π _
      τ₂ := cokernel.π _
      τ₃ := cokernel.π _ }
  h₀ := by
    apply ShortComplex.isLimitOfIsLimitπ <;>
      apply (KernelFork.isLimitMapConeEquiv _ _).2 <;> exact kernelIsKernel _
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ <;>
      apply (CokernelCofork.isColimitMapCoconeEquiv _ _).2 <;> exact cokernelIsCokernel _
  epi_L₁_g := h₁.epi_g
  mono_L₂_f := h₂.mono_f
  L₁_exact := h₁.exact
  L₂_exact := h₂.exact

include h₁ h₂ in
/-- **`ker(coker τ₁ → coker τ₂) ≅ S₁.X₃`** for `τ₂` mono and `τ₃ = 0`. -/
theorem nonempty_kernel_cokernelMap_iso [Mono φ.τ₂] (h₃ : φ.τ₃ = 0) :
    Nonempty (kernel (cokernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂) ≅ S₁.X₃) := by
  let SI := snakeInput h₁ h₂ φ
  have hδ : Mono SI.L₂'.f := SI.mono_δ (isZero_kernel_of_mono φ.τ₂)
  have hK := SI.L₂'_exact.fIsKernel
  let e₁ : kernel (cokernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂) ≅ kernel φ.τ₃ :=
    (IsLimit.conePointUniqueUpToIso (kernelIsKernel _) hK)
  exact ⟨e₁ ≪≫ kernelIsoOfEq h₃ ≪≫ kernelZeroIsoSource⟩

end Snake
end AbelianPetri
