/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import Mathlib

/-!
# The split identity in a symmetric monoidal category

`k ≫ ρ ≫ κ = u · k` from three equations after twisting by `N` and precomposing an epi:
the deformation equation (`h1`), the definition of the Tor map (`h2`), and `β_{N,N} = 𝟙`
(true for invertible sheaves, `Stacks.SelfBraidingInvertible`).
-/

open CategoryTheory MonoidalCategory

namespace AbelianPetri
namespace Core

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]

theorem twL_braiding {N : 𝒞} (u : 𝟙_ 𝒞 ⟶ N) (M : 𝒞) :
    ((λ_ M).inv ≫ u ▷ M) ≫ (β_ N M).hom = (ρ_ M).inv ≫ M ◁ u := by
  rw [Category.assoc, BraidedCategory.braiding_naturality_left, ← Category.assoc,
    braiding_tensorUnit_left]
  simp

/-- The coherence step: `k ⊗ n ↦ (n ⊗ k) ⊗ u` equals `k ⊗ n ↦ (u ⊗ k) ⊗ n` when `β_{N,N} = 𝟙`. -/
theorem swap_twist {N K : 𝒞} (u : 𝟙_ 𝒞 ⟶ N) (hβ : (β_ N N).hom = 𝟙 _) :
    (β_ K N).hom ≫ (ρ_ (N ⊗ K)).inv ≫ (N ⊗ K) ◁ u = ((λ_ K).inv ≫ u ▷ K) ▷ N := by
  rw [← twL_braiding, BraidedCategory.braiding_tensor_right_hom, hβ]
  simp only [MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    Category.assoc]
  rw [← whisker_exchange_assoc]
  rw [← leftUnitor_inv_naturality_assoc, SymmetricCategory.symmetry_assoc]
  simp only [comp_whiskerRight]
  monoidal

theorem split_identity [Preadditive 𝒞] {E O A K N : 𝒞} (k : K ⟶ E) (u : 𝟙_ 𝒞 ⟶ N)
    (ρ : E ⟶ A) (κ : A ⟶ N ⊗ E) (γ : O ⟶ K ⊗ N) [Epi γ] (ev : O ⟶ A)
    [(tensorRight N).Faithful] (hβ : (β_ N N).hom = 𝟙 _)
    (h1 : γ ≫ (k ≫ ρ) ▷ N = ev ≫ (ρ_ A).inv ≫ A ◁ u)
    (h2 : ev ≫ κ = γ ≫ k ▷ N ≫ (β_ E N).hom) :
    k ≫ ρ ≫ κ = (λ_ K).inv ≫ u ▷ K ≫ N ◁ k := by
  apply (tensorRight N).map_injective
  change (k ≫ ρ ≫ κ) ▷ N = ((λ_ K).inv ≫ u ▷ K ≫ N ◁ k) ▷ N
  rw [← cancel_epi γ, ← Category.assoc, comp_whiskerRight, ← Category.assoc, h1]
  have e1 : (ρ_ A).inv ≫ A ◁ u ≫ κ ▷ N = κ ≫ (ρ_ (N ⊗ E)).inv ≫ (N ⊗ E) ◁ u := by
    rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc]
  rw [Category.assoc, Category.assoc, e1, ← Category.assoc ev, h2]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc]
  have e2 : N ◁ k ≫ (ρ_ (N ⊗ E)).inv ≫ (N ⊗ E) ◁ u =
      (ρ_ (N ⊗ K)).inv ≫ (N ⊗ K) ◁ u ≫ (N ◁ k) ▷ N := by
    rw [rightUnitor_inv_naturality_assoc, whisker_exchange]
  rw [e2, reassoc_of% (swap_twist (K := K) u hβ)]
  simp only [comp_whiskerRight, Category.assoc]

end Core
end AbelianPetri
