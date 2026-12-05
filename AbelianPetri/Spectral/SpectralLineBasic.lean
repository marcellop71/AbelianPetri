/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.PencilEnd

/-!
# Pointwise notions for an endomorphism of a sheaf of modules: definitions

Plan J v2, lemma C5: the two stalkwise notions shared by the files `SpectralLine*.lean` and
`NotSquare*.lean`. Only definitions and their unfolding lemmas; nothing is proved here about the
kernel family.

* `VanishesAt W z`: the morphism `W : F ⟶ G` is zero at the point `z`, i.e. its stalk maps
  `F_z` into `𝔪_z G_z` (for `G` finite locally free: `W ⊗ κ(z) = 0`).
* `IsCyclicAt Y a z`: the stalk `F_z` has a basis `(v, Y v)` in which `Y` is the companion
  matrix of `y² - a`: there is `Φ : 𝒪_z × 𝒪_z ≃ F_z` with `Y (Φ (r, s)) = Φ (a s, r)`. This is
  the form of `Spectral.exists_cyclic_equiv` and the input of
  `DoubleCover.nonempty_linearEquiv_of_cyclic`: `F_z` is free of rank one over
  `𝒪_z[y]/(y² - a)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

namespace AbelianPetri.Spectral.SpectralLine

variable {W : Scheme.{0}}

/-- `W : F ⟶ G` is zero at the point `z`: its stalk maps `F_z` into `𝔪_z G_z`. -/
def VanishesAt {F G : W.Modules} (u : F ⟶ G) (z : W) : Prop :=
  ∀ m : modStalk F z, stalkHom u z m ∈
    (IsLocalRing.maximalIdeal (ringStalk W.sheaf z)) •
      (⊤ : Submodule (ringStalk W.sheaf z) (modStalk G z))

/-- `Y : F ⟶ F` is, at `z`, the companion matrix of `y² - a` in a basis `(v, Y v)` of `F_z`. -/
def IsCyclicAt {F : W.Modules} (Y : F ⟶ F) (a : Γ(W, ⊤)) (z : W) : Prop :=
  ∃ Φ : (ringStalk W.sheaf z × ringStalk W.sheaf z) ≃ₗ[ringStalk W.sheaf z] modStalk F z,
    ∀ x : ringStalk W.sheaf z × ringStalk W.sheaf z,
      stalkHom Y z (Φ x) =
        Φ ((TopCat.Presheaf.germ W.sheaf.obj ⊤ z trivial).hom a * x.2, x.1)

end AbelianPetri.Spectral.SpectralLine
