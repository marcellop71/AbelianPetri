/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Statement
import StacksFrontier.AlgebraicGeometry.Divisors.RankOfModules
import StacksFrontier.AlgebraicGeometry.Reflexive.Basic
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic
import StacksFrontier.AlgebraicGeometry.TensorPowerProduct.Basic

/-!
# Sheaves on the abelian surface

The invariants the thesis computes with (Notazione 1.2, §2), defined from the library, and
the Lazarsfeld–Mukai sheaf of the Costruzione on p. 8.

* `hi F i = h^i(X, F)` and `chi F = Σ (-1)^i h^i(X, F)`;
* `rk F`, the dimension of the stalk at the generic point (Stacks 0HAF);
* `degH L F = c₁(F) · H`. On an abelian surface Riemann–Roch reads
  `χ(F ⊗ H) = χ(F) + c₁(F)·H + rk(F) H²/2` and `χ(H) = H²/2`, so
  `c₁(F)·H = χ(F ⊗ H) - χ(F) - rk(F) χ(H)`; this is taken as the definition;
* `slope`, μ_H-(semi)stability (§2, Definizione);
* Mukai's `λ(F) = ½ c₁(F)² - rk(F) χ(F)` (Notazione 1.2, with `ch₂ = χ`). When
  `NS(X) = ℤ c₁(H)`, `c₁(F) = m c₁(H)` with `c₁(F)·H = m H²`, so
  `½ c₁(F)² = (c₁(F)·H)² / (2 H²) = (c₁(F)·H)² / (4 χ(H))`; `lam` is that expression, and
  is Mukai's `λ` only under that hypothesis.

The Lazarsfeld–Mukai sheaf is defined through its dual: for a base-point-free `A` on
`C ⊂ X` and a basis `s` of `H⁰(C, A)`, `E^∨_{C,A} = ker(H⁰(C, A) ⊗ 𝒪_X → i_* A)`
(`lmDual`). The thesis works with `E = (E^∨)^∨`; for a locally free sheaf the invariants used
here and μ_H-stability pass between `E` and `E^∨` (`rk` equal, `c₁·H` and slope negated,
`χ` and `λ` equal on an abelian surface), so the chapter-2 statements are stated for `E^∨`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri

section Invariants

variable (X : Over (Spec (.of ℂ)))

/-- `h^i(X, F)`. -/
noncomputable def hi (F : X.left.Modules) (i : ℕ) : ℕ :=
  Module.finrank ℂ (cohomologyOverField ℂ X.hom F i)

/-- `χ(X, F) = Σ (-1)^i h^i(X, F)`. -/
noncomputable def chi (F : X.left.Modules) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (hi X F i : ℤ)

variable [IsIntegral X.left]

/-- The rank of `F`: the dimension of its stalk at the generic point (Stacks 0HAF). -/
noncomputable def rk (F : X.left.Modules) : ℕ :=
  (Scheme.Modules.rank F).toNat

variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- `c₁(F) · H`, by Riemann–Roch on an abelian surface (see the module docstring). -/
noncomputable def degH (F : X.left.Modules) : ℤ :=
  chi X (Scheme.Modules.tensorProductModule X.left L F) - chi X F - (rk X F : ℤ) * chi X L

/-- The μ_H-slope `c₁(F)·H / rk(F)`. -/
noncomputable def slope (F : X.left.Modules) : ℚ :=
  (degH X L F : ℚ) / (rk X F : ℚ)

/-- A coherent subsheaf of `F` of smaller positive rank. -/
def IsProperSubsheaf (F G : X.left.Modules) (ι : G ⟶ F) : Prop :=
  Mono ι ∧ G.IsCoherent ∧ 0 < rk X G ∧ rk X G < rk X F

/-- **μ_H-stable** (§2, Definizione): coherent, torsion free, of positive rank, and every
coherent subsheaf of smaller positive rank has strictly smaller slope. -/
def IsMuStable (F : X.left.Modules) : Prop :=
  F.IsCoherent ∧ Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree F ∧ 0 < rk X F ∧
    ∀ (G : X.left.Modules) (ι : G ⟶ F), IsProperSubsheaf X F G ι → slope X L G < slope X L F

/-- **μ_H-semistable**: as `IsMuStable` with `≤`. -/
def IsMuSemistable (F : X.left.Modules) : Prop :=
  F.IsCoherent ∧ Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree F ∧ 0 < rk X F ∧
    ∀ (G : X.left.Modules) (ι : G ⟶ F), IsProperSubsheaf X F G ι → slope X L G ≤ slope X L F

/-- Mukai's `λ(F) = ½ c₁(F)² - rk(F) χ(F)`, written for `NS(X) = ℤ c₁(H)`. -/
noncomputable def lam (F : X.left.Modules) : ℚ :=
  (degH X L F : ℚ) ^ 2 / (4 * (chi X L : ℚ)) - (rk X F : ℚ) * (chi X F : ℚ)

end Invariants

section LazarsfeldMukai

variable {X : Over (Spec (.of ℂ))}

/-- The evaluation map `ℂ^h ⊗ 𝒪_X → M` of sections `s₁, …, s_h` of `M`. -/
noncomputable def evalMap (M : X.left.Modules) {h : ℕ} (s : Fin h → M.sections) :
    SheafOfModules.free (Fin h) ⟶ M :=
  (M.freeHomEquiv).symm s

/-- `E^∨ = ker(ℂ^h ⊗ 𝒪_X → M)`; for `M = i_* A` and `s` a basis of `H⁰(C, A)` this is
`E^∨_{C,A,i}` (Costruzione, p. 8). -/
noncomputable def lmDual (M : X.left.Modules) {h : ℕ} (s : Fin h → M.sections) :
    X.left.Modules :=
  kernel (evalMap M s)

end LazarsfeldMukai

section CurveSheaves

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules)

/-- The closed immersion `C_t → X`. -/
noncomputable abbrev curveι (t : Γ(L, ⊤)) :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme ⟶ X.left :=
  (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι

/-- `i_* 𝒪_C(D)` on `X`, for a divisor `D` on `C_t`, through the chosen invertible module
representing the class of `D`. -/
noncomputable def pushedLineBundle (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) : X.left.Modules :=
  (Scheme.Modules.pushforward (curveι L t)).obj
    (Stacks.Picard.picardRepresentative _ (Stacks.Zeta.divisorClass (curveOf X L t) D)).obj

end CurveSheaves

end AbelianPetri
