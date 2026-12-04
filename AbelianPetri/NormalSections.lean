/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CokernelImage
import StacksFrontier.AlgebraicGeometry.Curves.SerreDuality.Duality

/-!
# Proposizione 1.8 on normal sections, through Serre duality

`ν = serre ∘ H⁰(α)`: a normal section `u ∈ H⁰(C, N_C)`, `N_C = i^*L`, is sent through an
isomorphism `α : i^*L ≅ ω_C` (adjunction, `K_X` trivial) and Serre duality on the curve
`H⁰(C, ω_C) ≃ H¹(C, 𝒪_C)^∨` (Stacks `AlgebraicGeometry.CurveDuality.serreDualityLinearEquiv`).
`ν` is a linear *equivalence*, so its values separate the points of `H¹(C, 𝒪_C)`
(`nu_separates`, proved).

Any two isomorphisms `i^*L ≅ ω_C` differ by a nonzero scalar (`H⁰(𝒪_C) = ℂ`), and the condition
`ν u (δ w) = 0` of Proposizione 1.8 is invariant under scaling, so taking `α` existentially loses
nothing.

`Pareschi18Normal` restates ingredient (a): there is a map `deform` from normal sections to
embedded first-order deformations, which is meant to be `u ↦ V(t + ε ũ)` for local lifts `ũ`
of `u`. Along `deform u`, if `A` extends with its sections then `ν u` kills `im δ`.
`pareschi18_of_normal` composes it, with `nu_separates`, into `Pareschi18`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace AbelianPetri
namespace InfBN

open Stacks.Zeta Stacks.Duality AlgebraicGeometry.CurveDuality

section Curve

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- `ω_C = H^{-1}(f^× 𝒪_{Spec ℂ})`, the relative dualizing module of the curve (Stacks 0AWI). -/
noncomputable def omegaC :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  letI : CompactSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (curveOf X L t)
  letI : QuasiSeparatedSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (curveOf X L t)
  relativeDualizingModule (curveOf X L t)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (curveOf X L t))
    (DerivedPushforward.derivedStructureSheaf (Spec (.of ℂ)))

/-- `N_C = i^*L`, the normal bundle of `C_t ⊂ X`. -/
noncomputable abbrev normalBundle :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  (Scheme.Modules.pullback (curveι L t)).obj L

/-- **Serre duality on `C_t`**: `H⁰(C, ω_C) ≃ₗ[ℂ] H¹(C, 𝒪_C)^∨`, with `H¹` in the project's
spelling. -/
noncomputable def serreC :
    cohomologyOverField ℂ (curveOf X L t) (omegaC L t) 0 ≃ₗ[ℂ]
      Module.Dual ℂ (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1) :=
  letI : CompactSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (curveOf X L t)
  letI : QuasiSeparatedSpace (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (curveOf X L t)
  (serreDualityLinearEquiv ℂ (curveOf X L t)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (curveOf X L t))
      (IsCurve.topologicalKrullDim_eq_one (f := curveOf X L t))).trans
    (structureSheafCohomologyIsoCohomologyOverField ℂ (curveOf X L t) 1).toLinearEquiv.symm.dualMap

/-- **`ν`, the normal-section pairing**: `u ∈ H⁰(C, N_C)` goes to `H⁰(C, ω_C)` by `α` and then to
`H¹(C, 𝒪_C)^∨` by Serre duality. -/
noncomputable def nu (α : normalBundle L t ≅ omegaC L t) :
    cohomologyOverField ℂ (curveOf X L t) (normalBundle L t) 0 ≃ₗ[ℂ]
      Module.Dual ℂ (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1) :=
  (cohomologyOverFieldIso ℂ (curveOf X L t) α 0).toLinearEquiv.trans (serreC L t)

omit [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- **Ingredient (b): the normal sections separate `H¹(C, 𝒪_C)`.** -/
theorem nu_separates (α : normalBundle L t ≅ omegaC L t)
    (η : cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1) (hη : η ≠ 0) :
    ∃ u, nu L t α u η ≠ 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ
      (cohomologyOverField ℂ (curveOf X L t) (structureModule _) 1), φ η ≠ 0 := by
    by_contra h
    push Not at h
    exact hη ((Module.forall_dual_apply_eq_zero_iff ℂ η).1 h)
  exact ⟨(nu L t α).symm φ, by rwa [LinearEquiv.apply_symm_apply]⟩

end Curve

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules)

/-- **Adjunction on `C_t ⊂ X`** (`K_X` trivial): `N_C = i^*L ≅ ω_C`. Not needed by the
composition, because `Pareschi18Normal` carries its own `α`; it is what a proof of
`Pareschi18Normal` uses. Route: MMP `MMP.Mori.nonempty_pullback_canonical_twist_iso_zeroScheme`
gives `i^*(Ω²_X ⊗ L) ≅ Ω¹_C`, then `Ω²_X ≅ 𝒪_X` on the abelian surface, then `Ω¹_C ≅ ω_C` on a
smooth curve. -/
def NormalIsCanonical : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme],
    Nonempty (normalBundle L t ≅ omegaC L t)

/-- **Proposizione 1.8, ingredient (a), with `ν` explicit**: for the thesis's Costruzione, an
isomorphism `α : N_C ≅ ω_C`, and the deformation `deform u = V(t + ε u)` of each normal section
`u`, extending `A` with its sections along `deform u` forces `ν u ⊥ im δ`. -/
def Pareschi18Normal (n : ℕ) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    IsCanonicalDivisor (curveOf X L t) K → IsBasePointFree (curveOf X L t) D →
    2 ≤ h0 (curveOf X L t) D → divDeg D < n →
    ∀ s, IsLMData L t D s →
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1)
      (α : normalBundle L t ≅ omegaC L t)
      (deform : cohomologyOverField ℂ (curveOf X L t) (normalBundle L t) 0 →
        EmbeddedFirstOrder X L t),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d ∧
      ∀ u, ExtendsWithSections (deform u) D → ∀ w, nu L t α u (c.delta d w) = 0

variable {X L} {n : ℕ}

/-- Ingredient (a) plus ingredient (b) (`nu_separates`, proved) give `Pareschi18`. -/
theorem pareschi18_of_normal (h : Pareschi18Normal X L n) : Pareschi18 X L n := by
  intro t _ _ _ _ D K hK hD h2 hdeg s hs
  obtain ⟨c, d, α, deform, hex, h18⟩ := h t D K hK hD h2 hdeg s hs
  refine ⟨c, d, hex, fun w hw => ?_⟩
  obtain ⟨u, hu⟩ := nu_separates L t α _ hw
  exact ⟨deform u, fun he => hu (h18 u he w)⟩

/-- `InfinitesimalCriterion` from generic smoothness, the Sard step and ingredient (a). -/
theorem infinitesimalCriterion_of_normal [IsIntegral X.left] [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hsard : SardStep X L n) (hp : Pareschi18Normal X L n) :
    InfinitesimalCriterion X L n :=
  infinitesimalCriterion_of hsm hsard (pareschi18_of_normal hp)

end InfBN
end AbelianPetri

namespace AbelianPetri

/-- The 4 named statements left, Prop. 1.8 on normal sections. -/
def SurfaceBackground54 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelClass X L ∧ InfBN.SmoothGenerically X L n ∧ InfBN.SardStep X L n ∧
    InfBN.Pareschi18Normal X L n

/-- **The thesis's theorem from 4 named statements**, Prop. 1.8 paired through Serre duality. -/
theorem mainTheorem_of_54
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground54 X L n) :
    MainTheorem :=
  mainTheorem_of_53 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, hsm, hsard, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨hc, hsm, hsard, InfBN.pareschi18_of_normal hp⟩

end AbelianPetri
