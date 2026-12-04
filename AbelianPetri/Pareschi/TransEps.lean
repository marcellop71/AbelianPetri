/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.EpsLinear
import AbelianPetri.Pareschi.PullTw
import AbelianPetri.TranslationNormal

/-!
# `TranslationEpsSplit (nTrans L t)` from the relation on `π_* A_ε`

The construction of `Pε, m, q, sε` is generic in the deformation (`EpsPush`, `EpsLinear`); for the
translation `C × Spec ℂ[ε] → X[ε]` by `ξ` what is left is the relation `t· = ε·(nTrans ξ)·` on
`Pε` (`TranslationTwist`, named). Sign: `IsTranslationNormal` normalises `iota v = g^* t`, i.e.
`t = +ε ñ`, opposite to the linear case (`t = -ε s'`); `EpsSplitData` is met with `q, sε` negated.

`nTrans` and its definitions are those of `AbelianPetri.TranslationNormal`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped MonObj

noncomputable local instance teModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance teModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri

namespace TransEps

open Stacks.Zeta Costr InfBN Linear SplitBuild TorPart Deform EpsSeqZ EpsPush EpsLinear Sard EpsSeq

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
variable (L) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [hN : AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]
  [Flat (curveOf X L t)]

/-- **Named: on `Pε = pr_* ι_* A_ε` for the translation by `ξ`, `t· = ε·(nTrans ξ)·`.** For every
invertible `A_ε` on `C[ε]` restricting to `𝒪_C(D)`: `t· = q ≫ D' ≫ m ▷ L` with `D'` the
multiplication by `nTrans ξ` through the projection map (`g^* t = iota v`, `v ↦ nTrans ξ`). -/
def TranslationTwist (ξ : TangentVector X) : Prop :=
  ∀ σ : L.sections, σ.eval (op ⊤) = t →
    ∀ (Aε : (translationDeform L t ξ).Z.Modules) [Aε.IsQuasicoherent]
      (e : (Scheme.Modules.pullback (translationDeform L t ξ).j).obj Aε ≅ lineBundle L t D),
      Stacks.Ample.IsInvertibleModule (translationDeform L t ξ).Z Aε →
      ∃ D' : pushedLineBundle L t D ⟶ pushedLineBundle L t D ⊗ L,
        AbelianPetri.Tor.tw L σ ((F (translationDeform L t ξ)).obj Aε) =
          qX _ Aε D e ≫ D' ≫ mX _ Aε D e ▷ L ∧
        (Scheme.Modules.pushforward (curveι L t)).map
            ((ρ_ _).inv ≫ _ ◁ uMap L t (nTrans L t ξ)) =
          D' ≫ projMap (curveι L t) L (lineBundle L t D)

theorem neg_exact {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {A B C : 𝒜} (m : A ⟶ B) (q : B ⟶ C)
    (h0 : m ≫ q = 0) (h : (ShortComplex.mk m q h0).Exact)
    (h0' : m ≫ (-q) = 0) : (ShortComplex.mk m (-q) h0').Exact := by
  have : Mono (-𝟙 C) := ⟨fun g k hgk => by
    simpa [Preadditive.comp_neg] using congrArg (· ≫ (-𝟙 C)) hgk⟩
  let φ : ShortComplex.mk m q h0 ⟶ ShortComplex.mk m (-q) h0' :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := -𝟙 _, comm₁₂ := by simp, comm₂₃ := by simp }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h

omit [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L] [Flat X.hom]
    [LocallyOfFinitePresentation X.hom] [IsIntegral X.left] hN in
/-- **`TranslationEpsSplit (nTrans L t)` from `TranslationTwist`.** -/
theorem translationEpsSplit_of (hT : ∀ ξ, TranslationTwist L t D ξ) :
    TranslationEpsSplit L t D s (nTrans L t) := by
  intro ξ hext σ hσ
  obtain ⟨Aε, hA, ⟨e⟩, hrank⟩ := hext
  have : Aε.IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule Aε
  have : Stacks.SheafOfModules.IsInvertible (translationDeform L t ξ).Z.presheaf
      (translationDeform L t ξ).Z.ringCatSheaf.property Aε := hA
  have : Flat (gε (translationDeform L t ξ)) := (translationDeform L t ξ).flat
  obtain ⟨hm, hex⟩ := mono_exact (translationDeform L t ξ) Aε D e
  obtain ⟨sε, hsε⟩ : ∃ sε : (evSeq L t D s).X₂ ⟶ (F (translationDeform L t ξ)).obj Aε,
      sε ≫ qX (translationDeform L t ξ) Aε D e = (evSeq L t D s).g :=
    Plumb.exists_lift_free X.hom (qX (translationDeform L t ξ) Aε D e)
    (surjective_h0_qX (translationDeform L t ξ) Aε D e hA hrank) (evSeq L t D s).g
  obtain ⟨D', hrel, hD⟩ := hT ξ σ hσ Aε e hA
  have h0' : mX (translationDeform L t ξ) Aε D e ≫ (-qX (translationDeform L t ξ) Aε D e) = 0 := by
    rw [Preadditive.comp_neg, mX_qX, neg_zero]
  refine ⟨_, mX _ Aε D e, -qX _ Aε D e, h0', -sε, D', hm,
    neg_exact _ _ (mX_qX _ Aε D e) hex h0', ?_, ?_, hD⟩
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, hsε]
  · rw [hrel, Preadditive.neg_comp, neg_neg]

end TransEps
end AbelianPetri
