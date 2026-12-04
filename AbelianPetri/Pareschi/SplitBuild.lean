/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.Deform

/-!
# Pareschi's split from an ε-module on `X`

`EpsSplitData u`: a module `Pε` on `X` with `0 → i_*A →m Pε →q i_*A` exact, the sections `s`
lifting through `q`, and `t· = -ε D'` on `Pε` (`ε = q ≫ m`) for a `D' : i_*A → i_*A ⊗ L` with
`i_*(u·) = D' ≫ projMap` (for the linear case `D' = s'·`, `Pε = π_*A_ε`). From it,
`PushoutSplit u` (`pushoutSplit_of_epsSplitData`): the Tor map `κ` (`TorPart.torData`), the split
`ρ = (φ')^♭` (`Deform.star_of_epsModule'`, `Deform.rho_of_star`), and the identity on `ker r`
(`Core.split_identity`, with `β_{N,N} = 𝟙`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable local instance sbModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance sbModulesSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace SplitBuild

open TorPart Deform

section Generic

variable {Y : Scheme.{0}} (L : Y.Modules)
  [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L] (σ : L.sections)
  [SheafOfModules.IsInvertible
    (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.sheaf.obj
    (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.ringCatSheaf.property
    ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L)]

/-- **The split from an ε-module**, generic. -/
theorem split_of_epsModule (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (A : (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.Modules)
    (eA : S.X₃ ≅ (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A)
    (hm : Mono (AbelianPetri.Tor.tw L σ S.X₂))
    (u : 𝟙_ _ ⟶ (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L)
    {Pε : Y.Modules} (m : (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A ⟶ Pε)
    (hmono : Mono m) (q : Pε ⟶ (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A)
    (hmq0 : m ≫ q = 0) (hmq : (ShortComplex.mk m q hmq0).Exact) (s : S.X₂ ⟶ Pε)
    (hs : s ≫ q = S.g ≫ eA.hom)
    (D' : (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A ⟶
      (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).obj A ⊗ L)
    (hσ : AbelianPetri.Tor.tw L σ Pε = -(q ≫ D' ≫ m ▷ L))
    (hD : (Scheme.Modules.pushforward (AbelianPetri.Tor.iz L σ)).map ((ρ_ A).inv ≫ A ◁ u) =
      D' ≫ projMap (AbelianPetri.Tor.iz L σ) L A) :
    ∃ (T : (AlgebraicGeometry.zeroScheme Y L (σ.eval (op ⊤))).subscheme.Modules)
      (ρ : (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj S.X₁ ⟶ T)
      (κ : T ⟶ (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L ⊗
        (Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj S.X₁),
      κ ≫ _ ◁ Abelian.factorThruImage
          ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) = 0 ∧
      kernel.ι ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) ≫ ρ ≫ κ =
        ((λ_ _).inv ≫ u ▷ _) ≫
          _ ◁ kernel.ι ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).map S.f) := by
  have := hmono
  refine split_of_rho L σ S hS A eA hm u fun τ hτ => ?_
  have hev : S.f ≫ S.g ≫ eA.hom = 0 := by rw [← Category.assoc, S.zero, zero_comp]
  obtain ⟨φ', hφ⟩ := star_of_epsModule' L σ S (S.g ≫ eA.hom) hev m q hmq0 hmq s hs D' hσ τ hτ
  exact ⟨_, rho_of_star L σ S A eA u D' hD τ φ' hφ⟩

end Generic

section Project

open Stacks.Zeta Costr InfBN Linear LinLift Split

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules}
  [SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L]
  [Flat X.hom] [LocallyOfFinitePresentation X.hom] [IsIntegral X.left]
variable (L) (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
  [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
  [hN : AlgebraicGeometry.SheafOfModules.IsInvertible
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
    (normalBundle L t)]

/-- **An ε-module on `X` for `u`.** `Pε` with `0 → i_*A →m Pε →q i_*A` exact, the sections `s`
lifting through `q`, and `t· = -ε D'` on `Pε` (`ε = q ≫ m`), where `D' : i_*A → i_*A ⊗ L` is
`u ·` through the projection map. -/
def EpsSplitData (u : H0N L t) : Prop :=
  ∀ σ : L.sections, σ.eval (op ⊤) = t →
    ∃ (Pε : X.left.Modules) (m : pushedLineBundle L t D ⟶ Pε) (q : Pε ⟶ pushedLineBundle L t D)
      (hmq0 : m ≫ q = 0) (sε : (evSeq L t D s).X₂ ⟶ Pε)
      (D' : pushedLineBundle L t D ⟶ pushedLineBundle L t D ⊗ L),
      Mono m ∧ (ShortComplex.mk m q hmq0).Exact ∧ sε ≫ q = (evSeq L t D s).g ∧
      AbelianPetri.Tor.tw L σ Pε = -(q ≫ D' ≫ m ▷ L) ∧
      (Scheme.Modules.pushforward (curveι L t)).map ((ρ_ _).inv ≫ _ ◁ uMap L t u) =
        D' ≫ projMap (curveι L t) L (lineBundle L t D)

omit [GrpObj X] [Flat X.hom] [LocallyOfFinitePresentation X.hom] in
/-- **`PushoutSplit` from an ε-module.** -/
theorem pushoutSplit_of_epsSplitData (hs : IsLMData L t D s) (ht : t ≠ 0) (u : H0N L t)
    (h : EpsSplitData L t D s u) : PushoutSplit L t D s u := by
  obtain ⟨σ, rfl⟩ : ∃ σ : L.sections, σ.eval (op ⊤) = t :=
    ⟨_, Stacks.SheafOfModules.sectionsOfTop_eval_top L t⟩
  obtain ⟨Pε, m, q, hmq0, sε, D', hmono, hmq, hsε, hσ, hD⟩ := h σ rfl
  have hreg := isRegularSection_of_eval_top_ne_zero L σ ht
  have hS := KerTor.evSeq_shortExact L _ D s hs
  have hm := KerTor.monoTwFree X L σ hreg (h0 (curveOf X L (σ.eval (op ⊤))) D)
  let : SheafOfModules.IsInvertible
      (AlgebraicGeometry.zeroScheme X.left L (σ.eval (op ⊤))).subscheme.sheaf.obj
      (AlgebraicGeometry.zeroScheme X.left L (σ.eval (op ⊤))).subscheme.ringCatSheaf.property
      ((Scheme.Modules.pullback (AbelianPetri.Tor.iz L σ)).obj L) :=
    hN
  exact split_of_epsModule L σ (evSeq L _ D s) hS (lineBundle L _ D) (Iso.refl _) hm
    (uMap L _ u) m hmono q hmq0 hmq sε (by erw [Category.comp_id]; exact hsε) D' hσ hD

/-- **Named: the linear deformation gives an ε-module.** -/
def LinearEpsSplit : Prop :=
  ∀ (ht : t ≠ 0) (s' : Γ(L, ⊤)), ExtendsWithSections (linearDeform ht s') D →
    EpsSplitData L t D s (normalOfLinear L t s')

omit [GrpObj X] in
theorem linearCover_of_epsSplit (hs : IsLMData L t D s) (h : LinearEpsSplit L t D s) :
    LinearCover L t D K s :=
  fun ht s' hext => coverFor_of_pushoutSplit L t D K s _
    (pushoutSplit_of_epsSplitData L t D s hs ht _ (h ht s' hext))

/-- **Named: the translations give an ε-module.** -/
def TranslationEpsSplit (nT : TangentVector X → H0N L t) : Prop :=
  ∀ ξ, ExtendsWithSections (translationDeform L t ξ) D → EpsSplitData L t D s (nT ξ)

omit [Flat X.hom] [LocallyOfFinitePresentation X.hom] in
theorem translationCover_of_epsSplit (hs : IsLMData L t D s) (ht : t ≠ 0)
    (nT : TangentVector X → H0N L t) (h : TranslationEpsSplit L t D s nT) :
    TranslationCover L t D K s nT :=
  fun ξ hext => coverFor_of_pushoutSplit L t D K s _
    (pushoutSplit_of_epsSplitData L t D s hs ht _ (h ξ hext))

/-- **Named (general): pulling back `s'·` along `i` is `s'|_C ·`** (Stacks 01CD, the comparison
`i^*(M ⊗ L) ≅ i^*M ⊗ i^*L` on a section). -/
def PullbackTwist (s' : Γ(L, ⊤)) : Prop :=
  ∀ σ' : L.sections, σ'.eval (op ⊤) = s' → ∀ M : X.left.Modules,
    (Scheme.Modules.pullback (curveι L t)).map ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm σ') ≫
        (pbTensor (curveι L t) M L).hom =
      (ρ_ _).inv ≫ _ ◁ uMap L t (normalOfLinear L t s')

/-- **Named: `π_* A_ε` is an ε-module on `X` with `t = -ε s'`.** (`Pε = π_*A_ε`,
`π : Z → X`, `m, q` from `Sard.epsSequence`, `sε` from lifted sections; on `Z = V(t + εs')`
multiplication by `t` is `-ε s'`.) -/
def LinearEpsModule : Prop :=
  ∀ (ht : t ≠ 0) (s' : Γ(L, ⊤)), ExtendsWithSections (linearDeform ht s') D →
    ∀ σ σ' : L.sections, σ.eval (op ⊤) = t → σ'.eval (op ⊤) = s' →
    ∃ (Pε : X.left.Modules) (m : pushedLineBundle L t D ⟶ Pε) (q : Pε ⟶ pushedLineBundle L t D)
      (hmq0 : m ≫ q = 0) (sε : (evSeq L t D s).X₂ ⟶ Pε),
      Mono m ∧ (ShortComplex.mk m q hmq0).Exact ∧ sε ≫ q = (evSeq L t D s).g ∧
      AbelianPetri.Tor.tw L σ Pε =
        -(q ≫ AbelianPetri.Tor.tw L σ' (pushedLineBundle L t D) ≫ m ▷ L)

omit [GrpObj X] hN in
theorem linearEpsSplit_of (hTW : ∀ s', PullbackTwist L t s') (hE : LinearEpsModule L t D s) :
    LinearEpsSplit L t D s := by
  intro ht s' hext σ hσt
  obtain ⟨σ', hσ'⟩ : ∃ σ' : L.sections, σ'.eval (op ⊤) = s' :=
    ⟨_, Stacks.SheafOfModules.sectionsOfTop_eval_top L s'⟩
  obtain ⟨Pε, m, q, hmq0, sε, hm, hmq, hsε, hrel⟩ := hE ht s' hext σ σ' hσt hσ'
  refine ⟨Pε, m, q, hmq0, sε, AbelianPetri.Tor.tw L σ' _, hm, hmq, hsε, hrel, ?_⟩
  exact projTwist_of_pullbackTwist (curveι L t) L _ _ (hTW s' σ' hσ') (lineBundle L t D)

end Project

end SplitBuild
end AbelianPetri
