/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLReduced

/-!
# The Costruzione of p. 11 on `C_t`, from Lemma 1.6 and Osservazione 1.7

`r = i^*(E^∨ ↪ 𝒪_X^h) : i^*E^∨ → i^*𝒪_X^h`; `0 → ker r → i^*E^∨ → im r → 0` twisted by
`B = 𝒪_C(K - D)` is the sequence of the Costruzione: its middle term is `twistSheaf` on the nose.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable local instance costrModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace Costr

section Abstract

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]

theorem kernel_ι_factorThruImage {P Q : 𝒜} (r : P ⟶ Q) :
    kernel.ι r ≫ Abelian.factorThruImage r = 0 := by
  rw [← cancel_mono (Abelian.image.ι r), Category.assoc, Abelian.image.fac, kernel.condition,
    zero_comp]

/-- `0 → ker r → P → im r → 0`. -/
theorem shortExact_kernel_image {P Q : 𝒜} (r : P ⟶ Q) :
    (ShortComplex.mk (kernel.ι r) (Abelian.factorThruImage r)
      (kernel_ι_factorThruImage r)).ShortExact := by
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  refine ShortComplex.exact_of_f_is_kernel _ ?_
  refine KernelFork.IsLimit.ofι _ _ (fun {W} k hk => kernel.lift r k (by
      rw [← Abelian.image.fac r, ← Category.assoc, hk, zero_comp]))
    (fun k hk => kernel.lift_ι _ _ _) (fun k hk m hm => ?_)
  apply (cancel_mono (kernel.ι r)).1
  rw [hm, kernel.lift_ι]

/-- For an exact `P →f Q →g R → 0`-type complex, `0 → im f → Q → R` is exact. -/
theorem exact_image_ι {S : ShortComplex 𝒜} (hS : S.Exact) :
    (ShortComplex.mk (Abelian.image.ι S.f) S.g (by
      rw [← cancel_epi (Abelian.factorThruImage S.f), ← Category.assoc, Abelian.image.fac,
        S.zero, comp_zero])).Exact := by
  let φ : S ⟶ ShortComplex.mk (Abelian.image.ι S.f) S.g (by
      rw [← cancel_epi (Abelian.factorThruImage S.f), ← Category.assoc, Abelian.image.fac,
        S.zero, comp_zero]) :=
    { τ₁ := Abelian.factorThruImage S.f, τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := by simp
      comm₂₃ := by simp }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hS

end Abstract

instance tensorLeft_preservesZeroMorphisms {Y : Scheme.{0}} (B : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property B] :
    (tensorLeft B).PreservesZeroMorphisms := by
  have := isEquivalence_tensorLeft Y B
  infer_instance

/-- Tensoring by an invertible module keeps a sequence short exact. -/
theorem shortExact_tensorLeft {Y : Scheme.{0}} (B : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property B]
    {S : ShortComplex Y.Modules} (hS : S.ShortExact) :
    (S.map (tensorLeft B)).ShortExact := by
  have := isEquivalence_tensorLeft Y B
  exact hS.map_of_exact (tensorLeft B)

section Curve

open Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)

instance lineBundle_isInvertible
    (E : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (lineBundle L t E) :=
  (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t)
      E)).property.toAlgebraicGeometry

/-- The evaluation sequence `E^∨ → 𝒪_X^h → i_*A` on `X`. -/
noncomputable def evSeq : ShortComplex X.left.Modules :=
  ShortComplex.mk (kernel.ι (evalMap (pushedLineBundle L t D) s))
      (evalMap (pushedLineBundle L t D) s)
    (kernel.condition (evalMap (pushedLineBundle L t D) s))

/-- `r = i^*(E^∨ ↪ 𝒪_X^h)`. -/
noncomputable def restrictIncl :
    (Scheme.Modules.pullback (curveι L t)).obj (evSeq L t D s).X₁ ⟶
      (Scheme.Modules.pullback (curveι L t)).obj (evSeq L t D s).X₂ :=
  (Scheme.Modules.pullback (curveι L t)).map (evSeq L t D s).f

/-- The sequence of the Costruzione: `0 → ker r → i^*E^∨ → im r → 0` tensored by `𝒪_C(K - D)`. -/
noncomputable def costrSeq :
    ShortComplex (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  (ShortComplex.mk _ _ (kernel_ι_factorThruImage (restrictIncl L t D s))).map
    (tensorLeft (lineBundle L t (K - D)))

theorem costrSeq_shortExact : (costrSeq L t D K s).ShortExact :=
  shortExact_tensorLeft _ (shortExact_kernel_image _)

/-- The middle term is `twistSheaf` on the nose. -/
noncomputable def costrSeqX₂Iso : (costrSeq L t D K s).X₂ ≅ twistSheaf L t D K s := Iso.refl _

/-- **The Costruzione from Lemma 1.6 (`e₁`) and Osservazione 1.7 (`o`).** -/
noncomputable def costruzioneOf
    (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _)
    (o : letI := Stacks.Zeta.ffAlg (curveOf X L t)
      cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0 ≃ₗ[ℂ]
        LinearMap.ker (petriMap (curveOf X L t) D K)) :
    Costruzione L t D K s :=
  ⟨costrSeq L t D K s, costrSeq_shortExact L t D K s, e₁, costrSeqX₂Iso L t D K s, o⟩

/-- With a connecting map: what `Pareschi18` asks for, from Lemma 1.6 and Osservazione 1.7. -/
theorem exists_costruzione_connecting
    (e₁ : (costrSeq L t D K s).X₁ ≅ structureModule _)
    (o : letI := Stacks.Zeta.ffAlg (curveOf X L t)
      cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0 ≃ₗ[ℂ]
        LinearMap.ker (petriMap (curveOf X L t) D K)) :
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1),
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d := by
  obtain ⟨d, -, -, hd, -⟩ := exists_cohomologyOverField_longExactSequence ℂ (curveOf X L t)
    (costrSeq_shortExact L t D K s)
  exact ⟨costruzioneOf L t D K s e₁ o, d 0, hd 0⟩

/-- Its pullback `i^*E^∨ → i^*𝒪_X^h → i^*i_*A → 0` is exact with an epi on the right
(`i^*` is a left adjoint). -/
theorem evSeq_pullback_exact (hs : IsLMData L t D s) :
    ((evSeq L t D s).map (Scheme.Modules.pullback (curveι L t))).Exact ∧
      Epi ((Scheme.Modules.pullback (curveι L t)).map (evSeq L t D s).g) := by
  have := (Scheme.Modules.pullbackPushforwardAdjunction (curveι L t)).isLeftAdjoint
  have hex : (evSeq L t D s).Exact := ShortComplex.exact_kernel _
  have hepi : Epi (evSeq L t D s).g := hs.1
  exact ⟨hex.map_of_epi_of_preservesCokernel _ hepi inferInstance,
    Functor.map_epi (Scheme.Modules.pullback (curveι L t)) (evSeq L t D s).g⟩

/-- `0 → B ⊗ im r → B ⊗ i^*𝒪_X^h → B ⊗ i^*i_*A` (`B = 𝒪_C(K - D)`), exact. -/
noncomputable def obsSeq : ShortComplex
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  (ShortComplex.mk (Abelian.image.ι (restrictIncl L t D s))
      ((Scheme.Modules.pullback (curveι L t)).map (evSeq L t D s).g) (by
      rw [← cancel_epi (Abelian.factorThruImage (restrictIncl L t D s)), ← Category.assoc,
        Abelian.image.fac, restrictIncl, comp_zero]
      exact ((Scheme.Modules.pullback (curveι L t)).map_comp _ _).symm.trans
        ((congrArg _ (evSeq L t D s).zero).trans (Functor.map_zero _ _ _)))).map
            (tensorLeft (lineBundle L t (K - D)))

theorem obsSeq_shortExact (hs : IsLMData L t D s) : (obsSeq L t D K s).ShortExact := by
  refine shortExact_tensorLeft _ ?_
  obtain ⟨hex, hepi⟩ := evSeq_pullback_exact L t D s hs
  exact { exact := exact_image_ι hex, mono_f := inferInstance, epi_g := hepi }

/-- **Osservazione 1.7, sheaf half**: `H⁰(B ⊗ im r) ≃ ker (H⁰(B ⊗ i^*𝒪^h) → H⁰(B ⊗ i^*i_*A))`. -/
noncomputable def h0ImageEquivKer (hs : IsLMData L t D s) :
    cohomologyOverField ℂ (curveOf X L t) (costrSeq L t D K s).X₃ 0 ≃ₗ[ℂ]
      LinearMap.ker (cohomologyOverFieldMap ℂ (curveOf X L t) (obsSeq L t D K s).g 0).hom := by
  have h := exists_cohomologyOverField_longExactSequence ℂ (curveOf X L t)
    (obsSeq_shortExact L t D K s hs)
  let hinj := h.choose_spec.1
  let hex := h.choose_spec.2.1 0
  exact (LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)

end Curve

end Costr
end AbelianPetri

