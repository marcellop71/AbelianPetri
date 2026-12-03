/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.SplitBuild
import AbelianPetri.Pareschi.Plumb
import AbelianPetri.Pareschi.R2

/-!
# The ε-sequence of `A_ε` on `Z`, and its sections

For `v : EmbeddedFirstOrder X L t` and `A_ε` invertible on `Z` extending `𝒪_C(D)` with
`h⁰(A_ε) = 2 h⁰(D)` (`ExtendsWithSections`), reusing `Sard.EpsSeq`:
`0 → A_ε/εA_ε →(ε·) A_ε →π1 A_ε/εA_ε → 0`, `A_ε/εA_ε ≅ j_* j^* A_ε` (`e1`), and `H⁰(π1)` onto
(`surjective_gamma_π1`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Algebraization

namespace AbelianPetri
namespace EpsSeqZ

open Sard EpsSeq InfBN

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {t : Γ(L, ⊤)}
  (v : EmbeddedFirstOrder X L t)

/-- `Z → Spec ℂ[ε]`. -/
noncomputable abbrev gε : v.Z ⟶ Spec (.of (DualNumber ℂ)) := v.ι ≫ pullback.snd X.hom dualStructure

/-- `Z → Spec ℂ`, as in `ExtendsWithSections`. -/
noncomputable abbrev fZ : v.Z ⟶ Spec (.of ℂ) := v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom

theorem ker_j : IsClosedImmersion v.j ∧ v.j.ker = Jε (gε v) ^ 1 :=
  ker_eq_baseIdealSheaf' (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
    (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩) (gε v) v.j (curveOf X L t) v.isPullback

instance : IsClosedImmersion v.j := (ker_j v).1

theorem j_fZ : v.j ≫ fZ v = curveOf X L t := by
  simp only [fZ, curveOf, ← v.compat, Category.assoc]

variable (Aε : v.Z.Modules)

/-- `A_ε / ε A_ε ≅ j_* j^* A_ε`. -/
noncomputable def e1 [Aε.IsQuasicoherent] : quo1 (gε v) Aε ≅
    (Scheme.Modules.pushforward v.j).obj ((Scheme.Modules.pullback v.j).obj Aε) :=
  idealQuotientPushforwardIso (Jε (gε v)) 1 Aε v.j (ker_j v).2

theorem π1_e1 [Aε.IsQuasicoherent] : π1 (gε v) Aε ≫ (e1 v Aε).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction v.j).unit.app Aε := by
  simp only [e1, idealQuotientPushforwardIso_hom]
  exact idealQuotientPushforwardMap_π _ _ _ _ _

/-- `H⁰` on `Z` of `j_* N` is `H⁰(C, N)`. -/
noncomputable def h0Push (N : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules) :
    cohomologyOverField ℂ (fZ v) ((Scheme.Modules.pushforward v.j).obj N) 0 ≅
      cohomologyOverField ℂ (curveOf X L t) N 0 :=
  (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion ℂ v.j (fZ v) N 0).symm ≪≫
    eqToIso (by rw [j_fZ])

theorem surjective_of_finrank {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]
    [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₃]
    (f : V₁ →ₗ[ℂ] V₂) (g : V₂ →ₗ[ℂ] V₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (n : ℕ) (h1 : Module.finrank ℂ V₁ = n) (h3 : Module.finrank ℂ V₃ = n)
    (h2 : Module.finrank ℂ V₂ = 2 * n) : Function.Surjective g := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    haveI : Subsingleton V₃ := Module.finrank_zero_iff.1 h3
    exact fun y => ⟨0, Subsingleton.elim _ _⟩
  haveI : FiniteDimensional ℂ V₂ := Module.finite_of_finrank_pos (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hfg.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf] at hrn
  have : LinearMap.range g = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  exact LinearMap.range_eq_top.1 this

variable [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

/-- **Sections of `j_* j^* A_ε` lift to `A_ε`** when `h⁰(A_ε) = 2 h⁰(D)`. -/
theorem surjective_h0_π1 (D : Stacks.Zeta.ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hA : Stacks.Ample.IsInvertibleModule v.Z Aε)
    (e : (Scheme.Modules.pullback v.j).obj Aε ≅ lineBundle L t D)
    (hrank : Module.finrank ℂ (cohomologyOverField ℂ (fZ v) Aε 0) = 2 * h0 (curveOf X L t) D) :
    haveI : Aε.IsQuasicoherent :=
      Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule Aε
    Function.Surjective (cohomologyOverFieldMap ℂ (fZ v) (π1 (gε v) Aε) 0) := by
  haveI : Aε.IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule Aε
  haveI : Stacks.SheafOfModules.IsInvertible v.Z.presheaf v.Z.ringCatSheaf.property Aε := hA
  haveI := v.flat
  haveI := isIso_mulK (gε v) Aε
  let S := ShortComplex.mk (kernel.ι (C := v.Z.Modules) (π1 (gε v) Aε)) (π1 (gε v) Aε)
    (kernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel (C := v.Z.Modules) _
      mono_f := equalizer.ι_mono (C := v.Z.Modules)
      epi_g := inferInstance }
  let N := (Scheme.Modules.pullback v.j).obj Aε
  have hL : Stacks.SheafOfModules.IsInvertible _ _ (lineBundle L t D) :=
    (Stacks.Picard.picardRepresentative _ (Stacks.Zeta.divisorClass (curveOf X L t) D)).property
  haveI := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ (lineBundle L t D)
  let cN : cohomologyOverField ℂ (curveOf X L t) N 0 ≅
      cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0 :=
    cohomologyOverFieldIso ℂ (curveOf X L t) e 0
  haveI : FiniteDimensional ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) :=
    finiteDimensional_cohomologyOverField_of_isProper ℂ (curveOf X L t) _ 0
  let c3 : cohomologyOverField ℂ (fZ v) S.X₃ 0 ≅
      cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0 :=
    cohomologyOverFieldIso ℂ (fZ v) (e1 v Aε) 0 ≪≫ h0Push v N ≪≫ cN
  let c1 : cohomologyOverField ℂ (fZ v) S.X₁ 0 ≅
      cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0 :=
    cohomologyOverFieldIso ℂ (fZ v) ((asIso (mulK (gε v) Aε)).symm ≪≫ e1 v Aε) 0 ≪≫
      h0Push v N ≪≫ cN
  haveI : FiniteDimensional ℂ (cohomologyOverField ℂ (fZ v) S.X₃ 0) :=
    Module.Finite.equiv c3.toLinearEquiv.symm
  haveI : FiniteDimensional ℂ (cohomologyOverField ℂ (fZ v) S.X₁ 0) :=
    Module.Finite.equiv c1.toLinearEquiv.symm
  obtain ⟨-, hinj, hex, -, -⟩ := exists_cohomologyOverField_longExactSequence ℂ (fZ v) hS
  exact surjective_of_finrank (cohomologyOverFieldMap ℂ (fZ v) S.f 0).hom
    (cohomologyOverFieldMap ℂ (fZ v) S.g 0).hom hinj (hex 0) (h0 (curveOf X L t) D)
    (c1.toLinearEquiv.finrank_eq.trans (Sard.lineBundleH0 X L t D))
    (c3.toLinearEquiv.finrank_eq.trans (Sard.lineBundleH0 X L t D)) hrank

end EpsSeqZ
end AbelianPetri
