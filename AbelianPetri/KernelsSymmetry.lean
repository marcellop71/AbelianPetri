/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelsDet

/-!
# The kernels of a pencil split, and `λ` is symmetric under `P ↦ P⁻¹`

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen`), after `KernelsDet.lean`. Notation as there: `E = E_{C,A}` with `h⁰(A) = 2`,
`Q = i_*(A^∨ ⊗ K_C)`, `q : E → Q` the canonical map (kernel `𝒪_X^m`), `φ : E → Q` with
`φ ∉ ℂ q`, `P ∈ Pic⁰(X)`.

## Proved here

* `exists_section_of_equivalence`: a short exact `0 → S₁ → S₂ → S₃ → 0` splits when an
  equivalence `F` sends `S₃` to `𝒪` and `H¹(F S₁) = 0` (lift the unit of `F S₃ ≅ 𝒪` with
  `KernelsEigen.exists_unit_lift`, and pull it back along `F`).
* (S1) `exists_section_of_pencil`: for `2 [P] ≠ 0` and a nonzero `u : P → ker(φ - l q)`, the
  sequence `0 → P → ker(φ - l q) → P⁻¹ → 0` of `KernelsDet.exists_shortExact_invL_of_pencil`
  splits, so `ker(φ - l q) ≅ P ⊕ P⁻¹`. This is `Ext¹(P⁻¹, P) = H¹(P ⊗ P) = 0`, `P ⊗ P` being a
  nontrivial element of `Pic⁰(X)` (`KLVanish.hi_eq_zero`); the twist by `P` turns the sequence
  into `0 → P ⊗ P → ker(φ - l q) ⊗ P → 𝒪_X → 0`.
* (S2) `symmetric_of_pencil`: for the same `l`, `P⁻¹` maps injectively to `ker(φ - l q)`: the
  eigenvalue of `P⁻¹` for `φ` is the eigenvalue of `P`. `exists_invL_hom_ne_zero`: if
  `Hom(P, E) ≠ 0` then `Hom(P⁻¹, E) ≠ 0`, and `h0_invL_ne_zero` on the curve side:
  `h⁰(C, B ⊗ (P|_C)^∨) ≠ 0 → h⁰(C, B ⊗ (P⁻¹|_C)^∨) ≠ 0` (`B = A^∨ ⊗ K_C`). Both need some
  `φ ∉ ℂ q`, the hypothesis of the argument by contradiction in the paper.
* (S3) `eq_or_eq_neg_of_eigen_eq`: two `P, P' ∈ Pic⁰(X)` with nonzero maps to `ker(φ - l q)` for
  the same `l` have `[P'] = [P]` or `[P'] = -[P]` (`KernelsDet.cls_eq_neg_of_pencil`). With (S2):
  away from the `2`-torsion, the eigenvalue `λ` is a function on the dual curve whose fibres are
  exactly the pairs `{P, P⁻¹}`.

## Not proved here

* The remaining global step of the paper's argument: that `P ↦ λ(P)` is a regular (algebraic)
  function on the dual curve `D_B`. It needs a family of the `P ∈ Pic⁰(X)` over the dual abelian
  surface, which the project does not have; `λ` is defined pointwise only (see
  `KernelsEigen.lean`, "Not proved here").
* The case `2 [P] = 0` (`P ≅ P⁻¹`), where `Ext¹(P⁻¹, P) = H¹(𝒪_X) ≠ 0` and the extension need not
  split.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri
namespace KernelsSymmetry

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

/-- A short exact sequence splits when an equivalence `F` carries its third term to `𝒪` and its
first term to an object without `H¹`. -/
theorem exists_section_of_equivalence {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ))
    (F : Y.Modules ⥤ Y.Modules) [F.IsEquivalence] {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (e : F.obj S.X₃ ≅ structureModule Y)
    (h1 : Subsingleton (cohomologyOverField ℂ g (F.obj S.X₁) 1)) :
    ∃ σ : S.X₃ ⟶ S.X₂, σ ≫ S.g = 𝟙 _ := by
  have hS' : (S.map F).ShortExact := hS.map_of_exact F
  obtain ⟨b, hb⟩ := KernelsEigen.exists_unit_lift g hS' h1 e.inv
  refine ⟨F.preimage (e.hom ≫ b), F.map_injective ?_⟩
  have hb' : b ≫ F.map S.g = e.inv := hb
  rw [F.map_comp, F.map_preimage, Category.assoc, hb', Iso.hom_inv_id, F.map_id]

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

attribute [local instance] AlgebraicGeometry.modulesLinear

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- If `P⁻¹` is zero, every map out of `P` is zero (`P ≅ 𝒪 ⊗ P ≅ (P⁻¹ ⊗ P) ⊗ P`). -/
theorem eq_zero_of_isZero_invL (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (h : IsZero (invL X P)) {Z : X.left.Modules} (u : P ⟶ Z) : u = 0 := by
  let F : X.left.Modules ⥤ X.left.Modules := KL.tensR X.left P
  have : F.Additive := inferInstance
  have hO : IsZero (structureModule X.left) :=
    (F.map_isZero h).of_iso (invLTensorIso X P).symm
  have hP : IsZero P := (F.map_isZero hO).of_iso (KL.unitTensIso X.left P).symm
  exact hP.eq_of_src _ _

/-- **(S1) The kernel of the pencil splits.** For `P ∈ Pic⁰(X)` with `2 [P] ≠ 0` and a nonzero
`u : P → ker(φ - l q)`, the exact sequence `0 → P → ker(φ - l q) → P⁻¹ → 0` has a section
`σ : P⁻¹ → ker(φ - l q)`, and `ker(φ - l q) ≅ P ⊕ P⁻¹`: `Ext¹(P⁻¹, P) = H¹(P ⊗ P) = 0`. -/
theorem exists_section_of_pencil (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (h2P : 2 • cls P ≠ 0)
    (u : P ⟶ kernel (φ - l • q)) (hu : u ≠ 0) :
    ∃ (π : kernel (φ - l • q) ⟶ @invL X P inferInstance) (w : u ≫ π = 0)
      (σ : @invL X P inferInstance ⟶ kernel (φ - l • q)),
      (ShortComplex.mk u π w).ShortExact ∧ σ ≫ π = 𝟙 _ ∧
      Nonempty (kernel (φ - l • q) ≅ P ⊞ @invL X P inferInstance) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := isInvertibleModule_invL P
  obtain ⟨π, w, hS⟩ := KernelsDet.exists_shortExact_invL_of_pencil hdim hamp n hn hh0 hNS t D K
    hKc s hD hs h2 q φ hφ l P hp u hu
  let F : X.left.Modules ⥤ X.left.Modules := KL.tensR X.left P
  have : F.IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence X.left.presheaf
      X.left.ringCatSheaf.property P
  -- `H¹(P ⊗ P) = 0`
  have hc : cls (tens X.left P P) = cls P + cls P := KernelsDet.cls_tens P P
  have hPP : Stacks.Ample.IsInvertibleModule X.left (tens X.left P P) := inferInstance
  have hfd : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom (tens X.left P P) 1) := by
    have : (tens X.left P P).IsCoherent :=
      Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left _
    exact finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom _ 1
  have h1 : Subsingleton (cohomologyOverField ℂ X.hom (tens X.left P P) 1) :=
    Module.finrank_zero_iff.1 (hi_eq_zero hdim L hamp hNS (tens X.left P P)
      (by rw [hc]; exact add_mem hp hp) (by rw [hc, ← two_nsmul]; exact h2P) 1)
  obtain ⟨σ, hσ⟩ := exists_section_of_equivalence X.hom F hS (invLTensorIso X P) h1
  refine ⟨π, w, σ, hS, hσ, ⟨?_⟩⟩
  exact (ShortComplex.Splitting.ofExactOfSection _ hS.exact σ hσ hS.mono_f).isoBinaryBiproduct

/-- **(S2) `λ(P⁻¹) = λ(P)`.** For `P ∈ Pic⁰(X)` with `2 [P] ≠ 0`, if `P` maps nontrivially to
`ker(φ - l q)` then so does `P⁻¹`, injectively (the section of `exists_section_of_pencil`). -/
theorem symmetric_of_pencil (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (h2P : 2 • cls P ≠ 0)
    (u : P ⟶ kernel (φ - l • q)) (hu : u ≠ 0) :
    ∃ v : @invL X P inferInstance ⟶ kernel (φ - l • q), v ≠ 0 ∧ Mono v := by
  obtain ⟨π, w, σ, -, hσ, -⟩ :=
    exists_section_of_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l P hp h2P u hu
  have : Mono σ := ⟨fun a b h => by rw [← Category.comp_id a, ← Category.comp_id b, ← hσ,
    ← Category.assoc, ← Category.assoc, h]⟩
  refine ⟨σ, fun h0 => hu ?_, this⟩
  have hz : IsZero (@invL X P inferInstance) := by
    rw [h0] at this
    exact IsZero.of_mono_zero _ (kernel (φ - l • q))
  exact eq_zero_of_isZero_invL P hz u

/-- **(S2) on `E`.** For the canonical sequence `0 → 𝒪_X^m → E → Q → 0`, a map `φ ∉ ℂ q` and
`P ∈ Pic⁰(X)` with `2 [P] ≠ 0`: if `Hom(P, E) ≠ 0` then `Hom(P⁻¹, E) ≠ 0`. (Take the eigenvalue
`l` of `P`, `KernelsEigen.exists_eigen_of_shortExact`, and `symmetric_of_pencil`.) -/
theorem exists_invL_hom_ne_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (ι : trivialSheaf X.left m ⟶ lmE _ s) (q : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (w : ι ≫ q = 0) (hS : (ShortComplex.mk ι q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (h2P : 2 • cls P ≠ 0)
    (u₀ : P ⟶ lmE _ s) (hu₀ : u₀ ≠ 0) :
    ∃ v : @invL X P inferInstance ⟶ lmE _ s, v ≠ 0 := by
  have hne : cls P ≠ 0 := fun h => h2P (by rw [h, smul_zero])
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  obtain ⟨l, u, hu, hl⟩ :=
    KernelsEigen.exists_eigen_of_shortExact hdim hamp hNS P hp hne ι q w hS hE φ u₀ hu₀
  obtain ⟨k, hk, -⟩ := KernelsEigen.exists_kernel_hom_ne_zero _ u hu hl
  obtain ⟨v, hv, hmv⟩ :=
    symmetric_of_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hφ l P hp h2P k hk
  refine ⟨v ≫ kernel.ι (φ - l • q), fun h0 => hv ?_⟩
  rw [← cancel_mono (kernel.ι (φ - l • q)), h0, zero_comp]

/-- **(S2) on the curve.** With `B = A^∨ ⊗ K_C`, the canonical sequence `0 → 𝒪_X^m → E → i_* B → 0`
and a map `φ ∉ ℂ q`: for `P ∈ Pic⁰(X)` with `2 [P] ≠ 0`,
`h⁰(C, B ⊗ (P|_C)^∨) ≠ 0 → h⁰(C, B ⊗ (P⁻¹|_C)^∨) ≠ 0` (`KernelsPicZero.exists_hom_ne_zero_iff`
on both sides of `exists_invL_hom_ne_zero`). -/
theorem h0_invL_ne_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (ι : trivialSheaf X.left m ⟶ lmE _ s) (q : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (w : ι ≫ q = 0) (hS : (ShortComplex.mk ι q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (h2P : 2 • cls P ≠ 0)
    (hP : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback (curveι L t)).obj P))).obj (lineBundle L t (K - D))) 0) ≠
        0) :
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback (curveι L t)).obj (@invL X P inferInstance)))).obj
            (lineBundle L t (K - D))) 0) ≠ 0 := by
  have := isInvertibleModule_invL P
  have hne : cls P ≠ 0 := fun h => h2P (by rw [h, smul_zero])
  obtain ⟨u₀, hu₀⟩ :=
    (KernelsPicZero.exists_hom_ne_zero_iff hdim hamp n hn hh0 hNS t D K hKc s hD hs P hp hne).2 hP
  have hv := exists_invL_hom_ne_zero hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 ι q w hS φ hφ
    P hp h2P u₀ hu₀
  exact (KernelsPicZero.exists_hom_ne_zero_iff hdim hamp n hn hh0 hNS t D K hKc s hD hs
    (invL X P) (by rw [cls_invL]; exact neg_mem hp)
    (by rw [cls_invL]; exact neg_ne_zero.2 hne)).1 hv

/-- **(S3) The fibres of `λ` are the pairs `{P, P⁻¹}`.** Two `P, P' ∈ Pic⁰(X)` with nonzero maps
to `ker(φ - l q)` for the same `l` have `[P'] = [P]` or `[P'] = -[P]`
(`KernelsDet.cls_eq_neg_of_pencil`). -/
theorem eq_or_eq_neg_of_eigen_eq (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (P P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    [Stacks.Ample.IsInvertibleModule X.left P']
    (hp : cls P ∈ Faltings.picZero ℂ X) (hp' : cls P' ∈ Faltings.picZero ℂ X)
    (u : P ⟶ kernel (φ - l • q)) (u' : P' ⟶ kernel (φ - l • q)) (hu : u ≠ 0) (hu' : u' ≠ 0) :
    cls P' = cls P ∨ cls P' = -cls P := by
  by_cases h : cls P' = cls P
  · exact Or.inl h
  · exact Or.inr (KernelsDet.cls_eq_neg_of_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ
      hφ l P P' hp hp' h u u' hu hu')

end KernelsSymmetry
end AbelianPetri
