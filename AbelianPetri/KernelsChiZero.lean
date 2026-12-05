/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Prop315Proof
import AbelianPetri.ChiEndProof
import AbelianPetri.BogomolovProof
import AbelianPetri.ImageOnCurveProof
import AbelianPetri.ElementaryModification
import AbelianPetri.CokernelImage
import AbelianPetri.CokernelInvertible
import AbelianPetri.CokernelTwist
import AbelianPetri.StalkTwist
import AbelianPetri.KLVanish

/-!
# Kernels of maps `E_{C,A} → i_*(A^∨ ⊗ K_C)` when `χ(E_{C,A}) = 0`

The first step of a second proof for pencils in degree `g - 1`
(`paper/degree-g-1.pdf`, section "A second proof for pencils, by kernels"). There `A` is a
base-point-free pencil of degree `g - 1 = n` on a smooth `C ∈ |H|`, so `E = E_{C,A}` has rank 2
and `χ(E) = 0` (`chi_lmE_eq_zero`), and the descent of `P315.tower`, which needs `χ(E) > 0`,
does not start. Write `Q = i_*(A^∨ ⊗ K_C)`, `q : E → Q` for the canonical map with kernel
`V ⊗ 𝒪_X = 𝒪_X^m` (`canonicalSequence`), and let `φ : E → Q` not be a multiple of `q`.

## Proved here

Nothing in this file uses `deg A = g - 1` or `h⁰(A) = 2`, except `chi_lmE_eq_zero`: the
statements hold for all Lazarsfeld–Mukai data `(C, A)` of the project (`IsLMData`).

* **Part (1)**, `kernel_invariants`, `pencil_kernel`: every nonzero `ψ : E → Q`, in particular
  every `aφ + bq` with `(a, b) ≠ (0, 0)`, is onto (Proposizione 3.1), and `ker ψ` is
  μ_H-semistable (Lemma, p. 20) of rank `h⁰(A)` with `c₁(ker ψ) · H = 0` and `χ(ker ψ) = 0`.
* **Part (3)**, `comp_ne_zero_of_picZero`, `h0_twist_pos_of_hom_picZero`: for `P ∈ Pic⁰(X)`
  nontrivial, `Hom(P, 𝒪_X) = 0` (`hom_unit_eq_zero`), so a nonzero `u : P → E` has `u ≫ q ≠ 0`,
  and `H⁰(C, (A^∨ ⊗ K_C) ⊗ (P|_C)^∨) ≠ 0`.
* **Part (2′), weak form**, `eq_smul_of_comp_eq_zero`, `comp_pencil_ne_zero`: a `φ` that kills
  *all* of `V ⊗ 𝒪_X` is a multiple of `q` (`End(i_* B) = ℂ`, `isIso_end_pushedLineBundle`); so
  if `φ ∉ ℂq` and `a ≠ 0`, then `V ⊗ 𝒪_X ⊄ ker(aφ + bq)`.
* `exists_canonical_pencil` collects (1) and (2′) for the canonical sequence.

## Not proved here

* **The consequence in (1)**: `ker ψ` is an extension of `P'` by `P` with `P, P' ∈ Pic⁰(X)`.
  The project states homogeneity of `ker ψ` (`prop_3_3`) only from the named statement
  `MukaiKernelHomogeneous` (Mukai 4.14 and 4.6), which is not proved, and has no structure
  theorem for homogeneous or semistable sheaves with `c₁ · H = 0`, `χ = 0`.
* **Part (2′) as stated** (`φ` kills *one* nonzero `v ∈ V` ⇒ `φ ∈ ℂq`) and **Part (2)**
  (`H⁰(ker(aφ + bq)) = 0` for `a ≠ 0`): both need the zero scheme `W` of a section of `E`, the
  identification `E/𝒪_X v ≅ I_W ⊗ H`, `W ⊂ C` with `𝒪_C(W) ≅ A`, and for (2) the bound on the
  geometric genus of curves of class `H`. None of these is in the project.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri
namespace KernelsChiZero

section Linear

/-- A nonzero combination of `q ≠ 0` and a `φ` that is not a multiple of `q` is nonzero. -/
theorem pencil_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {φ q : V} (hq : q ≠ 0)
    (hφ : ∀ c : ℂ, φ ≠ c • q) {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) : a • φ + b • q ≠ 0 := by
  intro h
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, zero_add] at h
    rcases smul_eq_zero.1 h with hb | hq'
    · exact hab.elim (fun h => h rfl) (fun h => h hb)
    · exact hq hq'
  · refine hφ (-(a⁻¹ * b)) ?_
    have h1 : a • φ = -(b • q) := eq_neg_of_add_eq_zero_left h
    calc φ = a⁻¹ • (a • φ) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = -(a⁻¹ * b) • q := by rw [h1, smul_neg, smul_smul, neg_smul]

end Linear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The canonical sequence** `0 → 𝒪_X^m → E_{C,A} → i_*(A^∨ ⊗ K_C) → 0`, on every abelian
surface of the setting (`CanSeq.TwistFam.twistFamily` through the reductions of `CanSeq`). -/
theorem canonicalSequence (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) :
    P315.CanonicalSequence X L :=
  CanSeq.canonicalSequence_of_class X hdim L hamp n hh0
    (CanSeq.cokernelClass_of_inv X hdim L
      (CanSeq.cokernelClassInv_of_twistMap X hdim L hamp n hh0
        (CanSeq.twistMap_of_family X L (CanSeq.TwistFam.twistFamily X hdim L))))

/-- **Part (1).** Every nonzero `φ : E_{C,A} → i_*(A^∨ ⊗ K_C)` is onto (Proposizione 3.1), and
`ker φ` is μ_H-semistable (Lemma, p. 20) of rank `h⁰(A)`, with `c₁(ker φ) · H = 0` and
`χ(ker φ) = 0`. No hypothesis on `deg A`: in particular when `χ(E_{C,A}) = 0`. -/
theorem kernel_invariants (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : φ ≠ 0) :
    Epi φ ∧ IsMuSemistable X L (kernel φ) ∧ rk X (kernel φ) = h0 (curveOf X L t) D ∧
      degH X L (kernel φ) = 0 ∧ chi X (kernel φ) = 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hpos : 0 < chi X L := by rw [hχ]; exact_mod_cast (by omega : 0 < n)
  have hdiv := degreeDivisible X hdim L hamp n hn hh0 hNS
  have hO := chiStructureZero X hdim L hamp
  have hLM := lmStability_of X hdim L hamp hpos hdiv (flatInTrivial hdim hamp hO)
  have hE := lmStableE_of X hdim L hamp n hχ hLM
  have hK := elementaryKernel_of X hdim L hamp n hO hχ hE
  have hBog := bogomolovSemistable_of_chiEndFormula X hdim L hamp hpos
    (chiEndFormula X hdim L hamp n hn hh0 hNS)
  have hg : genus (curveOf X L t) = n + 1 :=
    (adjunction_of X hdim L hamp n hO hχ t (ne_zero_of_isCurve X L hdim t) inferInstance).2
  have hepi := prop_3_1 X L n hdiv hpos hE hK hBog (imageOnCurve X L) t hg D K hKc s hD hs φ hφ
  have hss := kernel_isMuSemistable X L n hdiv hpos hE hK t D (K - D) s hD hs φ hepi
  obtain ⟨-, hdeg, hrkE, hchiE⟩ := hE t D s hD hs
  obtain ⟨-, -, hrk, hkdeg, hkchi⟩ := hK t D (K - D) s hD hs φ hepi
  have hKdeg : divDeg K = 2 * (n : ℤ) := by rw [hKc.1, hg]; push_cast; ring
  refine ⟨hepi, hss, hrk.trans hrkE, by rw [hkdeg, hdeg, sub_self], ?_⟩
  rw [hkchi, hchiE, divDeg_sub, hKdeg]; ring

/-- `χ(E_{C,A}) = 0` when `deg A = n = g - 1`: the case where `P315.tower` does not apply. -/
theorem chi_lmE_eq_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (hdeg : divDeg D = n) :
    chi X (lmE _ s) = 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hpos : 0 < chi X L := by rw [hχ]; exact_mod_cast (by omega : 0 < n)
  have hdiv := degreeDivisible X hdim L hamp n hn hh0 hNS
  have hO := chiStructureZero X hdim L hamp
  have hLM := lmStability_of X hdim L hamp hpos hdiv (flatInTrivial hdim hamp hO)
  obtain ⟨-, -, -, hchiE⟩ := lmStableE_of X hdim L hamp n hχ hLM t D s hD hs
  rw [hchiE, hdeg, sub_self]

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- **Part (1), on the pencil.** If `φ` is not a multiple of `q ≠ 0`, every member
`aφ + bq`, `(a, b) ≠ (0, 0)`, of the pencil is onto, and its kernel is μ_H-semistable of rank
`h⁰(A)` with `c₁ · H = 0` and `χ = 0`. -/
theorem pencil_kernel (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    Epi (a • φ + b • q) ∧ IsMuSemistable X L (kernel (a • φ + b • q)) ∧
      rk X (kernel (a • φ + b • q)) = h0 (curveOf X L t) D ∧
      degH X L (kernel (a • φ + b • q)) = 0 ∧ chi X (kernel (a • φ + b • q)) = 0 :=
  kernel_invariants hdim hamp n hn hh0 hNS t D K hKc s hD hs _ (pencil_ne_zero hq hφ hab)

section PicZero

open KLVanish DegDiv ExceptionalCurveContraction

/-- `Hom(P, 𝒪_X) = 0` for `P ∈ Pic⁰(X)` nontrivial: a map `P → 𝒪_X` is a section of `P⁻¹`. -/
theorem hom_unit_eq_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0)
    (f : P ⟶ structureModule X.left) : f = 0 := by
  have := isInvertibleModule_invL P
  let F : X.left.Modules ⥤ X.left.Modules := KL.tensR X.left (invL X P)
  have : F.IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence X.left.presheaf
      X.left.ringCatSheaf.property (invL X P)
  let e₁ : F.obj P ≅ structureModule X.left :=
    Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace P (invL X P) ≪≫
      invLTensorIso X P
  let e₂ : F.obj (structureModule X.left) ≅ invL X P := KL.unitTensIso X.left (invL X P)
  have hsec : Subsingleton (invL X P).sections := by
    constructor
    intro a b
    apply Subtype.ext
    funext U
    have j : Opposite.op (⊤ : X.left.Opens) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
    rw [← a.2 j, ← b.2 j]
    have h0 : ∀ s : Γ(invL X P, ⊤), s = 0 := section_eq_zero hdim L hamp hNS (invL X P)
      (by rw [cls_invL]; exact neg_mem hp) (by rw [cls_invL]; exact neg_ne_zero.2 hne)
    exact congrArg _ ((h0 (a.1 _)).trans (h0 (b.1 _)).symm)
  have hg : e₁.inv ≫ F.map f ≫ e₂.hom = 0 :=
    (invL X P).unitHomEquiv.injective (Subsingleton.elim _ _)
  have h1 : F.map f ≫ e₂.hom = 0 := by
    rw [← cancel_epi e₁.inv, hg, comp_zero]
  have h2 : F.map f = 0 := by
    rw [← cancel_mono e₂.hom, h1, zero_comp]
  exact F.map_injective (h2.trans (F.map_zero _ _).symm)

/-- `Hom(P, 𝒪_X^m) = 0` for `P ∈ Pic⁰(X)` nontrivial. -/
theorem hom_trivialSheaf_eq_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) (m : ℕ)
    (f : P ⟶ trivialSheaf X.left m) : f = 0 := by
  let g : Fin m → X.left.Modules := fun _ => structureModule X.left
  let e := biproduct.isoCoproduct g
  have h : f ≫ e.inv = 0 := by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [zero_comp]
    exact hom_unit_eq_zero hdim hamp hNS P hp hne _
  exact (cancel_mono e.inv).1 (h.trans zero_comp.symm)

/-- **Part (3).** Let `0 → 𝒪_X^m → E → Q → 0` be exact and `P ∈ Pic⁰(X)` nontrivial. A nonzero
`u : P → E` stays nonzero in `Hom(P, Q)`: otherwise it factors through `𝒪_X^m`, and
`Hom(P, 𝒪_X) = 0`. -/
theorem comp_ne_zero_of_picZero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (ι : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact) (u : P ⟶ E) (hu : u ≠ 0) : u ≫ q ≠ 0 := by
  intro h
  have := hS.mono_f
  apply hu
  have h1 := hS.exact.lift_f u h
  rw [← h1, hom_trivialSheaf_eq_zero hdim hamp hNS P hp hne m (hS.exact.lift u h), zero_comp]

/-- **Part (3), on the curve.** For `P ∈ Pic⁰(X)` nontrivial with `Hom(P, E_{C,A}) ≠ 0`,
`H⁰(C, (A^∨ ⊗ K_C) ⊗ (P|_C)^∨) ≠ 0`. -/
theorem h0_twist_pos_of_hom_picZero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) (u : P ⟶ lmE _ s) (hu : u ≠ 0) :
    0 < Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback (curveι L t)).obj P))).obj (lineBundle L t (K - D))) 0) := by
  obtain ⟨m, ι, can, w, hS, -⟩ := canonicalSequence hdim hamp n hh0 t D K s hKc hD hs
  have hne' := comp_ne_zero_of_picZero hdim hamp hNS P hp hne ι can w hS u hu
  have hPag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 P := inferInstance
  have hPst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).2 hPag
  have hP1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} P 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left P).1 hPst
  have hPf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} P :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} P 1
  have hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0}
      ((Scheme.Modules.pullback (curveι L t)).obj P) :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme (curveι L t) P hPf
  have hB := (Stacks.Picard.picardRepresentative _
      (divisorClass (curveOf X L t) (K - D))).property.toAlgebraicGeometry
  have := finiteDimensional_h0_twist (curveOf X L t) _ hG (lineBundle L t (K - D)) hB
  let eqv := h0TwistLinearEquiv (curveι L t) X.hom P hPf (lineBundle L t (K - D))
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨eqv.symm (u ≫ can), fun h => hne' ?_⟩
  exact eqv.symm.injective (h.trans (map_zero eqv.symm).symm)

end PicZero

section EndPushed

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- A nonzero endomorphism of `i_* 𝒪_C(D')` is an isomorphism: `i_*` is fully faithful
(Stacks 08KS) and a nonzero endomorphism of a line bundle on the curve is one. -/
theorem isIso_end_pushedLineBundle
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (e : pushedLineBundle L t D' ⟶ pushedLineBundle L t D') (he : e ≠ 0) : IsIso e := by
  have := Stacks.ClosedImmersion.full_pushforward (curveι L t)
  have := Stacks.ClosedImmersion.faithful_pushforward (curveι L t)
  let B : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
    lineBundle L t D'
  have hA : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property B :=
    (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D')).property
  have hAag : SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.presheaf
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.2 B :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hA
  have hdC := topologicalKrullDim_le_one (curveOf X L t)
  let e₀ : (Scheme.Modules.pushforward (curveι L t)).obj B ⟶
      (Scheme.Modules.pushforward (curveι L t)).obj B := e
  obtain ⟨e', he'⟩ := (Scheme.Modules.pushforward (curveι L t)).map_surjective e₀
  have he0 : e' ≠ 0 := by
    intro h0
    exact he (he'.symm.trans ((congrArg _ h0).trans (Functor.map_zero _ _ _)))
  have : IsIso e' := isIso_of_invertibleCurveDegree_eq_of_hom_ne_zero ℂ (curveOf X L t) hdC
    B B e' he0 rfl
  have h : IsIso ((Scheme.Modules.pushforward (curveι L t)).map e') := inferInstance
  rw [he'] at h
  exact h

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- **Part (2′), weak form.** Let `0 → 𝒪_X^m → E → i_* 𝒪_C(D') → 0` be exact with quotient map
`q`. A `φ : E → i_* 𝒪_C(D')` that kills `𝒪_X^m` is a multiple of `q`: it factors through an
endomorphism of `i_* 𝒪_C(D')`, a scalar. -/
theorem eq_smul_of_comp_eq_zero [IsProper X.hom] [IsLocallyNoetherian X.left]
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    {E : X.left.Modules} {m : ℕ} (ι : trivialSheaf X.left m ⟶ E)
    (q : E ⟶ pushedLineBundle L t D') (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact) (φ : E ⟶ pushedLineBundle L t D')
    (hφ : ι ≫ φ = 0) : ∃ c : ℂ, φ = c • q := by
  have := hS.epi_g
  have hd : q ≫ hS.exact.desc φ hφ = φ := hS.exact.g_desc φ hφ
  set e := hS.exact.desc φ hφ with he
  let Q := pushedLineBundle L t D'
  have hQ : Q.IsCoherent := pushedCoherent X L t D'
  by_cases h1 : (𝟙 Q : Q ⟶ Q) = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul, ← hd]
    calc q ≫ e = q ≫ e ≫ 𝟙 Q := by rw [Category.comp_id]
      _ = 0 := by rw [h1, comp_zero, comp_zero]
  · have : FiniteDimensional ℂ (Q ⟶ Q) :=
      Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X Q Q hQ hQ
    have : FiniteDimensional ℂ (End Q) := (End.linearEquiv (R := ℂ)).symm.finiteDimensional
    have : Nontrivial (End Q) := ⟨⟨1, 0, fun h => h1 (congrArg End.asHom h)⟩⟩
    have hfr : Module.finrank ℂ (End Q) = 1 :=
      finrank_eq_one_of_units (K := ℂ) fun a ha => by
        rw [CategoryTheory.isUnit_iff_isIso]
        exact isIso_end_pushedLineBundle t D' a.asHom fun h => ha (End.ext h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : End Q) one_ne_zero).1 hfr (End.of e)
    refine ⟨c, ?_⟩
    have h2 := congrArg End.asHom hc
    rw [End.smul_asHom] at h2
    have h3 : e = c • 𝟙 Q := h2.symm
    rw [← hd, h3, Linear.comp_smul, Category.comp_id]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- **Part (2′), weak form, on the pencil.** If `φ` is not a multiple of the quotient map `q` of
`0 → 𝒪_X^m → E → i_* 𝒪_C(D') → 0` and `a ≠ 0`, then `aφ + bq` does not kill `𝒪_X^m`: the
kernel of `aφ + bq` does not contain `V ⊗ 𝒪_X`. -/
theorem comp_pencil_ne_zero [IsProper X.hom] [IsLocallyNoetherian X.left]
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    {E : X.left.Modules} {m : ℕ} (ι : trivialSheaf X.left m ⟶ E)
    (q : E ⟶ pushedLineBundle L t D') (w : ι ≫ q = 0)
    (hS : (ShortComplex.mk ι q w).ShortExact) (φ : E ⟶ pushedLineBundle L t D')
    (hφ : ∀ c : ℂ, φ ≠ c • q) (a b : ℂ) (ha : a ≠ 0) : ι ≫ (a • φ + b • q) ≠ 0 := by
  intro h
  rw [Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, w, smul_zero, add_zero] at h
  obtain ⟨c, hc⟩ := eq_smul_of_comp_eq_zero t D' ι q w hS φ
    ((smul_eq_zero.1 h).resolve_left ha)
  exact hφ c hc

end EndPushed

/-- **The pencil through the canonical map.** For Lazarsfeld–Mukai data `(C, A)` there is the
canonical sequence `0 → 𝒪_X^m → E_{C,A} → i_*(A^∨ ⊗ K_C) → 0` with quotient map `q ≠ 0`, and for
every `φ` that is not a multiple of `q` and every `(a, b) ≠ (0, 0)`: `aφ + bq` is onto, its
kernel is μ_H-semistable of rank `h⁰(A)` with `c₁ · H = 0` and `χ = 0`, and if `a ≠ 0` the
kernel does not contain `𝒪_X^m`. -/
theorem exists_canonical_pencil (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) :
    ∃ (m : ℕ) (ι : trivialSheaf X.left m ⟶ lmE _ s)
      (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : ι ≫ q = 0),
      (ShortComplex.mk ι q w).ShortExact ∧ q ≠ 0 ∧
      ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), (∀ c : ℂ, φ ≠ c • q) →
      ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 →
        Epi (a • φ + b • q) ∧ IsMuSemistable X L (kernel (a • φ + b • q)) ∧
        rk X (kernel (a • φ + b • q)) = h0 (curveOf X L t) D ∧
        degH X L (kernel (a • φ + b • q)) = 0 ∧ chi X (kernel (a • φ + b • q)) = 0 ∧
        (a ≠ 0 → ι ≫ (a • φ + b • q) ≠ 0) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨m, ι, q, w, hS, hq⟩ := canonicalSequence hdim hamp n hh0 t D K s hKc hD hs
  refine ⟨m, ι, q, w, hS, hq, fun φ hφ a b hab => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ a b hab
  exact ⟨h1, h2, h3, h4, h5, comp_pencil_ne_zero t (K - D) ι q w hS φ hφ a b⟩

end KernelsChiZero
end AbelianPetri
