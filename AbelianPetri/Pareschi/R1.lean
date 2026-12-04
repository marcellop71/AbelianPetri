/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Pareschi.R2

/-!
# R1: `X₁ ≅ 𝒪_C` on the Costruzione's sequence, from the class of `ker r`

`costrSeq.X₁ = 𝒪_C(K - D) ⊗ ker r`. If `ker r` is invertible of class `[A] - [L|_C]`
(classically `ker r = Tor₁(i_*A, 𝒪_C) = A ⊗ N^∨_{C/X}`), then with G1 (`[K] = [L|_C]`) the class
of `X₁` is `0`, so `X₁ ≅ 𝒪_C` (`nonempty_X₁_iso_of_kerClass`). With R2 this gives
`costruzione_exists_with_connecting` on the thesis's sequence.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable local instance r1ModulesMonoidal (X : Scheme.{0}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AbelianPetri
namespace R1

open Stacks.Zeta Costr

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)

/-- `ker r`, `r = i^*(E^∨ ↪ 𝒪_X^h)`. -/
noncomputable abbrev kerR :
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
  kernel (restrictIncl L t D s)

/-- `X₁ ≅ 𝒪_C` as soon as `ker r` is invertible of class `-[K - D]`. -/
theorem nonempty_X₁_iso_of_class
    (hk : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (kerR L t D s))
    (hcl : Stacks.SheafOfModules.picardClass _ _ (kerR L t D s) hk =
      -divisorClass (curveOf X L t) (K - D)) :
    Nonempty ((costrSeq L t D K s).X₁ ≅ structureModule _) := by
  let C := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
  let B := Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass (curveOf X L t) (K - D))
  have hB : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property B.obj :=
    B.property
  have hBcl : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property B.obj hB =
      divisorClass (curveOf X L t) (K - D) :=
    Stacks.Picard.classOf_picardRepresentative _ _
  have hBk := Stacks.SheafOfModules.isInvertible_tensorSheaf C.sheaf.obj C.ringCatSheaf.property
    B.obj (kerR L t D s)
  let cl : ∀ (M : C.Modules), Stacks.SheafOfModules.IsInvertible C.sheaf.obj
      C.ringCatSheaf.property M → Stacks.Picard.ofScheme C :=
    fun M hM => Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property M hM
  have hsum : cl B.obj hB + cl (kerR L t D s) hk = cl _ hBk :=
    Stacks.SheafOfModules.picardClass_tensorSheaf _ _ B.obj (kerR L t D s) hB hk hBk
  have e1 : cl B.obj hB = divisorClass (curveOf X L t) (K - D) := hBcl
  have e2 : cl (kerR L t D s) hk = - divisorClass (curveOf X L t) (K - D) := hcl
  have h1 : cl B.obj hB + cl (kerR L t D s) hk = 0 := by rw [e1, e2, add_neg_cancel]
  have h0 : cl _ hBk = cl _ (Stacks.SheafOfModules.isInvertible_unit _ _) :=
    hsum.symm.trans (h1.trans
      (Stacks.SheafOfModules.picardClass_zero C.sheaf.obj C.ringCatSheaf.property).symm)
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hBk
    (Stacks.SheafOfModules.isInvertible_unit _ _)).1 h0
  exact ⟨e⟩

/-- **With G1**: `X₁ ≅ 𝒪_C` when `ker r` is invertible with `[ker r] + [L|_C] = [A]`
(classically `ker r = A ⊗ N^∨_{C/X}`, `N_{C/X} = L|_C`). -/
theorem nonempty_X₁_iso_of_kerClass [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hK : IsCanonicalDivisor (curveOf X L t) K)
    (hk : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (kerR L t D s))
    (hM : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      ((Scheme.Modules.pullback (curveι L t)).obj L))
    (hcl :
        (show Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
        from Stacks.SheafOfModules.picardClass _ _ (kerR L t D s) hk) +
        (show Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
        from Stacks.SheafOfModules.picardClass _ _ _ hM) = divisorClass (curveOf X L t) D) :
    Nonempty ((costrSeq L t D K s).X₁ ≅ structureModule _) := by
  obtain ⟨hM', hG1⟩ := divisorClass_canonical_eq_restriction X hdim L hamp n hh0 t K hK
  refine nonempty_X₁_iso_of_class L t D K s hk ?_
  have hG1' : (Stacks.SheafOfModules.picardClass _ _ _ hM :
      Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) =
      divisorClass (curveOf X L t) K := hG1
  rw [map_sub, neg_sub, ← hcl, hG1']
  abel

end R1

open Stacks.Zeta in
/-- **What R1 still needs** (the Tor computation `ker r = Tor₁(i_*A, 𝒪_C) = A ⊗ N^∨_{C/X}`):
`ker(i^*E^∨ → 𝒪_C^h)` is invertible with `[ker r] + [L|_C] = [A]`. -/
def KerRestrictClass (X : Over (Spec (.of ℂ))) (L : X.left.Modules) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsLMData L t D s →
    ∃ (hk : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        (R1.kerR L t D s))
      (hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L)),
      (show Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
        from Stacks.SheafOfModules.picardClass _ _ (R1.kerR L t D s) hk) +
        (show Stacks.Picard.ofScheme (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
        from Stacks.SheafOfModules.picardClass _ _ _ hM) = divisorClass (curveOf X L t) D

namespace R1

open Stacks.Zeta Costr

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)

/-- **The Costruzione on the thesis's sequence, with a connecting map** (what `Pareschi18Normal`
consumes): from Lemma 1.6 in the form `e₁` and `X` proper, there are `c` with `c.S = costrSeq`
(`0 → B ⊗ ker r → B ⊗ i^*E^∨ → B ⊗ im r → 0`, `B = 𝒪_C(K - D)`), whose `obs17` is R2's
identification `H⁰(B ⊗ im r) ≃ ker μ₀`, and `d` with `H⁰(g)` exact at `d`. -/
theorem costruzione_exists_with_connecting [IsProper X.hom] (hs : IsLMData L t D s)
    (e₁ : Nonempty ((costrSeq L t D K s).X₁ ≅ structureModule _)) :
    ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
        cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1),
      c.S = costrSeq L t D K s ∧
      Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d := by
  obtain ⟨d, -, -, hd, -⟩ := exists_cohomologyOverField_longExactSequence ℂ (curveOf X L t)
    (costrSeq_shortExact L t D K s)
  exact ⟨costruzioneOf L t D K s e₁.some
    (R2.nonempty_h0_X₃_equiv_ker_petriMap L t D K s hs).some, d 0, rfl, hd 0⟩

end R1

namespace R1

open Stacks.Zeta Costr

/-- **The Costruzione for every curve, from `KerRestrictClass`** (and G1), in the quantifier
shape of `Pareschi18Normal`. -/
theorem costruzione_exists_of_kerRestrictClass {X : Over (Spec (.of ℂ))} [GrpObj X]
    [IsAbelianVariety ℂ X] [IsProper X.hom]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hkr : KerRestrictClass X L) :
    ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
      [IsCurve ℂ (curveOf X L t)]
      [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
      (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
      IsCanonicalDivisor (curveOf X L t) K → IsLMData L t D s →
      ∃ (c : Costruzione L t D K s) (d : cohomologyOverField ℂ (curveOf X L t) c.S.X₃ 0 ⟶
          cohomologyOverField ℂ (curveOf X L t) c.S.X₁ 1),
        c.S = costrSeq L t D K s ∧
        Function.Exact (cohomologyOverFieldMap ℂ (curveOf X L t) c.S.g 0) d := by
  intro t _ _ _ _ D K s hK hs
  obtain ⟨hk, hM, hcl⟩ := hkr t D s hs
  exact costruzione_exists_with_connecting L t D K s hs
    (nonempty_X₁_iso_of_kerClass L t D K s hdim hamp n hh0 hK hk hM hcl)

end R1

open Stacks.Zeta in
/-- **Lemma 1.6, the Tor computation `ker r ≅ A ⊗ N^∨`** (`N = i^*L`, `N^∨` the representative
of `-[N]`): the form of `KerRestrictClass` with the isomorphism explicit. -/
def KerRestrictIso (X : Over (Spec (.of ℂ))) (L : X.left.Modules) : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections),
    IsLMData L t D s →
    ∃ hM : Stacks.SheafOfModules.IsInvertible
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
        ((Scheme.Modules.pullback (curveι L t)).obj L),
      Nonempty (R1.kerR L t D s ≅ lineBundle L t D ⊗
        (Stacks.Picard.picardRepresentative
          (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace
          (-(show Stacks.Picard.ofScheme
              (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
            from Stacks.SheafOfModules.picardClass _ _ _ hM))).obj)

namespace R1

open Stacks.Zeta Costr

/-- `KerRestrictIso ⇒ KerRestrictClass`: invertibility and the class are carried by the iso. -/
theorem kerRestrictClass_of_iso {X : Over (Spec (.of ℂ))} (L : X.left.Modules)
    (h : KerRestrictIso X L) : KerRestrictClass X L := by
  intro t _ _ _ _ D s hs
  obtain ⟨hM, ⟨e⟩⟩ := h t D s hs
  let C := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
  let cl : ∀ (M : C.Modules), Stacks.SheafOfModules.IsInvertible C.sheaf.obj
      C.ringCatSheaf.property M → Stacks.Picard.ofScheme C :=
    fun M hM => Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property M hM
  let A := Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass (curveOf X L t) D)
  let Nv := Stacks.Picard.picardRepresentative C.toRingedSpace (-(cl _ hM))
  have hA : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A.obj :=
    A.property
  have hNv : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property Nv.obj :=
    Nv.property
  have hAcl : cl A.obj hA = divisorClass (curveOf X L t) D :=
    Stacks.Picard.classOf_picardRepresentative _ _
  have hNvcl : cl Nv.obj hNv = -(cl _ hM) := Stacks.Picard.classOf_picardRepresentative _ _
  have hT := Stacks.SheafOfModules.isInvertible_tensorSheaf C.sheaf.obj C.ringCatSheaf.property
    A.obj Nv.obj
  have hk : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (kerR L t D s) :=
    @Stacks.SheafOfModules.isInvertible_of_iso _ _ _ C.sheaf.obj C.ringCatSheaf.property _ _ _ _
      e.symm hT
  have hsum : cl A.obj hA + cl Nv.obj hNv = cl _ hT :=
    Stacks.SheafOfModules.picardClass_tensorSheaf _ _ A.obj Nv.obj hA hNv hT
  have hke : cl (kerR L t D s) hk = cl _ hT :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hk hT).2 ⟨e⟩
  refine ⟨hk, hM, ?_⟩
  change cl (kerR L t D s) hk + cl _ hM = divisorClass (curveOf X L t) D
  rw [hke, ← hsum, hAcl, hNvcl, neg_add_cancel_right]

end R1
end AbelianPetri
