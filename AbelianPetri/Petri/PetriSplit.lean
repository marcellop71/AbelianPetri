/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import AbelianPetri.Petri.PetriModel
import AbelianPetri.Petri.PetriPairing

/-!
# `PetriClosedOnStratum` from the sheaf-side matrix model

* `petriMap_injective_iff_tensorPairing_of_class` (proved): for invertible `L, N` on a curve with
  `[L] = [D]`, `[N] = [K - D]`, the Petri map `petriMap g D K` is injective iff
  `Γ(L) ⊗ Γ(N) → Γ(L ⊗ N)` is. Only the Picard classes matter.
* `isCanonicalDivisor_of_class` (proved): a divisor of the class of an invertible module of degree
  `2g - 2` with `H¹ ≠ 0` is canonical. With `restriction_numericallyCanonical`: the divisors of
  the class of `i^*L` are canonical (this is (N)).
* `PetriTensorModel X L n` (named): the matrix model, read on sheaves: the matrix at a point is
  injective iff the multiplication `Γ(𝒜_w) ⊗ Γ(ℬ_w) → Γ(𝒜_w ⊗ ℬ_w)` on the fibre is, with
  `[𝒜_w] + [ℬ_w] = [i^*L]`.
* `openPetriClosedOnStratum_of_tensorModel` (proved): `OpenPetriClosedOnStratum` from it.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

section Curve

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- A frame of an invertible module of class `[D]`: a regular meromorphic section `s` and `f ≠ 0`
with `div s + div f = D`. -/
theorem exists_frame_of_class (L : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L]
    (hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L)
    (D : ClosedPoint C →₀ ℤ)
    (h : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property L hL =
      divisorClass g D) :
    ∃ (s : MeromorphicSection C.sheaf L) (hs : IsRegularMeromorphicSection C.sheaf L s)
      (f : C.functionField) (hf : f ≠ 0), sectionDivisor g L s hs + divOf g hf = D := by
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral C L
  have hcls : divisorClass g (sectionDivisor g L s hs) = divisorClass g D :=
    (divisorClass_sectionDivisor g L s hs hL).trans h
  obtain ⟨f, hf, hfD⟩ := exists_divOf_eq_of_divisorClass_eq_zero g
    (D := D - sectionDivisor g L s hs) (by rw [map_sub, hcls, sub_self])
  exact ⟨s, hs, f, hf, by rw [hfD]; abel⟩

/-- **The Petri map is the multiplication of sections, for any modules of the right classes**
(proved): if `[L] = [D]` and `[N] = [K - D]` then `petriMap g D K` is injective iff
`Γ(L) ⊗ Γ(N) → Γ(L ⊗ N)` is. -/
theorem petriMap_injective_iff_tensorPairing_of_class (L N : C.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L)
    (hN : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property N)
    (D K : ClosedPoint C →₀ ℤ)
    (h1 : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property L hL =
      divisorClass g D)
    (h2 : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property N hN =
      divisorClass g (K - D)) :
    Function.Injective (petriMap g D K) ↔ TensorPairingInjective g L N := by
  letI := ffAlg g
  have : IsIntegral C := inferInstance
  haveI : FiniteDimensional ℂ (rrSpace g D) := rrSpaceFinite g D
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L :=
    hL.toAlgebraicGeometry
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property N :=
    hN.toAlgebraicGeometry
  obtain ⟨s, hs, f, hf, hD⟩ := exists_frame_of_class g L hL D h1
  obtain ⟨t, ht, f', hf', hE⟩ := exists_frame_of_class g N hN (K - D) h2
  let α := (RR.sectionsEquivRR g L s hs hf).trans (LinearEquiv.ofEq _ _ (by rw [hD]))
  let β := (RR.sectionsEquivRR g N t ht hf').trans (LinearEquiv.ofEq _ _ (by rw [hE]))
  refine PetriPairing.injective_iff_pairing (rrSpace g D) (rrSpace g (K - D)) α β
    (fun v w => PetriPairing.mulSec L N v w) fun d v w => ?_
  have hsum : ∑ i, ((α (v i) : C.functionField)) * ((β (w i) : C.functionField)) =
      (f⁻¹ * f'⁻¹) * ∑ i, genericCoord C L s hs (v i) * genericCoord C N t ht (w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (f⁻¹ * genericCoord C L s hs (v i)) * (f'⁻¹ * genericCoord C N t ht (w i)) = _
    ring
  rw [hsum, mul_eq_zero]
  rw [PetriPairing.sum_mulSec_eq_zero_iff C L N s hs t ht v w]
  constructor
  · intro h
    exact Or.inr h
  · rintro (h | h)
    · exact absurd h (mul_ne_zero (inv_ne_zero hf) (inv_ne_zero hf'))
    · exact h

/-- **(N), curve part** (proved): a divisor of the class of an invertible module of degree
`2g - 2` with `H¹ ≠ 0` is canonical (`h⁰(K_ω - K₀) = h¹(K₀) ≠ 0` in degree `0`, so
`K₀ ~ K_ω`). -/
theorem isCanonicalDivisor_of_class {K₀ : ClosedPoint C →₀ ℤ} (N : C.Modules)
    (hN : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property N)
    (hcls : divisorClass g K₀ =
      Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property N hN)
    (hdeg : Stacks.Picard.picardDegree g (topologicalKrullDim_le_one g)
      (Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property N hN) =
        2 * (genus g : ℤ) - 2)
    (hh1 : Module.finrank ℂ (cohomologyOverField ℂ g N 1) ≠ 0) : IsCanonicalDivisor g K₀ := by
  obtain ⟨Kω, hω⟩ := exists_isDualizingDivisor g
  have hωc := isCanonicalDivisor_of_isDualizingDivisor g hω
  have hd : divDeg K₀ = 2 * (genus g : ℤ) - 2 := by
    have h := picardDegree_divisorClass g K₀
    rw [hcls, hdeg] at h
    exact h.symm
  have h1 := h1_eq_h0_canonical_sub g hω K₀
  set R := Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g K₀)
  have hRc : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property R.obj
      R.property = divisorClass g K₀ :=
    Stacks.Picard.classOf_picardRepresentative C.toRingedSpace _
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ R.property hN).1
    (hRc.trans hcls)
  have hne : h0 g (Kω - K₀) ≠ 0 := by
    rw [← h1, finrank_cohomologyOverField_eq_of_iso ℂ g e 1]
    exact hh1
  have hdeg0 : divDeg (Kω - K₀) = 0 := by
    have h := divDeg_add' (Kω - K₀) K₀
    rw [sub_add_cancel, hωc.1, hd] at h
    omega
  obtain ⟨f, hf, he⟩ := exists_add_divOf_eq_zero g (Kω - K₀) hdeg0 hne
  have e0 : Kω + divOf g hf - K₀ = 0 := by rw [← he]; abel
  have e1 : K₀ = Kω + divOf g hf := (sub_eq_zero.1 e0).symm
  refine ⟨hd, ?_⟩
  rw [e1]
  exact (finrank_rrSpace_add_divOf g Kω hf).trans hωc.2

end Curve

/-! ### The sheaf-side matrix model -/

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- **The Petri matrix model, on sheaves** (named, true): near every point of an atlas there is
an affine open `Spec A'`, finitely many reduced pieces `((A'/J_i)_{h_i})_red` containing every
`ℂ`-point with `h⁰ = r + 1`, and on each piece a matrix `M_i` such that, at every `ℂ`-point `ρ`
of the piece with `h⁰ = r + 1`, lying over `c`, there are invertible modules `𝒜_w`, `ℬ_w` on the
fibre `C_c` with

* `[𝒜_w] = [D]` for every divisor `D` of the fibre of the atlas family,
* `[𝒜_w] + [ℬ_w] = [i^*L]`,
* `M_i(ρ)` injective iff `Γ(𝒜_w) ⊗ Γ(ℬ_w) → Γ(𝒜_w ⊗ ℬ_w)` is.

(`𝒜_w = j_w^*𝒜`, `ℬ_w = j_w^*(𝒜^∨ ⊗ pr_X^*L)`; on the reduced stratum `π_*𝒜`,
`π_*(𝒜^∨ ⊗ pr_X^*L)` and `π_*pr_X^*L` are locally free of ranks `r + 1`, `r + 1 - d + n`, `n + 1`
and commute with base change; `M_i` is the matrix of the multiplication in local frames, composed
with the injection `Γ(𝒜_w ⊗ ℬ_w) ≅ Γ(i^*L)`.) -/
def PetriTensorModel : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (r d : ℕ) (A : PicardAtlas X L n b d) (x : A.W),
    ∃ (A' : Type) (_ : CommRing A') (U : Spec (.of A') ⟶ A.W) (_ : IsOpenImmersion U),
      x ∈ Set.range U.base ∧
      ∃ (κ : Type) (_ : Fintype κ) (J : κ → Ideal A') (h : κ → A') (m k : κ → ℕ)
        (M : ∀ i, Matrix (Fin (m i)) (Fin (k i)) (Realize.pieceRing (J i) (h i))),
        (∀ φ : A' →+* ℂ, Spec.map (CommRingCat.ofHom φ) ≫ U ≫ A.s = 𝟙 _ →
          Module.finrank ℂ (cohomologyOverField ℂ
            (pullback.snd (pullback.snd (univQ b) A.p) (Spec.map (CommRingCat.ofHom φ) ≫ U))
            ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p)
              (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj A.𝒜) 0) = r + 1 →
          ∃ i, (∀ y ∈ J i, φ y = 0) ∧ φ (h i) ≠ 0) ∧
        ∀ (i : κ) (ρ : Realize.pieceRing (J i) (h i) →+* ℂ),
          Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U ≫ A.s = 𝟙 _ →
          Module.finrank ℂ (cohomologyOverField ℂ
            (pullback.snd (pullback.snd (univQ b) A.p)
              (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U))
            ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p)
              (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U))).obj
                A.𝒜) 0) = r + 1 →
          ∀ c : Fin n → ℂ,
            (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U) ≫ A.p =
              evalPt c →
            ∀ [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
              [IsCurve ℂ (curveOf X L (comb X L b c))]
              [IsLocallyNoetherian
                (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
              (hM : Stacks.SheafOfModules.IsInvertible
                (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme.sheaf.obj
                (Stacks.RegularSectionSequence.zeroScheme X.left L
                  (comb X L b c)).subscheme.ringCatSheaf.property
                ((Scheme.Modules.pullback (curveι L (comb X L b c))).obj L)),
              ∃ (𝒜w ℬw : (Stacks.RegularSectionSequence.zeroScheme X.left L
                    (comb X L b c)).subscheme.Modules)
                (h𝒜 : Stacks.SheafOfModules.IsInvertible _ _ 𝒜w)
                (hℬ : Stacks.SheafOfModules.IsInvertible _ _ ℬw),
                (∀ D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L
                    (comb X L b c)).subscheme →₀ ℤ,
                  FibreIs X L n A.p A.𝒜 c
                    (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U) D →
                  Stacks.SheafOfModules.picardClass _ _ 𝒜w h𝒜 =
                    divisorClass (curveOf X L (comb X L b c)) D) ∧
                Stacks.SheafOfModules.picardClass _ _ 𝒜w h𝒜 +
                    Stacks.SheafOfModules.picardClass _ _ ℬw hℬ =
                  Stacks.SheafOfModules.picardClass _ _ _ hM ∧
                (TensorPairingInjective (curveOf X L (comb X L b c)) 𝒜w ℬw ↔
                  Function.Injective ((M i).map ρ).mulVecLin)

/-- **The matrix model from the sheaf-side one** (proved), on an abelian surface: the divisors of
the class of `i^*L` are canonical, Petri injectivity does not depend on the canonical divisor, and
the Petri map is the multiplication of sections. -/
theorem petriMatrixModel_of_tensorModel (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hT : PetriTensorModel X L n) : PetriMatrixModel X L n := by
  intro b r d A x
  obtain ⟨A', _, U, _, hx, κ, _, J, h, m, k, M, hcov, hmod⟩ := hT b r d A x
  refine ⟨A', inferInstance, U, inferInstance, hx, κ, inferInstance, J, h, m, k, M, hcov,
    fun i ρ hφ hh c hc _ _ _ _ D K hF hK => ?_⟩
  obtain ⟨hMinv, hdeg, hh1⟩ :=
    restriction_numericallyCanonical X hdim L hamp n hh0 (comb X L b c)
  obtain ⟨𝒜w, ℬw, h𝒜, hℬ, hcl, hsum, hiff⟩ := hmod i ρ hφ hh c hc hMinv
  obtain ⟨K₀, hK₀⟩ := exists_divisorClass_eq (curveOf X L (comb X L b c))
    (Stacks.SheafOfModules.picardClass _ _ _ hMinv)
  have hK₀c : IsCanonicalDivisor (curveOf X L (comb X L b c)) K₀ :=
    isCanonicalDivisor_of_class _ _ hMinv hK₀ hdeg hh1
  have hℬcls : Stacks.SheafOfModules.picardClass _ _ ℬw hℬ =
      divisorClass (curveOf X L (comb X L b c)) (K₀ - D) := by
    rw [map_sub, hK₀, ← hcl D hF]
    exact eq_sub_of_add_eq' hsum
  rw [petriMap_injective_iff_of_isCanonicalDivisor _ D hK hK₀c,
    petriMap_injective_iff_tensorPairing_of_class _ 𝒜w ℬw h𝒜 hℬ D K₀ (hcl D hF) hℬcls]
  exact hiff

end Sard

/-- The sheaf-side matrix model, on every setting (named, true). -/
def OpenPetriTensorModel : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.PetriTensorModel X L n

/-- **`PetriClosedOnStratum` on every setting from the sheaf-side matrix model** (proved). -/
theorem openPetriClosedOnStratum_of_tensorModel (h : OpenPetriTensorModel) :
    OpenPetriClosedOnStratum :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.petriClosedOnStratum_of_model
      (Sard.petriMatrixModel_of_tensorModel X hdim L hamp n hh0 (h X hdim L hamp n hn hh0 hNS))


end AbelianPetri
