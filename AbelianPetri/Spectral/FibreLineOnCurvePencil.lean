/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.FibreLineOnCurve
import AbelianPetri.Spectral.FibreMatrixLM
import AbelianPetri.Spectral.Theta.SectionsCurve
import AbelianPetri.KernelCurve
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.HigherRankIrreducibleCriterion

/-!
# The curve through `H¹` on the lines `{x} × ℙ¹` (H4, step 7): the criterion for the pencil

`FibreLineOnCurve.lean` proves `x^* Q ≠ 0 ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0` given `dim E(x) = 2` and,
where `x^* Q ≠ 0`, `dim Q(x) = 1`. For the pencil `φ - l q : E_{C,A} → i_* 𝒪_C(K - D)` both
dimensions are proved here and in `FibreMatrixLM.lean`, so the criterion holds with no further
hypothesis.

## Proved

* `finrank_fibreModule`: a finite locally free sheaf of rank `r` on `Spec ℂ` has fibre of
  dimension `r`; `subsingleton_fibreModule`: the zero sheaf has fibre zero.
* `exists_curve_point`: if `x^* i_* 𝒪_C(D) ≠ 0` the image of `x` is on `C` (the support of a
  push-forward along a closed immersion is in its image).
* `exists_section_of_mem`: a `ℂ`-point of `X` whose image is on `C` factors through `C` (the
  point of `C` above it is closed, and `Theta.eq_pointX`).
* `finrank_fibreAt_comp_pushedLineBundle`: for a `ℂ`-point `σ` of `C`,
  `dim (i_* 𝒪_C(D))(σ ≫ i) = 1`: affine base change along the closed immersion `i` for the
  cartesian square `(σ, 𝟙, i, σ ≫ i)` gives `(σ ≫ i)^* i_* 𝒪_C(D) ≅ σ^* 𝒪_C(D)`, which is
  finite locally free of rank one.
* `finrank_fibreAt_pushedLineBundle`: `dim Q(x) = 1` wherever `x^* Q ≠ 0`, for
  `Q = i_* 𝒪_C(D)`.
* `not_isZero_pullback_iff_mem_range`: `x^* i_* 𝒪_C(D) ≠ 0 ⟺ x ∈ C` (set form).
* `not_isZero_pullback_iff_nontrivial_H1_lmE`, `mem_range_iff_nontrivial_H1_lmE`: **the
  criterion for the pencil**: under the hypotheses of `FibreMatrix.finrank_fibreAt_lmE` and the
  epimorphism hypotheses of `fibreGluing`, for every `ℂ`-point `x` of `X`,
  `x ∈ C ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0`, both with `x ∈ C` read as `x^* i_* 𝒪_C(K - D) ≠ 0` and
  as `x ∈ Set.range (curveι L t)`.

## Not proved

* The criterion with `finrank ℂ H¹ ≠ 0` instead of `Nontrivial H¹`: on the curve this needs
  `H¹(F|_{x × ℙ¹}(-1))` finite dimensional (see `FibreLineOn.lean`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri.Spectral.FibreLine

open Module Stacks.Zeta MonoidalCategory

/-- The fibre of a finite locally free sheaf of rank `r` on the point. -/
theorem finrank_fibreModule {N : (Spec (.of ℂ)).Modules} [N.IsQuasicoherent] (r : ℕ)
    (hN : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} N r) :
    finrank ℂ (fibreModule N) = r := by
  have h2 := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
    (asIso N.fromTildeΓ).symm hN
  exact ((Stacks.Modules.tilde_isFiniteLocallyFreeOfRank_iff_module ℂ
    (fibreModule N) r).1 h2).finrank_eq

variable {X : Over (Spec (.of ℂ))} (L : X.left.Modules) (t : Γ(L, ⊤))
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

/-- A point where the pushed line bundle has nonzero fibre is on the curve. -/
theorem exists_curve_point [Stacks.Ample.IsInvertibleModule X.left L] [IsLocallyNoetherian X.left]
    (hne : ¬ IsZero ((Scheme.Modules.pullback x).obj (pushedLineBundle L t D))) :
    ∃ (y : Spec (.of ℂ)) (c : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme),
      (curveι L t).base c = x.base y := by
  by_contra hn
  push Not at hn
  apply hne
  have := pushedCoherent X L t D
  have : (pushedLineBundle L t D).IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  refine KL.isZero_of_supp_eq_empty _ ?_
  rw [Stacks.Modules.supp_pullback]
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  obtain ⟨c, hc⟩ :=
    Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage.supp_pushforward_subset_range
      (curveι L t) _ hy
  exact hn y c hc

omit [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
include hx in
/-- A `ℂ`-point of `X` whose image is on the curve factors through it. -/
theorem exists_section_of_mem (y : Spec (.of ℂ))
    (c : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
    (hc : (curveι L t).base c = x.base y) :
    ∃ σ : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme,
      σ ≫ curveι L t = x := by
  have hxi : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id (Y := Spec (.of ℂ)) X.hom x hx
  have hrange : Set.range x.base = {x.base y} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rw [Set.mem_singleton_iff, Subsingleton.elim w y]
    · rintro rfl
      exact ⟨y, rfl⟩
  have hcl : IsClosed ({x.base y} : Set X.left) :=
    hrange ▸ x.isClosedEmbedding.isClosed_range
  have hcc :
      IsClosed ({c} : Set (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) := by
    have : ({c} : Set _) = (curveι L t).base ⁻¹' {x.base y} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl
        exact hc
      · intro hz
        exact (curveι L t).isClosedEmbedding.injective (hz.trans hc.symm)
    rw [this]
    exact hcl.preimage (curveι L t).base.hom.continuous
  let p : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme := ⟨c, hcc⟩
  have h := Theta.eq_pointX L t p (Over.homMk x hx : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) y hc.symm
  exact ⟨Theta.pointSection (curveOf X L t) p, (congrArg (fun a => a.left) h).symm⟩

omit [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme] in
/-- The fibre of `i_* 𝒪_C(D)` at a point `σ` of the curve is that of `𝒪_C(D)`: a line (affine
base change along the closed immersion, the square `σ, 𝟙, i, σ ≫ i` being cartesian). -/
theorem finrank_fibreAt_comp_pushedLineBundle
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    [(pushedLineBundle L t D).IsQuasicoherent]
    (σ : Spec (.of ℂ) ⟶ (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme) :
    finrank ℂ (fibreAt (σ ≫ curveι L t) (pushedLineBundle L t D)) = 1 := by
  set A := Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)
  have : Stacks.Ample.IsInvertibleModule _ A.obj := A.property.toAlgebraicGeometry
  have hM1 := KernelsDet.ofRank_one A.obj
  have : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      A.obj := A.property
  have hA := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ A.obj
  have : A.obj.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent A.obj).1
  have hpb : IsPullback σ (𝟙 _) (curveι L t) (σ ≫ curveι L t) := by
    have := (IsPullback.id_vert σ).paste_horiz (IsKernelPair.id_of_mono (curveι L t))
    simpa using this
  have hiso := Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    hpb A.obj
  let e : (Scheme.Modules.pullback (σ ≫ curveι L t)).obj (pushedLineBundle L t D) ≅
      (Scheme.Modules.pullback σ).obj A.obj :=
    @asIso _ _ _ _ ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hpb.w).app A.obj)
      hiso ≪≫ (Scheme.Modules.pushforwardId _).app _
  have h1 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback σ).obj A.obj) 1 :=
    @AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback _ _ σ A.obj 1 hM1
  have : ((Scheme.Modules.pullback (σ ≫ curveι L t)).obj
      (pushedLineBundle L t D)).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
  exact finrank_fibreModule 1
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso e.symm h1)

include hx in
/-- **(b) The fibre of `i_* 𝒪_C(D)` at a point where it is not zero is a line.** -/
theorem finrank_fibreAt_pushedLineBundle [Stacks.Ample.IsInvertibleModule X.left L]
    [IsLocallyNoetherian X.left] [(pushedLineBundle L t D).IsQuasicoherent]
    (hne : ¬ IsZero ((Scheme.Modules.pullback x).obj (pushedLineBundle L t D))) :
    finrank ℂ (fibreAt x (pushedLineBundle L t D)) = 1 := by
  obtain ⟨y, c, hc⟩ := exists_curve_point L t D x hne
  obtain ⟨σ, rfl⟩ := exists_section_of_mem L t x hx y c hc
  exact finrank_fibreAt_comp_pushedLineBundle L t D σ

/-- The fibre of the zero sheaf on the point is zero. -/
theorem subsingleton_fibreModule {N : (Spec (.of ℂ)).Modules} (hz : IsZero N) :
    Subsingleton (fibreModule N) := by
  have e : (𝟙 N : N ⟶ N) = 0 := hz.eq_of_src _ _
  have h0 : ∀ z : fibreModule N, z = 0 := fun z => by
    have := ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) e) z
    simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at this
    exact this
  exact ⟨fun a b => by rw [h0 a, h0 b]⟩

include hx in
/-- **On the curve, set form**: `x^* i_* 𝒪_C(D) ≠ 0` iff the image of `x` is on the curve. -/
theorem not_isZero_pullback_iff_mem_range [Stacks.Ample.IsInvertibleModule X.left L]
    [IsLocallyNoetherian X.left] [(pushedLineBundle L t D).IsQuasicoherent] (y : Spec (.of ℂ)) :
    ¬ IsZero ((Scheme.Modules.pullback x).obj (pushedLineBundle L t D)) ↔
      x.base y ∈ Set.range (curveι L t).base := by
  constructor
  · intro hne
    obtain ⟨y', c, hc⟩ := exists_curve_point L t D x hne
    exact ⟨c, hc.trans (congrArg x.base (Subsingleton.elim y' y))⟩
  · rintro ⟨c, hc⟩ hz
    obtain ⟨σ, rfl⟩ := exists_section_of_mem L t x hx y c hc
    have h1 := finrank_fibreAt_comp_pushedLineBundle L t D σ
    have := subsingleton_fibreModule hz
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1

section LM

open PencilFamily PencilEnd SpectralLine NotSquare KLVanish DegDiv ExceptionalCurveContraction
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The criterion for the pencil, with no hypothesis left**: under the hypotheses of
`FibreMatrix.finrank_fibreAt_lmE`, for every `ℂ`-point `x` of `X`,
`x^* i_* 𝒪_C(K - D) ≠ 0 ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0`. -/
theorem not_isZero_pullback_iff_nontrivial_H1_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) :
    ¬ IsZero ((Scheme.Modules.pullback x).obj (pushedLineBundle L t (K - D))) ↔
      Nontrivial ((fibreGluing φ q x hx hQ h h').twist (-1)).H1 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact not_isZero_pullback_iff_nontrivial_H1 φ q x hx hQ h h'
    (FibreMatrix.finrank_fibreAt_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ x)
    (finrank_fibreAt_pushedLineBundle L t (K - D) x hx)

/-- **The criterion for the pencil, set form**: `x ∈ C ⟺ H¹(F|_{x × ℙ¹}(-1)) ≠ 0`. -/
theorem mem_range_iff_nontrivial_H1_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)
    (y : Spec (.of ℂ)) :
    x.base y ∈ Set.range (curveι L t).base ↔
      Nontrivial ((fibreGluing φ q x hx hQ h h').twist (-1)).H1 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rw [← not_isZero_pullback_iff_mem_range L t (K - D) x hx y]
  exact not_isZero_pullback_iff_nontrivial_H1_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2
    q φ hq hφ hQ h h' x hx

end LM

end AbelianPetri.Spectral.FibreLine
