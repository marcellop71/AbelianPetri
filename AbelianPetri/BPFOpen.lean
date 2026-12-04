/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLOrigin

/-!
# Base-point freeness is open on the Brill–Noether strata

On a smooth projective curve a divisor is base-point free iff every point lies in the
non-vanishing locus of a global section of its line bundle (`isBasePointFree_iff_nonvanishing`).
In a proper flat family with invertible `F`, among the points with `h⁰ = r + 1` this is an open
condition (`CutG.fibreNV_locally_open`): on a chart of a kernel model of `H⁰` the frames of the
free kernel span every fibre's sections, the common vanishing locus of the frames is closed, and so
is its image under the proper map. Hence `BPFOpenOnStratum` (`openBPFOpenOnStratum`). Also: the
kernel model of `H⁰` on a chart, natural in the base (`FreeModel`), and closed cuts give chart data
(`ClosedCut`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Order Stacks.Zeta

namespace AbelianPetri
namespace Sard
namespace Gen

variable (C : Scheme.{0}) [IsIntegral C] [IsLocallyNoetherian C] (A : C.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A]
  (s : MeromorphicSection C.sheaf A) (hs : IsRegularMeromorphicSection C.sheaf A s)

/-- **A global section whose germ generates the stalk at a prime divisor has the least order
allowed there** (converse of `span_germ_eq_top_of_ord_eq`). -/
theorem ord_eq_of_span_germ_eq_top (Z : PrimeDivisor C)
    [IsDiscreteValuationRing (C.presheaf.stalk Z.genericPoint)] (t : Γ(A, ⊤))
    (hgen : Submodule.span (C.presheaf.stalk Z.genericPoint)
      {A.presheaf.germ ⊤ Z.genericPoint trivial t} = ⊤) :
    genericCoord C A s hs t ≠ 0 ∧
      C.ord (genericCoord C A s hs t) Z.genericPoint +
        orderOfVanishingMeromorphic C A s hs Z = 0 := by
  have hZ1 := PrimeDivisor.coheight_genericPoint Z
  obtain ⟨m, hm, b, hb⟩ := (orderOfVanishingMeromorphicData C A s hs Z).2.1
  have hval : genericValue C A s = b • A.presheaf.stalkSpecializes
      ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint)) m :=
    meromorphicGenericValue_eq C A s _ hb
  have hordb : orderOfVanishingMeromorphic C A s hs Z = C.ord b Z.genericPoint :=
    (orderOfVanishingMeromorphicData C A s hs Z).2.2 m hm b hb
  obtain ⟨hb0, hm0⟩ : b ≠ 0 ∧ A.presheaf.stalkSpecializes
      ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint)) m ≠ 0 := by
    have := genericValue_ne_zero C A s hs
    rw [hval] at this
    exact smul_ne_zero_iff.mp this
  set a := genericCoord C A s hs t
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (hm ▸ Submodule.mem_top (x := A.presheaf.germ ⊤ Z.genericPoint trivial t))
  have hsp : A.presheaf.stalkSpecializes
      ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint))
      (A.presheaf.germ ⊤ Z.genericPoint trivial t) = A.presheaf.germ ⊤ (genericPoint C) trivial t :=
    TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  rw [genericCoord_spec C A s hs t, hval, smul_smul, ← hr,
    Stacks.ModuleStalkSpecialization.stalkSpecializes_smul A _ r m] at hsp
  have hra : C.presheaf.stalkSpecializes
      ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint)) r = a * b :=
    smul_left_injective _ hm0 hsp
  -- `r` is a unit: `m ∈ span {r • m}`
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hgen ▸ Submodule.mem_top (x := m))
  rw [← hr, smul_smul] at hc
  have hcr : c * r = 1 := by
    have h1 := congrArg (A.presheaf.stalkSpecializes
      ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint))) hc
    rw [Stacks.ModuleStalkSpecialization.stalkSpecializes_smul A _ (c * r) m] at h1
    have h2 : C.presheaf.stalkSpecializes
        ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint)) (c * r) = 1 := by
      have h3 : (C.presheaf.stalkSpecializes
          ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint)) (c * r)) •
          A.presheaf.stalkSpecializes
            ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint)) m =
          (1 : C.functionField) • A.presheaf.stalkSpecializes
            ((genericPoint_spec C).specializes (Set.mem_univ Z.genericPoint)) m := by
        rw [one_smul]; exact h1
      exact smul_left_injective _ hm0 h3
    have hinj : Function.Injective (algebraMap (C.presheaf.stalk Z.genericPoint) C.functionField) :=
      IsFractionRing.injective _ _
    apply hinj
    rw [map_one, algebraMap_functionField_eq_stalkSpecializes]
    exact h2
  have hunit : IsUnit r := ⟨⟨r, c, by rw [mul_comm]; exact hcr, hcr⟩, rfl⟩
  have hord0 : C.ord (a * b) Z.genericPoint = 0 := by
    rw [← hra, ← algebraMap_functionField_eq_stalkSpecializes]
    exact ord_algebraMap_isUnit hZ1 hunit
  have hab0 : a * b ≠ 0 := by
    rw [← hra, ← algebraMap_functionField_eq_stalkSpecializes]
    exact (hunit.map _).ne_zero
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  refine ⟨ha0, ?_⟩
  rw [Scheme.ord_mul ha0 hb0] at hord0
  omega

end Gen

/-- **On a curve: `D` is base point free iff `𝒪_C(D)` is generated by global sections**, each
stalk by the germ of one global section. -/
theorem isBasePointFree_iff_generated {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g]
    [Smooth g] [IsCurve ℂ g] [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ) :
    IsBasePointFree g D ↔ ∀ y : C, ∃ τ : Γ(divisorSheaf g D, ⊤),
      Submodule.span (C.presheaf.stalk y) {(divisorSheaf g D).presheaf.germ ⊤ y trivial τ} = ⊤ := by
  refine ⟨fun hD y => exists_section_span_germ_eq_top g D hD y, fun H => ?_⟩
  let := ffAlg g
  have : IsIntegral C := inferInstance
  set c := divisorClass g D
  set A : C.Modules := divisorSheaf g D
  have hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A :=
    (Stacks.Picard.picardRepresentative C.toRingedSpace c).property
  have : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property A :=
    hL.toAlgebraicGeometry
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral C A
  have hcls : divisorClass g (sectionDivisor g A s hs) = c :=
    (divisorClass_sectionDivisor g A s hs hL).trans
      (Stacks.Picard.classOf_picardRepresentative C.toRingedSpace c)
  obtain ⟨f, hf, hfD⟩ := exists_divOf_eq_of_divisorClass_eq_zero g
    (D := D - sectionDivisor g A s hs) (by rw [map_sub, hcls, sub_self])
  have hD' : D = sectionDivisor g A s hs + divOf g hf := by rw [hfD]; abel
  intro x
  obtain ⟨τ, hτ⟩ := H x.1
  let Z := primeDivisorOfClosedPoint g x
  have hgp : Z.genericPoint = x.1 := PrimeDivisor.genericPoint_ofCoheightOne _ _
  have : IsDiscreteValuationRing (C.presheaf.stalk Z.genericPoint) :=
    Stacks.BombieriStepanov.isDiscreteValuationRing_stalk_of_coheight_eq_one g _
      (PrimeDivisor.coheight_genericPoint Z)
  have hτZ : Submodule.span (C.presheaf.stalk Z.genericPoint)
      {A.presheaf.germ ⊤ Z.genericPoint trivial τ} = ⊤ := by
    rw [hgp]; exact hτ
  obtain ⟨ha0, hord⟩ := Gen.ord_eq_of_span_germ_eq_top C A s hs Z τ hτZ
  set a := genericCoord C A s hs τ
  have hmemA : a ∈ rrSpace g (sectionDivisor g A s hs) := by
    rw [← range_coordLinear g A s hs]; exact ⟨τ, rfl⟩
  have hφ0 : f⁻¹ * a ≠ 0 := mul_ne_zero (inv_ne_zero hf) ha0
  refine ⟨f⁻¹ * a, ?_, hφ0, ?_⟩
  · rw [hD', mem_rrSpace_add_divOf_iff g hf, mul_inv_cancel_left₀ hf]
    exact hmemA
  · have h1 := Scheme.ord_mul (x := x.1) hf hφ0
    rw [mul_inv_cancel_left₀ hf] at h1
    have hDx : D x = sectionDivisor g A s hs x + C.ord f x.1 := by
      conv_lhs => rw [hD']
      rfl
    rw [hDx, sectionDivisor_apply]
    rw [hgp] at hord
    have hZd : orderOfVanishingMeromorphic C A s hs Z =
        orderOfVanishingMeromorphic C A s hs (primeDivisorOfClosedPoint g x) := rfl
    rw [hZd] at hord
    omega



/-! ### Generation at a point is non-vanishing (invertible modules) -/

/-- For an invertible module, the germ of a global section spans the stalk at `x` iff the section
does not vanish at `x` (`germ ∉ 𝔪_x M_x`; Nakayama on the free rank-one stalk). -/
theorem mem_nonvanishingLocus_iff_span {X : Scheme.{0}} (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) (x : X) :
    x ∈ Stacks.Ample.nonvanishingLocus M s ↔
      Submodule.span (X.presheaf.stalk x) {M.presheaf.germ ⊤ x trivial s} = ⊤ := by
  constructor
  · intro h
    have hb := Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus M s h
    rw [eq_top_iff]
    intro m _
    obtain ⟨r, rfl⟩ := hb.2 m
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  · intro hspan
    rw [Stacks.Ample.mem_nonvanishingLocus_iff]
    intro hmem
    obtain ⟨V, hx, e, hb⟩ := Stacks.InvertibleStalk.exists_germ_isStalkBasis M x
    set b0 := M.presheaf.germ V x hx e
    have htop : Stacks.ModuleStalk.maximalSmul M x = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le, Set.singleton_subset_iff]
      exact hmem
    have hspan0 : Submodule.span (X.presheaf.stalk x) {b0} = ⊤ := by
      rw [eq_top_iff]
      intro m _
      obtain ⟨r, rfl⟩ := hb.2 m
      exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
    have hb0 : b0 ∈ Stacks.ModuleStalk.maximalSmul M x := htop ▸ Submodule.mem_top
    rw [Stacks.ModuleStalk.maximalSmul, ← hspan0, Submodule.mem_smul_span_singleton] at hb0
    obtain ⟨a, ha, hab⟩ := hb0
    have h1 : a = 1 := hb.1 (show a • b0 = (1 : X.presheaf.stalk x) • b0 by rw [hab, one_smul])
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      ((Ideal.eq_top_iff_one _).2 (h1 ▸ ha))

/-- **Non-vanishing form**: `D` is base point free iff every point lies in the
non-vanishing locus of some global section of `𝒪_C(D)`. -/
theorem isBasePointFree_iff_nonvanishing {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g]
    [Smooth g] [IsCurve ℂ g] [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ) :
    IsBasePointFree g D ↔ ∀ y : C, ∃ τ : Γ(divisorSheaf g D, ⊤),
      y ∈ Stacks.Ample.nonvanishingLocus (divisorSheaf g D) τ := by
  have hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property
      (divisorSheaf g D) :=
    (Stacks.Picard.picardRepresentative C.toRingedSpace (divisorClass g D)).property
  have : Stacks.Ample.IsInvertibleModule C (divisorSheaf g D) := hL.toAlgebraicGeometry
  rw [isBasePointFree_iff_generated]
  exact forall_congr' fun y => exists_congr fun τ => (mem_nonvanishingLocus_iff_span _ τ y).symm


/-! ### Transport to the family fibre -/

open InfBN

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- A section non-vanishing at `f y` pulls back, through an isomorphism `f^*N ≅ M`, to a section
of `M` non-vanishing at `y`. -/
theorem exists_nonvanishing_of_iso {Y Z : Scheme.{0}} (f : Y ⟶ Z) (N : Z.Modules) (M : Y.Modules)
    (E : (Scheme.Modules.pullback f).obj N ≅ M) (s : Γ(N, ⊤)) (y : Y)
    (hy : f y ∈ Stacks.Ample.nonvanishingLocus N s) :
    ∃ t : Γ(M, ⊤), y ∈ Stacks.Ample.nonvanishingLocus M t := by
  refine ⟨E.hom.app ⊤ (pullbackGlobalSections f N s), ?_⟩
  rw [Stacks.Ample.nonvanishingLocus_congr E,
    ← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  exact hy

/-- **On the family fibre.** At a `ℂ`-point `w` over `c` whose fibre is `𝒪(D)`, `D` is
base point free iff every point of the fibre of the family lies in the non-vanishing locus of a
global section of the restricted family. -/
theorem isBasePointFree_iff_fibre [Stacks.Ample.IsInvertibleModule X.left L]
    {b : Fin n → Γ(L, ⊤)} {W : Scheme.{0}} (p : W ⟶ affSp n)
    (𝒜 : (pullback (univQ b) p).Modules) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W)
    (hw : w ≫ p = evalPt c)
    [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
    [IsCurve ℂ (curveOf X L (comb X L b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
    (D : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ)
    (hF : FibreIs X L n p 𝒜 c w D) :
    IsBasePointFree (curveOf X L (comb X L b c)) D ↔
      ∀ x : ↥(pullback (pullback.snd (univQ b) p) w),
        ∃ τ : Γ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) p) w)).obj 𝒜, ⊤),
          x ∈ Stacks.Ample.nonvanishingLocus
            ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) p) w)).obj 𝒜) τ := by
  obtain ⟨ι', hι, hPB⟩ := exists_curve_isPullback (L := L) b c
  let jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
      pullback (univQ b) p :=
    pullback.lift ι' (curveOf X L (comb X L b c) ≫ w) (by rw [hPB.w, Category.assoc, hw])
  have hj1 : jW ≫ pullback.snd (univQ b) p = curveOf X L (comb X L b c) ≫ w :=
    pullback.lift_snd _ _ _
  have hj2 : jW ≫ pullback.fst (univQ b) p = ι' := pullback.lift_fst _ _ _
  obtain ⟨E⟩ := hF jW hj1 (by rw [reassoc_of% hj2]; exact hι)
  have S2 : IsPullback jW (curveOf X L (comb X L b c)) (pullback.snd (univQ b) p) w :=
    IsPullback.of_right (by rw [hj2, hw]; exact hPB) hj1 (IsPullback.of_hasPullback _ _)
  let e := S2.isoPullback
  have hf : e.inv ≫ jW = pullback.fst (pullback.snd (univQ b) p) w := S2.isoPullback_inv_fst
  have hf' : e.hom ≫ pullback.fst (pullback.snd (univQ b) p) w = jW := by
    rw [← hf, Iso.hom_inv_id_assoc]
  -- the two transports
  let M1 : (Scheme.Modules.pullback e.inv).obj (lineBundle L (comb X L b c) D) ≅
      (Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) p) w)).obj 𝒜 :=
    (Scheme.Modules.pullback e.inv).mapIso E.symm ≪≫
      (Scheme.Modules.pullbackComp e.inv jW).app 𝒜 ≪≫ eqToIso (by rw [hf])
  let M2 : (Scheme.Modules.pullback e.hom).obj
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) p) w)).obj 𝒜) ≅
      lineBundle L (comb X L b c) D :=
    (Scheme.Modules.pullbackComp e.hom _).app 𝒜 ≪≫ eqToIso (by rw [hf']) ≪≫ E
  rw [isBasePointFree_iff_nonvanishing]
  constructor
  · intro h x
    obtain ⟨σ, hσ⟩ := h (e.inv x)
    exact exists_nonvanishing_of_iso e.inv _ _ M1 σ x hσ
  · intro h y
    obtain ⟨τ, hτ⟩ := h (e.hom y)
    exact exists_nonvanishing_of_iso e.hom _ _ M2 τ y hτ

/-- **(i) at the level of `BPFAt`**: on an atlas, at a `ℂ`-point `w` over `c`, `BPFAt` holds iff
every point of the fibre of the family carries a non-vanishing global section. -/
theorem bpfAt_iff_fibre [Stacks.Ample.IsInvertibleModule X.left L] {b : Fin n → Γ(L, ⊤)} {d : ℕ}
    (A : PicardAtlas X L n b d) (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ A.W) (hws : w ≫ A.s = 𝟙 _)
    (hw : w ≫ A.p = evalPt c) :
    BPFAt X L n A.p A.𝒜 c w ↔
      ∀ x : ↥(pullback (pullback.snd (univQ b) A.p) w),
        ∃ τ : Γ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p) w)).obj A.𝒜, ⊤),
          x ∈ Stacks.Ample.nonvanishingLocus
            ((Scheme.Modules.pullback
              (pullback.fst (pullback.snd (univQ b) A.p) w)).obj A.𝒜) τ := by
  constructor
  · rintro ⟨i1, i2, i3, i4, D, hF, hD⟩
    exact (isBasePointFree_iff_fibre A.p A.𝒜 c w hw D hF).1 hD
  · intro h
    obtain ⟨-, i1, i2, i3, i4, D, -, hF⟩ := A.fibre c w hws hw
    exact ⟨i1, i2, i3, i4, D, hF, (isBasePointFree_iff_fibre A.p A.𝒜 c w hw D hF).2 h⟩

end Sard
end AbelianPetri


section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

namespace ClosedCut

/-- A `ℂ`-point of `Spec A` through `φ` is the prime `ker φ`. -/
theorem spec_map_base_eq {A : Type} [CommRing A] (φ : A →+* ℂ) (x : Spec (.of ℂ)) :
    (Spec.map (CommRingCat.ofHom φ)).base x = (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ :
      PrimeSpectrum A) := by
  have : x.asIdeal.IsPrime := x.isPrime
  have hx : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  apply PrimeSpectrum.ext
  change Ideal.comap φ x.asIdeal = RingHom.ker φ
  rw [hx]
  rfl

/-- **Open by a closed cut**: if `Pr ↔ off Z` on the `Good` points, the chart data is
`⋃ₖ D(g_k)` (with `I_k = ⊥`) for generators `g_k` of the ideal of `U⁻¹ Z`. -/
theorem chartForm_of_closedCut {W : Scheme.{0}} {A : Type} [CommRing A] [IsNoetherianRing A]
    (U : Spec (.of A) ⟶ W) (Good Pr : (Spec (.of ℂ) ⟶ W) → Prop) (Z : Set W) (hZ : IsClosed Z)
    (h : ∀ w, Good w → (Pr w ↔ ∀ x, w.base x ∉ Z)) :
    ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A) (g : κ → A),
      ∀ φ : A →+* ℂ, Good (Spec.map (CommRingCat.ofHom φ) ≫ U) →
        (Pr (Spec.map (CommRingCat.ofHom φ) ≫ U) ↔ ∃ k, (∀ y ∈ I k, φ y = 0) ∧ φ (g k) ≠ 0) := by
  classical
  have hZ' : IsClosed ((U.base : Spec (.of A) → W) ⁻¹' Z) := hZ.preimage U.continuous
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    ((U.base : Spec (.of A) → W) ⁻¹' Z : Set (PrimeSpectrum A))).1 hZ'
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  refine ⟨s, inferInstance, fun _ => ⊥, fun k => k.1, fun φ hG => ?_⟩
  rw [h _ hG]
  have key : ∀ x : Spec (.of ℂ), (Spec.map (CommRingCat.ofHom φ) ≫ U).base x ∈ Z ↔
      J ≤ RingHom.ker φ := by
    intro x
    rw [Scheme.Hom.comp_base, TopCat.comp_app, spec_map_base_eq]
    change (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈
      ((U.base : Spec (.of A) → W) ⁻¹' Z : Set (PrimeSpectrum A)) ↔ _
    rw [hJ, PrimeSpectrum.mem_zeroLocus]
    rfl
  have hle : J ≤ RingHom.ker φ ↔ ∀ k : s, φ k.1 = 0 := by
    rw [← hs, Ideal.span_le]
    exact ⟨fun H k => H k.2, fun H y hy => H ⟨y, hy⟩⟩
  obtain ⟨x0⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  constructor
  · intro H
    have h1 := H x0
    rw [key, hle] at h1
    push Not at h1
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, fun y hy => by rw [Submodule.mem_bot] at hy; rw [hy, map_zero], hk⟩
  · rintro ⟨k, -, hk⟩ x hx
    rw [key, hle] at hx
    exact hk (hx k)

/-- **Closed by a closed cut**: if `Pr ↔ on Z` on the `Good` points, the chart data is
`V(J) ∩ D(1)` for the ideal `J` of `U⁻¹ Z`. -/
theorem chartForm_of_closedCut' {W : Scheme.{0}} {A : Type} [CommRing A]
    (U : Spec (.of A) ⟶ W) (Good Pr : (Spec (.of ℂ) ⟶ W) → Prop) (Z : Set W) (hZ : IsClosed Z)
    (h : ∀ w, Good w → (Pr w ↔ ∃ x, w.base x ∈ Z)) :
    ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A) (g : κ → A),
      ∀ φ : A →+* ℂ, Good (Spec.map (CommRingCat.ofHom φ) ≫ U) →
        (Pr (Spec.map (CommRingCat.ofHom φ) ≫ U) ↔ ∃ k, (∀ y ∈ I k, φ y = 0) ∧ φ (g k) ≠ 0) := by
  classical
  have hZ' : IsClosed ((U.base : Spec (.of A) → W) ⁻¹' Z) := hZ.preimage U.continuous
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    ((U.base : Spec (.of A) → W) ⁻¹' Z : Set (PrimeSpectrum A))).1 hZ'
  refine ⟨Unit, inferInstance, fun _ => J, fun _ => 1, fun φ hG => ?_⟩
  rw [h _ hG]
  have key : ∀ x : Spec (.of ℂ), (Spec.map (CommRingCat.ofHom φ) ≫ U).base x ∈ Z ↔
      J ≤ RingHom.ker φ := by
    intro x
    rw [Scheme.Hom.comp_base, TopCat.comp_app, spec_map_base_eq]
    change (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈
      ((U.base : Spec (.of A) → W) ⁻¹' Z : Set (PrimeSpectrum A)) ↔ _
    rw [hJ, PrimeSpectrum.mem_zeroLocus]
    rfl
  obtain ⟨x0⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  constructor
  · rintro ⟨x, hx⟩
    rw [key] at hx
    exact ⟨(), fun y hy => hx hy, by rw [map_one]; exact one_ne_zero⟩
  · rintro ⟨_, hk, _⟩
    exact ⟨x0, (key x0).2 fun y hy => hk y hy⟩

/-- Every affine open of a scheme locally of finite type over `ℂ` has a noetherian ring. -/
theorem isNoetherianRing_of_openImmersion {W : Scheme.{0}} (s : W ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType s] {A : Type} [CommRing A] (U : Spec (.of A) ⟶ W) [IsOpenImmersion U] :
    IsNoetherianRing A := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsLocallyNoetherian (Spec (.of A)) := isLocallyNoetherian_of_isOpenImmersion U
  exact isLocallyNoetherian_Spec.1 this

end ClosedCut

open ClosedCut

/-! ### `BPFOpenOnStratum` -/

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- **The base-point-free points of the stratum are those off a closed set** (named, true): on the
reduced stratum `h⁰ = r + 1`, `π_* 𝒜` is locally free and commutes with base change, the
non-surjectivity locus of `π^* π_* 𝒜 → 𝒜` is the support of a coherent cokernel, closed, and its
image under the proper projection is closed; `Z` is its closure in `W`. -/
def BPFClosedCut : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (r d : ℕ) (A : PicardAtlas X L n b d),
    ∃ Z : Set A.W, IsClosed Z ∧ ∀ w : Spec (.of ℂ) ⟶ A.W, w ≫ A.s = 𝟙 _ →
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd (univQ b) A.p) w)
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p) w)).obj A.𝒜) 0) =
        r + 1 →
      ((∃ c, w ≫ A.p = evalPt c ∧ BPFAt X L n A.p A.𝒜 c w) ↔ ∀ x, w.base x ∉ Z)

/-- **`BPFOpenOnStratum` from the closed cut** (proved; every affine open, no patching). -/
theorem bpfOpenOnStratum_of (hZ : BPFClosedCut X L n) : BPFOpenOnStratum X L n := by
  intro b r d A A' _ U _
  obtain ⟨Z, hZc, hZ⟩ := hZ b r d A
  have := A.ft
  have := isNoetherianRing_of_openImmersion A.s U
  obtain ⟨κ, hκ, I, g, hiff⟩ := chartForm_of_closedCut U
    (fun w => w ≫ A.s = 𝟙 _ ∧
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd (univQ b) A.p) w)
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p) w)).obj A.𝒜) 0) =
        r + 1)
    (fun w => ∃ c, w ≫ A.p = evalPt c ∧ BPFAt X L n A.p A.𝒜 c w) Z hZc
    (fun w hw => hZ w hw.1 hw.2)
  exact ⟨κ, hκ, I, g, fun φ h1 h2 => hiff φ ⟨by rw [Category.assoc]; exact h1, h2⟩⟩

end Sard

/-- The closed cuts, on every setting (named, true). -/
def OpenBPFClosedCut : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.BPFClosedCut X L n

theorem openBPFOpenOnStratum_of (h : OpenBPFClosedCut) : OpenBPFOpenOnStratum :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.bpfOpenOnStratum_of (h X hdim L hamp n hn hh0 hNS)

end AbelianPetri
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Matrix

namespace AbelianPetri
namespace Sard
namespace FreeModel

universe u v

/-- The columns off `σ`, enumerated. -/
theorem exists_compl_enum {a k : ℕ} (σ : Fin k → Fin a) (hσ : Function.Injective σ) :
    ∃ τ : Fin (a - k) → Fin a, (∀ j l, τ j ≠ σ l) ∧
      Function.Bijective (Sum.elim σ τ : Fin k ⊕ Fin (a - k) → Fin a) := by
  classical
  have hcard : Fintype.card {c : Fin a // c ∉ Set.range σ} = a - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective hσ,
      Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hcard
  let τ : Fin (a - k) → Fin a := fun j => (e.symm j).1
  have hτσ : ∀ j l, τ j ≠ σ l := fun j l h => (e.symm j).2 ⟨l, h.symm⟩
  refine ⟨τ, hτσ, ⟨?_, ?_⟩⟩
  · rintro (l | j) (l' | j') h
    · exact congrArg Sum.inl (hσ h)
    · exact absurd h.symm (hτσ j' l)
    · exact absurd h (hτσ j l')
    · simp only [Sum.elim_inr] at h
      have : e.symm j = e.symm j' := Subtype.ext h
      exact congrArg Sum.inr (e.symm.injective this)
  · intro c
    by_cases hc : c ∈ Set.range σ
    · obtain ⟨l, rfl⟩ := hc
      exact ⟨Sum.inl l, rfl⟩
    · refine ⟨Sum.inr (e ⟨c, hc⟩), ?_⟩
      simp [τ]

theorem sum_split {N : Type*} [AddCommMonoid N] {a k : ℕ} (σ : Fin k → Fin a)
    (τ : Fin (a - k) → Fin a) (hbij : Function.Bijective (Sum.elim σ τ)) (f : Fin a → N) :
    ∑ c, f c = ∑ l, f (σ l) + ∑ j, f (τ j) := by
  rw [← Fintype.sum_equiv (Equiv.ofBijective _ hbij) (f ∘ Equiv.ofBijective _ hbij) f
    (fun _ => rfl), Fintype.sum_sum_type]
  rfl

/-- The bordered-minor identity: with `M = D[ρ, σ]` invertible and every `(k+1)`-minor zero,
`D i c = ∑ₗ D i (σ l) (M⁻¹ D[ρ, c]) l` for every row `i` and column `c`. -/
theorem schur_eq {R : Type u} [CommRing R] {a β k : ℕ} (D : Matrix (Fin β) (Fin a) R)
    (ρ : Fin k → Fin β) (σ : Fin k → Fin a) (hM : IsUnit (D.submatrix ρ σ).det)
    (hz : ∀ (f : Fin (k + 1) → Fin β) (g : Fin (k + 1) → Fin a), (D.submatrix f g).det = 0)
    (i : Fin β) (c : Fin a) :
    D i c = ∑ l, D i (σ l) * ((D.submatrix ρ σ)⁻¹ *ᵥ fun l' => D (ρ l') c) l := by
  set M := D.submatrix ρ σ
  let : Invertible M := M.invertibleOfIsUnitDet hM
  let Ncol : Matrix (Fin k) (Fin 1) R := fun l _ => D (ρ l) c
  let P : Matrix (Fin 1) (Fin k) R := fun _ l => D i (σ l)
  let Q : Matrix (Fin 1) (Fin 1) R := fun _ _ => D i c
  have hblk : fromBlocks M Ncol P Q =
      D.submatrix (Sum.elim ρ fun _ => i) (Sum.elim σ fun _ => c) := by
    ext (l | l) (l' | l') <;> rfl
  let e : Fin (k + 1) ≃ Fin k ⊕ Fin 1 := finSumFinEquiv.symm
  have hdet : (fromBlocks M Ncol P Q).det = 0 := by
    rw [hblk, ← det_submatrix_equiv_self e, submatrix_submatrix]
    exact hz _ _
  rw [det_fromBlocks₁₁, Matrix.det_unique (Q - P * ⅟M * Ncol)] at hdet
  have hs := hM.mul_right_eq_zero.1 hdet
  rw [Matrix.sub_apply, sub_eq_zero] at hs
  rw [show (default : Fin 1) = 0 from rfl] at hs
  change D i c = _ at hs
  rw [hs, invOf_eq_nonsing_inv, Matrix.mul_assoc, mul_apply]
  rfl

/-- **The kernel of a matrix of locally constant rank is free, compatibly with base change.**
If a `k × k` minor `D[ρ, σ]` is a unit and every `(k+1)`-minor vanishes, there are vectors
`v_j ∈ R^a` (`j < a - k`) and columns `τ j` such that, for every ring map `φ : R → B`, the
`φ ∘ v_j` lie in `ker (D ⊗ B)`, have coordinates `δ_{j j'}` at `τ j'`, and every `w` in the
kernel is `∑ⱼ w (τ j) • φ ∘ v_j`: a basis of `ker (D ⊗ B)` natural in `B`. -/
theorem kernel_free {R : Type u} [CommRing R] {a β k : ℕ} (D : Matrix (Fin β) (Fin a) R)
    (ρ : Fin k → Fin β) (σ : Fin k → Fin a) (hσ : Function.Injective σ)
    (hM : IsUnit (D.submatrix ρ σ).det)
    (hz : ∀ (f : Fin (k + 1) → Fin β) (g : Fin (k + 1) → Fin a), (D.submatrix f g).det = 0) :
    ∃ (τ : Fin (a - k) → Fin a) (vv : Fin (a - k) → Fin a → R),
      ∀ {B : Type v} [CommRing B] (φ : R →+* B),
        (∀ j, D.map φ *ᵥ (φ ∘ vv j) = 0) ∧
        (∀ j j', φ (vv j (τ j')) = if j = j' then 1 else 0) ∧
        ∀ w : Fin a → B, D.map φ *ᵥ w = 0 → w = ∑ j, w (τ j) • (φ ∘ vv j) := by
  classical
  obtain ⟨τ, hτσ, hbij⟩ := exists_compl_enum σ hσ
  set M := D.submatrix ρ σ
  let x : Fin (a - k) → Fin k → R := fun j => M⁻¹ *ᵥ fun l' => D (ρ l') (τ j)
  let vv : Fin (a - k) → Fin a → R := fun j c =>
    (if c = τ j then 1 else 0) - ∑ l, if c = σ l then x j l else 0
  have hvτ : ∀ j j', vv j (τ j') = if j = j' then 1 else 0 := by
    intro j j'
    simp only [vv]
    rw [Finset.sum_eq_zero fun l _ => ite_eq_right (hτσ j' l), sub_zero]
    by_cases h : j = j'
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro h'
      exact h (hbij.1 (show Sum.elim σ τ (Sum.inr j) = Sum.elim σ τ (Sum.inr j') from h'.symm)
        |> Sum.inr_injective)
  have hvσ : ∀ j l, vv j (σ l) = - x j l := by
    intro j l
    simp only [vv]
    rw [ite_eq_right (fun h => hτσ j l h.symm), zero_sub]
    congr 1
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      rw [ite_eq_right]
      intro h
      exact hl' (hσ h).symm
    · simp
  have hker : ∀ j, D *ᵥ vv j = 0 := by
    intro j
    funext i
    rw [Pi.zero_apply, mulVec, dotProduct, sum_split σ τ hbij]
    simp_rw [hvσ, hvτ]
    rw [Finset.sum_eq_single j (fun j' _ h => by rw [ite_eq_right (Ne.symm h), mul_zero])
      (by simp)]
    rw [ite_eq_left rfl, mul_one, schur_eq D ρ σ hM hz i (τ j)]
    simp only [mul_neg, Finset.sum_neg_distrib]
    abel
  refine ⟨τ, vv, fun {B} _ φ => ⟨fun j => ?_, fun j j' => ?_, fun w hw => ?_⟩⟩
  · funext i
    rw [← RingHom.map_mulVec, hker j, Pi.zero_apply, map_zero, Pi.zero_apply]
  · rw [hvτ]; split_ifs <;> simp
  · set u : Fin a → B := w - ∑ j, w (τ j) • (φ ∘ vv j) with hu
    have huτ : ∀ j', u (τ j') = 0 := by
      intro j'
      rw [hu, Pi.sub_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hvτ]
      rw [Finset.sum_eq_single j' (fun j _ h => by rw [ite_eq_right h, map_zero, mul_zero])
        (by simp), ite_eq_left rfl, map_one, mul_one, sub_self]
    have hDu : D.map φ *ᵥ u = 0 := by
      have h1 : ∀ j, D.map φ *ᵥ (w (τ j) • (φ ∘ vv j)) = 0 := by
        intro j
        have h2 : D.map φ *ᵥ (φ ∘ vv j) = 0 := by
          funext i
          rw [← RingHom.map_mulVec, hker j, Pi.zero_apply, map_zero, Pi.zero_apply]
        rw [mulVec_smul, h2, smul_zero]
      rw [hu, mulVec_sub, hw, mulVec_sum, Finset.sum_eq_zero fun j _ => h1 j, sub_zero]
    have hMu : (M.map φ) *ᵥ (u ∘ σ) = 0 := by
      funext l'
      have h := congrFun hDu (ρ l')
      rw [Pi.zero_apply, mulVec, dotProduct, sum_split σ τ hbij] at h
      simp only [huτ, mul_zero, Finset.sum_const_zero, add_zero] at h
      rw [Pi.zero_apply, ← h]
      rfl
    have hMφ : IsUnit (M.map φ).det := by
      have e : (M.map φ).det = φ M.det := (RingHom.map_det φ M).symm
      rw [e]; exact hM.map φ
    have huσ : u ∘ σ = 0 := by
      have := congrArg (fun y => (M.map φ)⁻¹ *ᵥ y) hMu
      simp only [mulVec_mulVec, nonsing_inv_mul _ hMφ, one_mulVec, mulVec_zero] at this
      exact this
    have hu0 : u = 0 := by
      funext c
      obtain ⟨y, rfl⟩ := hbij.2 c
      rcases y with l | j
      · exact congrFun huσ l
      · exact huτ j
    exact sub_eq_zero.1 hu0


/-- **The natural kernel model of `H⁰`, one family** (Stacks' `exists_away_kernelModel` on an affine
open of `S`): for every prime `y` of the chart there are `g ∉ y` and a matrix `D` with
`Γ(F_{X'}) ≃ ker (D ⊗ B)` for every `φ : A → B` inverting `g` and every cartesian square over
the chart, naturally in `B`. -/
theorem kernelModel_at {S P : Scheme.{0}} (q : P ⟶ S) [IsProper q] [Flat q] (F : P.Modules)
    [Stacks.Ample.IsInvertibleModule P F] {A : Type} [CommRing A] [IsNoetherianRing A]
    (U : Spec (.of A) ⟶ S) (y : Spec (.of A)) :
    ∃ (g : A) (_ : g ∉ y.asIdeal) (r β : ℕ) (D : Matrix (Fin β) (Fin r) A)
      (Φ : ∀ {B : Type} [CommRing B] (φ : A →+* B) (_ : IsUnit (φ g)) {X' : Scheme.{0}}
          {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
          (_ : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ))),
          letI := Stacks.Cech.sectionsModule f'
            ((Scheme.Modules.pullback g').obj
              ((Scheme.Modules.pullback (pullback.fst q U)).obj F)) ⊤
          LinearMap.ker (Matrix.mulVecLin (D.map φ)) ≃ₗ[B]
            Γ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F),
              ⊤)),
      ∀ {B B' : Type} [CommRing B] [CommRing B'] (φ : A →+* B) (ψ : B →+* B')
        (hg : IsUnit (φ g)) {X' X'' : Scheme.{0}} {f' : X' ⟶ Spec (.of B)}
        {f'' : X'' ⟶ Spec (.of B')} {g' : X' ⟶ pullback q U} {g'' : X'' ⟶ X'}
        (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
        (hsq' : IsPullback g'' f'' f' (Spec.map (CommRingCat.ofHom ψ)))
        (v : LinearMap.ker (Matrix.mulVecLin (D.map φ))),
        ((Scheme.Modules.pullbackComp g'' g').hom.app
            ((Scheme.Modules.pullback (pullback.fst q U)).obj F)).app ⊤
            (AlgebraicGeometry.pullbackSectionHom g''
              ((Scheme.Modules.pullback g').obj
                ((Scheme.Modules.pullback (pullback.fst q U)).obj F))
              ⊤ ⊤ (by simp) (Φ φ hg hsq v)) =
          Φ (ψ.comp φ) (hg.map ψ)
            (Stacks.Cech.isPullback_comp_specMap φ ψ (pullback.snd q U) f' f'' g' g'' hsq hsq')
            ⟨ψ ∘ (v : Fin r → B), by
              have hv := v.2
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
              funext i
              have h := RingHom.map_mulVec ψ (D.map φ) (v : Fin r → B) i
              rw [hv, Pi.zero_apply, map_zero, Matrix.map_map] at h
              exact h.symm⟩ := by
  let f : pullback q U ⟶ Spec (.of A) := pullback.snd q U
  let F0 := (Scheme.Modules.pullback (pullback.fst q U)).obj F
  have hP : IsProper f := inferInstance
  have : LocallyOfFiniteType f := hP.toLocallyOfFiniteType
  have : IsLocallyNoetherian (pullback q U) := LocallyOfFiniteType.isLocallyNoetherian f
  have := isFiniteLocallyFreeOfRank_pullback (pullback.fst q U) F 1
  have : F0.IsCoherent := isCoherent_of_isFiniteLocallyFreeOfRank F0 1
  have : F0.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F0).1
  have : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F0 :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F0 1
  have hflat := VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f F0
  have := y.isPrime
  obtain ⟨g, hg, r, β, D, -, Φ, hnat⟩ :=
    Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel f F0 hflat
      y.asIdeal
  exact ⟨g, hg, r, β, D, Φ, hnat⟩


/-! ### The basis, on a piece of the stratum -/

/-- The basis of `ker (D ⊗ B)` given by `kernel_free`. -/
noncomputable def kerBasis {B : Type*} [CommRing B] {a β m : ℕ} (D : Matrix (Fin β) (Fin a) B)
    (τ : Fin m → Fin a) (e : Fin m → Fin a → B) (hker : ∀ j, D *ᵥ e j = 0)
    (hτ : ∀ j j', e j (τ j') = if j = j' then 1 else 0)
    (hspan : ∀ w : Fin a → B, D *ᵥ w = 0 → w = ∑ j, w (τ j) • e j) :
    Module.Basis (Fin m) B (LinearMap.ker D.mulVecLin) :=
  Module.Basis.mk
    (v := fun j => ⟨e j, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hker j⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc j'
      have h := congrArg (fun w : LinearMap.ker D.mulVecLin => (w : Fin a → B) (τ j')) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hτ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Submodule.coe_zero, Pi.zero_apply] at h
      exact h)
    (by
      rintro ⟨w, hw⟩ -
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
      refine (Submodule.mem_span_range_iff_exists_fun B).2 ⟨fun j => w (τ j), Subtype.ext ?_⟩
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact (hspan w hw).symm)

theorem kerBasis_apply {B : Type*} [CommRing B] {a β m : ℕ} (D : Matrix (Fin β) (Fin a) B)
    (τ : Fin m → Fin a) (e : Fin m → Fin a → B) (hker) (hτ) (hspan) (j : Fin m) :
    (kerBasis D τ e hker hτ hspan j : Fin a → B) = e j := by
  simp [kerBasis]

open Realize in
/-- **The kernel is free on a piece of the stratum.** On the piece
`V(I_{k+1}(D)) ∩ D(g · det D[ρ,σ])` (reduced, `Realize.pieceRing`), the matrix has a unit
`k`-minor and no nonzero `(k+1)`-minor, so `kernel_free` applies: vectors `vv j` over the piece
whose images under every `ψ : piece → B` form a basis of `ker (D ⊗ B)` (`kerBasis`). Also `g` is
a unit on the piece, as the kernel model needs. -/
theorem piece_kernel_free {A : Type} [CommRing A] {a β k : ℕ} (D : Matrix (Fin β) (Fin a) A)
    (g : A) (ρ : Fin k → Fin β) (σ : Fin k → Fin a) (hσ : Function.Injective σ) :
    let h := g * (D.submatrix ρ σ).det
    IsUnit (pieceMap (minorIdeal D (k + 1)) h g) ∧
    ∃ (τ : Fin (a - k) → Fin a) (vv : Fin (a - k) → Fin a → pieceRing (minorIdeal D (k + 1)) h),
      ∀ {B : Type} [CommRing B] (ψ : pieceRing (minorIdeal D (k + 1)) h →+* B),
        (∀ j, (D.map (ψ.comp (pieceMap (minorIdeal D (k + 1)) h))) *ᵥ (ψ ∘ vv j) = 0) ∧
        (∀ j j', ψ (vv j (τ j')) = if j = j' then 1 else 0) ∧
        ∀ w : Fin a → B, (D.map (ψ.comp (pieceMap (minorIdeal D (k + 1)) h))) *ᵥ w = 0 →
          w = ∑ j, w (τ j) • (ψ ∘ vv j) := by
  intro h
  set I := minorIdeal D (k + 1)
  have hu : IsUnit (pieceMap I h h) := by
    have hu0 : IsUnit (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I h))
        (Ideal.Quotient.mk I h)) := IsLocalization.Away.algebraMap_isUnit _
    exact hu0.map (Ideal.Quotient.mk _)
  have hmul : pieceMap I h h = pieceMap I h g * pieceMap I h (D.submatrix ρ σ).det := map_mul _ _ _
  rw [hmul] at hu
  refine ⟨isUnit_of_mul_isUnit_left hu, ?_⟩
  have hdet : IsUnit ((D.map (pieceMap I h)).submatrix ρ σ).det := by
    have e : ((D.map (pieceMap I h)).submatrix ρ σ).det = pieceMap I h (D.submatrix ρ σ).det :=
      (RingHom.map_det (pieceMap I h) (D.submatrix ρ σ)).symm
    rw [e]; exact isUnit_of_mul_isUnit_right hu
  have hz : ∀ (f : Fin (k + 1) → Fin β) (g' : Fin (k + 1) → Fin a),
      ((D.map (pieceMap I h)).submatrix f g').det = 0 := by
    intro f g'
    have e : ((D.map (pieceMap I h)).submatrix f g').det = pieceMap I h (D.submatrix f g').det :=
      (RingHom.map_det (pieceMap I h) (D.submatrix f g')).symm
    rw [e]
    have hm : (D.submatrix f g').det ∈ I := Ideal.subset_span ⟨f, g', rfl⟩
    simp [pieceMap, Ideal.Quotient.eq_zero_iff_mem.2 hm]
  obtain ⟨τ, vv, H⟩ := kernel_free (D.map (pieceMap I h)) ρ σ hσ hdet hz
  refine ⟨τ, vv, fun {B} _ ψ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H ψ
  rw [Matrix.map_map] at h1 h3
  exact ⟨h1, h2, h3⟩

/-- **An affine noetherian chart around every point** of a locally noetherian scheme. -/
theorem exists_chart {S : Scheme.{0}} [IsLocallyNoetherian S] (x : S) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (U : Spec (.of A) ⟶ S)
      (_ : IsOpenImmersion U) (y : Spec (.of A)), U.base y = x := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.Opens) from trivial)
  have : IsNoetherianRing Γ(S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hx : x ∈ Set.range hV.fromSpec.base := by rw [hV.range_fromSpec]; exact hxV
  obtain ⟨y, hy⟩ := hx
  exact ⟨Γ(S, V), inferInstance, inferInstance, hV.fromSpec, inferInstance, y, hy⟩

end FreeModel
end Sard
end AbelianPetri
end

/-! ## The closed cut, on a piece chart of the free model -/

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri
namespace Sard
namespace CutG

open FreeModel ClosedCut

theorem baseRingHom_top {A : CommRingCat.{0}} {Y : Scheme.{0}} (f : Y ⟶ Spec A) :
    Stacks.Cech.baseRingHom (A := A) f ⊤ = (Scheme.ΓSpecIso A).inv ≫ f.appTop := by
  simp only [Stacks.Cech.baseRingHom, Stacks.Cech.globalRingHom]
  first
  | (simp [Scheme.ΓSpecIso_inv]; done)
  | (simp; congr 1)

/-- `P ×_S Spec B` (along `Spec φ ≫ U`) is the base change of `P ×_S Spec A` along `Spec φ`. -/
theorem isPullback_lift {S P : Scheme.{0}} (q : P ⟶ S) {A B : Type} [CommRing A] [CommRing B]
    (U : Spec (.of A) ⟶ S) (φ : A →+* B) :
    IsPullback (pullback.lift (pullback.fst q (Spec.map (CommRingCat.ofHom φ) ≫ U))
        (pullback.snd q (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ Spec.map (CommRingCat.ofHom φ))
        (by rw [pullback.condition, Category.assoc]))
      (pullback.snd q (Spec.map (CommRingCat.ofHom φ) ≫ U)) (pullback.snd q U)
      (Spec.map (CommRingCat.ofHom φ)) :=
  IsPullback.of_right (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback _ _)
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q U)

/-- An isomorphism of sheaves of modules, on global sections, from the `sectionsModule`
structure to the `h⁰` structure. -/
noncomputable def sectionsEquivH0 {B : Type} [Field B] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of B))
    {M N : Y.Modules} (I : M ≅ N) :
    letI := Stacks.Cech.sectionsModule f M ⊤
    Γ(M, ⊤) ≃ₗ[B] (ModuleCat.restrictScalars
      (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop))).obj
        ((SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)).obj N) :=
  letI := Stacks.Cech.sectionsModule f M ⊤
  { toFun := fun s => I.hom.app ⊤ s
    invFun := fun s => I.inv.app ⊤ s
    left_inv := fun s => by
      change (I.hom.app ⊤ ≫ I.inv.app ⊤) s = s
      rw [← Scheme.Modules.Hom.comp_app, I.hom_inv_id]; rfl
    right_inv := fun s => by
      change (I.inv.app ⊤ ≫ I.hom.app ⊤) s = s
      rw [← Scheme.Modules.Hom.comp_app, I.inv_hom_id]; rfl
    map_add' := fun s t => map_add _ s t
    map_smul' := fun c s => by
      change I.hom.app ⊤ ((Stacks.Cech.baseRingHom f ⊤).hom c • s) =
        ((Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop).hom c • I.hom.app ⊤ s
      rw [Scheme.Modules.Hom.app_smul, baseRingHom_top] }

/-- Non-vanishing everywhere on the fibre of `q` at the `ℂ`-point `w`. -/
def FibreNV {S P : Scheme.{0}} (q : P ⟶ S) (F : P.Modules) (w : Spec (.of ℂ) ⟶ S) : Prop :=
  ∀ x : ↥(pullback q w), ∃ τ : Γ((Scheme.Modules.pullback (pullback.fst q w)).obj F, ⊤),
    x ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback (pullback.fst q w)).obj F) τ

theorem not_mem_nonvanishingLocus_zero {Y : Scheme.{0}} (M : Y.Modules) (x : Y) :
    x ∉ Stacks.Ample.nonvanishingLocus M 0 := by
  rw [Stacks.Ample.mem_nonvanishingLocus_iff, map_zero, not_not]
  exact Submodule.zero_mem _

theorem exists_mem_nonvanishingLocus_of_sum {Y : Scheme.{0}} (M : Y.Modules) {ι : Type*}
    (s : Finset ι) (c : ι → Γ(Y, ⊤)) (t : ι → Γ(M, ⊤)) (x : Y)
    (hx : x ∈ Stacks.Ample.nonvanishingLocus M (∑ i ∈ s, c i • t i)) :
    ∃ i ∈ s, x ∈ Stacks.Ample.nonvanishingLocus M (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty] at hx; exact absurd hx (not_mem_nonvanishingLocus_zero M x)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at hx
    rcases Stacks.Ample.nonvanishingLocus_add_subset M _ _ hx with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, Stacks.Ample.nonvanishingLocus_smul_subset M _ _ h⟩
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h'⟩

/-- `Spec` of the piece map is an embedding (quotient, localization, quotient). -/
theorem isEmbedding_pieceMap {A : Type} [CommRing A] (I : Ideal A) (g : A) :
    Topology.IsEmbedding (Spec.map (CommRingCat.ofHom (Realize.pieceMap I g))) := by
  have h1 := PrimeSpectrum.isEmbedding_comap_of_surjective _ (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have h2 : Topology.IsEmbedding (PrimeSpectrum.comap
      (algebraMap (A ⧸ I) (Localization.Away (Ideal.Quotient.mk I g)))) :=
    ⟨PrimeSpectrum.localization_comap_isInducing _ (Submonoid.powers (Ideal.Quotient.mk I g)),
      PrimeSpectrum.localization_comap_injective _ (Submonoid.powers (Ideal.Quotient.mk I g))⟩
  have h3 := PrimeSpectrum.isEmbedding_comap_of_surjective _
    (Ideal.Quotient.mk (nilradical (Localization.Away (Ideal.Quotient.mk I g))))
    Ideal.Quotient.mk_surjective
  exact h1.comp (h2.comp h3)

/-- **(ii)+(iii): non-vanishing on the fibre is open on the `h⁰ = r + 1` locus.** For a proper
flat family with an invertible module over a locally noetherian base, a `ℂ`-point `w` with
`h⁰ = r + 1` at which every fibre point carries a non-vanishing section has an open
neighbourhood on which every `ℂ`-point with `h⁰ = r + 1` has the same property. On a piece
chart of the free model the frames `e_j` are sections over the piece; the locus where all of
them vanish is closed, its image under the proper projection is closed, and a point of the
piece lies off that image iff its fibre has the property (the frames span the fibre `H⁰`). -/
theorem fibreNV_locally_open {S P : Scheme.{0}} [IsLocallyNoetherian S] (q : P ⟶ S) [IsProper q]
    [Flat q] (F : P.Modules) [Stacks.Ample.IsInvertibleModule P F] (r : ℕ)
    (w : Spec (.of ℂ) ⟶ S)
    (hst : Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q w)
      ((Scheme.Modules.pullback (pullback.fst q w)).obj F) 0) = r + 1)
    (hP : FibreNV q F w) :
    ∃ V : Set S, IsOpen V ∧ (∀ x, w x ∈ V) ∧ ∀ w' : Spec (.of ℂ) ⟶ S,
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q w')
        ((Scheme.Modules.pullback (pullback.fst q w')).obj F) 0) = r + 1 →
      (∃ x, w' x ∈ V) → FibreNV q F w' := by
  obtain ⟨pt⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  obtain ⟨A', _, _, U, _, y, hy⟩ := exists_chart (w pt)
  obtain ⟨g, hg, a, β, D, Φ, hnat⟩ := kernelModel_at q F U y
  have hfac : ∀ w' : Spec (.of ℂ) ⟶ S, (∃ x, w' x ∈ Set.range U) →
      ∃ φ : A' →+* ℂ, Spec.map (CommRingCat.ofHom φ) ≫ U = w' := by
    rintro w' ⟨x, hx⟩
    have hr : Set.range w' ⊆ Set.range U := by
      rintro _ ⟨x', rfl⟩; rwa [Subsingleton.elim x' x]
    refine ⟨(Spec.preimage (IsOpenImmersion.lift U w' hr)).hom, ?_⟩
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]
  -- `h⁰` is the dimension of the kernel
  have hrank : ∀ φ : A' →+* ℂ, IsUnit (φ g) →
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (D.map φ))) =
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q (Spec.map (CommRingCat.ofHom φ) ≫ U))
        ((Scheme.Modules.pullback (pullback.fst q (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj F)
          0) := by
    intro φ hu
    let g1 := pullback.lift (pullback.fst q (Spec.map (CommRingCat.ofHom φ) ≫ U))
        (pullback.snd q (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ Spec.map (CommRingCat.ofHom φ))
        (by rw [pullback.condition, Category.assoc])
    have S1 : IsPullback g1 _ _ _ := isPullback_lift q U φ
    let := Stacks.Cech.sectionsModule (pullback.snd q (Spec.map (CommRingCat.ofHom φ) ≫ U))
      ((Scheme.Modules.pullback g1).obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F)) ⊤
    have e1 := Φ φ hu S1
    let I : (Scheme.Modules.pullback g1).obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F)
        ≅ (Scheme.Modules.pullback (pullback.fst q (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj F :=
      (Scheme.Modules.pullbackComp g1 (pullback.fst q U)).app F ≪≫
        eqToIso (by rw [pullback.lift_fst])
    rw [e1.finrank_eq, (sectionsEquivH0 _ I).finrank_eq,
      (cohomologyOverFieldZeroIsoSections ℂ _ _).toLinearEquiv.finrank_eq]
  obtain ⟨φw, hφw⟩ := hfac w ⟨pt, by rw [← hy]; exact Set.mem_range_self y⟩
  subst hφw
  have hyw : y = ⟨RingHom.ker φw, RingHom.ker_isPrime φw⟩ :=
    U.isOpenEmbedding.injective (by rw [hy, Scheme.Hom.comp_apply, spec_map_base_eq])
  have hgw : φw g ≠ 0 := fun h0 => hg (by rw [hyw]; exact h0)
  have hrw := (hrank φw hgw.isUnit).trans hst
  obtain ⟨hI, y0, hy0, hy0ne⟩ := (BNCutA.finrank_ker_eq_iff D φw r).1 hrw
  have hra : r + 1 ≤ a := by
    have hle := Submodule.finrank_le (LinearMap.ker (Matrix.mulVecLin (D.map φw)))
    rw [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨k, hk⟩ : ∃ k, k = a - (r + 1) := ⟨_, rfl⟩
  rw [← hk] at hy0
  have hk1 : a - r = k + 1 := by omega
  obtain ⟨ρ, σ, hdet⟩ : ∃ (ρ : Fin k → Fin β) (σ : Fin k → Fin a),
      φw (D.submatrix ρ σ).det ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hy0ne
    have hle : minorIdeal D k ≤ RingHom.ker φw :=
      Ideal.span_le.2 (by rintro _ ⟨f, g', rfl⟩; exact RingHom.mem_ker.2 (hcon f g'))
    exact hle hy0
  have hσ : Function.Injective σ := by
    intro i j hij
    by_contra hne
    exact hdet (by
      rw [Matrix.det_zero_of_column_eq hne (fun l => by simp [Matrix.submatrix_apply, hij])]
      exact map_zero φw)
  obtain ⟨hπg, τ, vv, hvv⟩ := piece_kernel_free D g ρ σ hσ
  let I := minorIdeal D (k + 1)
  let h := g * (D.submatrix ρ σ).det
  let π := Realize.pieceMap I h
  have hIw : ∀ z ∈ I, φw z = 0 := fun z hz => hI z (by rw [hk1]; exact hz)
  -- the piece chart
  let fR := pullback.snd q (Spec.map (CommRingCat.ofHom π) ≫ U)
  let gR := pullback.lift (pullback.fst q (Spec.map (CommRingCat.ofHom π) ≫ U))
    (fR ≫ Spec.map (CommRingCat.ofHom π)) (by rw [pullback.condition, Category.assoc])
  have SR : IsPullback gR fR (pullback.snd q U) (Spec.map (CommRingCat.ofHom π)) :=
    isPullback_lift q U π
  have : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback (pullback.fst q U)).obj F) :=
    isInvertible_pullbackObj _ _
  let N := (Scheme.Modules.pullback gR).obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F)
  have : Stacks.Ample.IsInvertibleModule _ N := isInvertible_pullbackObj _ _
  have hmem : ∀ j, vv j ∈ LinearMap.ker (Matrix.mulVecLin (D.map π)) := fun j => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact (hvv (RingHom.id _)).1 j
  let e : Fin (a - k) → Γ(N, ⊤) := fun j => Φ π hπg SR ⟨vv j, hmem j⟩
  let Bd : Set ↥(pullback q (Spec.map (CommRingCat.ofHom π) ≫ U)) :=
    ⋂ j, (Stacks.Ample.nonvanishingLocus N (e j))ᶜ
  have hBd : IsClosed Bd := isClosed_iInter fun j =>
    (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus _ N (e j)).isClosed_compl
  have hIm : IsClosed (fR '' Bd) := fR.isClosedMap _ hBd
  -- the characterisation at every `ℂ`-point of the piece
  have key : ∀ ψ : Realize.pieceRing I h →+* ℂ,
      FibreNV q F (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom π) ≫ U) ↔
        ∀ x, (Spec.map (CommRingCat.ofHom ψ)) x ∉ fR '' Bd := by
    intro ψ
    let t := Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom π) ≫ U
    let g2 := pullback.lift (pullback.fst q t)
      (pullback.snd q t ≫ Spec.map (CommRingCat.ofHom ψ))
      (by rw [pullback.condition, Category.assoc])
    have S2 : IsPullback g2 (pullback.snd q t) fR (Spec.map (CommRingCat.ofHom ψ)) :=
      isPullback_lift q (Spec.map (CommRingCat.ofHom π) ≫ U) ψ
    have hcomp : (g2 ≫ gR) ≫ pullback.fst q U = pullback.fst q t := by
      simp only [Category.assoc, gR, g2, pullback.lift_fst]
    constructor
    · rintro hF x ⟨z, hzB, hzx⟩
      obtain ⟨z0, hz0f, hz0s⟩ := Scheme.Pullback.exists_preimage_pullback z x hzx
      let x'' := S2.isoPullback.inv z0
      have hx'' : g2 x'' = z := by
        rw [← hz0f, ← S2.isoPullback_inv_fst, Scheme.Hom.comp_apply]
      obtain ⟨τ0, hτ0⟩ := hF x''
      let J : (Scheme.Modules.pullback (pullback.fst q t)).obj F ≅
          (Scheme.Modules.pullback (g2 ≫ gR)).obj
            ((Scheme.Modules.pullback (pullback.fst q U)).obj F) :=
        eqToIso (by rw [← hcomp]) ≪≫
          ((Scheme.Modules.pullbackComp (g2 ≫ gR) (pullback.fst q U)).app F).symm
      have h1 : x'' ∈ Stacks.Ample.nonvanishingLocus _ (J.hom.app ⊤ τ0) := by
        rw [Stacks.Ample.nonvanishingLocus_congr]; exact hτ0
      have Sc := Stacks.Cech.isPullback_comp_specMap π ψ (pullback.snd q U) fR
        (pullback.snd q t) gR g2 SR S2
      have hu : IsUnit ((ψ.comp π) g) := hπg.map ψ
      let := Stacks.Cech.sectionsModule (pullback.snd q t)
        ((Scheme.Modules.pullback (g2 ≫ gR)).obj
          ((Scheme.Modules.pullback (pullback.fst q U)).obj F)) ⊤
      let Φc := Φ (ψ.comp π) hu Sc
      have hmem' : ∀ j, (ψ ∘ vv j) ∈ LinearMap.ker (Matrix.mulVecLin (D.map (ψ.comp π))) :=
        fun j => by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact (hvv ψ).1 j
      let v := Φc.symm (J.hom.app ⊤ τ0)
      have hv : (v : Fin a → ℂ) = ∑ j, (v : Fin a → ℂ) (τ j) • (ψ ∘ vv j) :=
        (hvv ψ).2.2 v (by
          have := v.2
          rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this)
      have hv' : v = ∑ j, (v : Fin a → ℂ) (τ j) • (⟨ψ ∘ vv j, hmem' j⟩ :
          LinearMap.ker (Matrix.mulVecLin (D.map (ψ.comp π)))) := by
        apply Subtype.ext
        refine hv.trans ?_
        rw [Submodule.coe_sum]
        rfl
      have h2 : J.hom.app ⊤ τ0 = ∑ j, (v : Fin a → ℂ) (τ j) • Φc ⟨ψ ∘ vv j, hmem' j⟩ := by
        have hΦ : Φc v = J.hom.app ⊤ τ0 := Φc.apply_symm_apply _
        rw [← hΦ]
        conv_lhs => rw [hv']
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul Φc _ _
      have h3 : x'' ∈ Stacks.Ample.nonvanishingLocus _
          (∑ j, (Stacks.Cech.baseRingHom (pullback.snd q t) ⊤).hom ((v : Fin a → ℂ) (τ j)) •
            Φc ⟨ψ ∘ vv j, hmem' j⟩) := by
        have h1' := h1
        rw [h2] at h1'
        exact h1'
      obtain ⟨j, -, hj⟩ := exists_mem_nonvanishingLocus_of_sum _ Finset.univ _ _ x'' h3
      have hj' : x'' ∈ Stacks.Ample.nonvanishingLocus _
          (((Scheme.Modules.pullbackComp g2 gR).hom.app
            ((Scheme.Modules.pullback (pullback.fst q U)).obj F)).app ⊤
            (AlgebraicGeometry.pullbackSectionHom g2 N ⊤ ⊤ (by simp) (e j))) := by
        rw [hnat π ψ hπg SR S2 ⟨vv j, hmem j⟩]
        exact hj
      have hj'' : x'' ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g2).obj N)
          (pullbackGlobalSections g2 N (e j)) := by
        have hc := Stacks.Ample.nonvanishingLocus_congr ((Scheme.Modules.pullbackComp g2 gR).app
          ((Scheme.Modules.pullback (pullback.fst q U)).obj F)) (pullbackGlobalSections g2 N (e j))
        exact (Set.ext_iff.1 hc x'').1 hj'
      rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections] at hj''
      have hzj : z ∈ Stacks.Ample.nonvanishingLocus N (e j) := hx'' ▸ hj''
      exact Set.mem_iInter.1 hzB j hzj
    · intro hψ x
      have hz : g2 x ∉ Bd := fun hz => hψ (pullback.snd q t x) ⟨g2 x, hz, by
        rw [← Scheme.Hom.comp_apply, S2.w, Scheme.Hom.comp_apply]⟩
      obtain ⟨j, hj⟩ : ∃ j, g2 x ∈ Stacks.Ample.nonvanishingLocus N (e j) := by
        by_contra hcon
        push Not at hcon
        exact hz (Set.mem_iInter.2 hcon)
      let E : (Scheme.Modules.pullback g2).obj N ≅
          (Scheme.Modules.pullback (pullback.fst q t)).obj F :=
        (Scheme.Modules.pullbackComp g2 gR).app _ ≪≫
          (Scheme.Modules.pullbackComp (g2 ≫ gR) (pullback.fst q U)).app F ≪≫
            eqToIso (by rw [hcomp])
      exact exists_nonvanishing_of_iso g2 N _ E (e j) x hj
  -- the open neighbourhood
  have hspec : ∀ ψ : Realize.pieceRing I h →+* ℂ,
      Spec.map (CommRingCat.ofHom (ψ.comp π)) ≫ U =
        Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom π) ≫ U := by
    intro ψ
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hT : Topology.IsEmbedding (fun z => U ((Spec.map (CommRingCat.ofHom π)) z)) :=
    U.isOpenEmbedding.isEmbedding.comp (isEmbedding_pieceMap I h)
  obtain ⟨V', hV'o, hV'⟩ := hT.isInducing.isOpen_iff.1 hIm.isOpen_compl
  have hO2 : IsOpen (U '' {p : Spec (.of A') | h ∉ p.asIdeal}) :=
    U.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen h).2
  have hhw : φw h ≠ 0 := by
    rw [show φw h = φw g * φw (D.submatrix ρ σ).det from map_mul φw _ _]
    exact mul_ne_zero hgw hdet
  obtain ⟨ψw, hψw⟩ := Realize.pieceMap_lift I h φw hIw hhw
  refine ⟨V' ∩ U '' {p : Spec (.of A') | h ∉ p.asIdeal}, hV'o.inter hO2, fun x => ⟨?_, ?_⟩, ?_⟩
  · rw [← hψw, hspec] at hP
    have hx : (Spec.map (CommRingCat.ofHom ψw)) x ∈
        (fun z => U ((Spec.map (CommRingCat.ofHom π)) z)) ⁻¹' V' := by
      rw [hV']; exact (key ψw).1 hP x
    rw [← hψw, hspec]
    simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hx
  · refine ⟨_, ?_, (Scheme.Hom.comp_apply _ _ x).symm⟩
    change h ∉ ((Spec.map (CommRingCat.ofHom φw)) x).asIdeal
    rw [spec_map_base_eq]
    exact fun hm => hhw (RingHom.mem_ker.1 hm)
  · rintro w' hst' ⟨x', hx'V, p, hp, hpx⟩
    obtain ⟨φ', rfl⟩ := hfac w' ⟨x', p, hpx⟩
    have hp' : p = ⟨RingHom.ker φ', RingHom.ker_isPrime φ'⟩ :=
      U.isOpenEmbedding.injective (by rw [hpx, Scheme.Hom.comp_apply, spec_map_base_eq])
    have hφh : φ' h ≠ 0 := by
      have hp2 := hp
      rw [hp'] at hp2
      exact hp2
    have hφg : φ' g ≠ 0 := fun h0 => hφh (by
      rw [show φ' h = φ' g * φ' (D.submatrix ρ σ).det from map_mul φ' _ _, h0, zero_mul])
    have hk' := (BNCutA.finrank_ker_eq_iff D φ' r).1 ((hrank φ' hφg.isUnit).trans hst')
    obtain ⟨ψ', hψ'⟩ := Realize.pieceMap_lift I h φ' (fun z hz => hk'.1 z (by rw [hk1]; exact hz))
      hφh
    rw [← hψ', hspec] at hx'V ⊢
    apply (key ψ').2
    intro x
    have hx : (Spec.map (CommRingCat.ofHom ψ')) x ∈
        (fun z => U ((Spec.map (CommRingCat.ofHom π)) z)) ⁻¹' V' := by
      rw [Subsingleton.elim x x']
      simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hx'V
    rw [hV'] at hx
    exact hx

end CutG

open CutG InfBN Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- **`BPFClosedCut`** (proved): the base-point-free points of the stratum are those off a closed
set, the closure of the failing stratum points. -/
theorem bpfClosedCut [Stacks.Ample.IsInvertibleModule X.left L] : BPFClosedCut X L n := by
  intro b r d A
  have := A.ft
  have := A.proper
  have := A.flat
  have := A.inv
  have : IsLocallyNoetherian A.W := LocallyOfFiniteType.isLocallyNoetherian A.s
  have hpr : ∀ w : Spec (.of ℂ) ⟶ A.W, w ≫ A.s = 𝟙 _ →
      ((∃ c, w ≫ A.p = evalPt c ∧ BPFAt X L n A.p A.𝒜 c w) ↔
        FibreNV (pullback.snd (univQ b) A.p) A.𝒜 w) := by
    intro w hws
    obtain ⟨c, hc⟩ := exists_evalPt (w ≫ A.p) (by rw [Category.assoc, A.hover, hws])
    constructor
    · rintro ⟨c', hc', hB⟩
      exact (bpfAt_iff_fibre A c' w hws hc').1 hB
    · intro hF
      exact ⟨c, hc, (bpfAt_iff_fibre A c w hws hc).2 hF⟩
  refine ⟨closure {t | ∃ (w : Spec (.of ℂ) ⟶ A.W) (x : Spec (.of ℂ)), w ≫ A.s = 𝟙 _ ∧
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd (univQ b) A.p) w)
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p) w)).obj A.𝒜) 0) =
        r + 1 ∧ ¬ FibreNV (pullback.snd (univQ b) A.p) A.𝒜 w ∧ w x = t},
    isClosed_closure, fun w hws hst => ?_⟩
  rw [hpr w hws]
  constructor
  · intro hP x hx
    obtain ⟨V, hVo, hwV, hV⟩ := fibreNV_locally_open _ A.𝒜 r w hst hP
    obtain ⟨t, htV, w', x', -, h2, h3, rfl⟩ := mem_closure_iff.1 hx V hVo (hwV x)
    exact h3 (hV w' h2 ⟨x', htV⟩)
  · intro hZ
    by_contra hP
    obtain ⟨pt⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
    exact hZ pt (subset_closure ⟨w, pt, hws, hst, hP, rfl⟩)

/-- **`BPFOpenOnStratum`** (proved). -/
theorem bpfOpenOnStratum [Stacks.Ample.IsInvertibleModule X.left L] : BPFOpenOnStratum X L n :=
  bpfOpenOnStratum_of bpfClosedCut

end Sard
end AbelianPetri
end

namespace AbelianPetri
/-- **`OpenBPFOpenOnStratum`** (proved), on every setting. -/
theorem openBPFOpenOnStratum : OpenBPFOpenOnStratum :=
  fun _ _ _ _ _ _ _ _ _ _ _ => Sard.bpfOpenOnStratum
end AbelianPetri
