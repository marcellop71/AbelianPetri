/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Koszul
import AbelianPetri.SardUniversal
import AbelianPetri.ZeroDim
import AbelianPetri.LocalLength
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.StalkwiseRegular
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Regular
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.SupComapSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.TestModuleStalk
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.BadPointsMeasure
import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.PullbackInvertible.Basic

/-!
# `CurveCut`
-/

open AlgebraicGeometry CategoryTheory Opposite Topology

namespace AbelianPetri.CurveCutProof

/-- **(R), algebra.** In a factorial local ring of dimension two, if every prime containing `g₁`
and `g₂` is the maximal ideal, `g₂` is a nonzerodivisor modulo `g₁`. -/
theorem mem_of_mul_mem {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsLocalRing R] [UniqueFactorizationMonoid R] (hdim : ringKrullDim R = 2) (g₁ g₂ : R)
    (hprime : ∀ q : Ideal R, q.IsPrime → g₁ ∈ q → g₂ ∈ q → q = IsLocalRing.maximalIdeal R)
    (h : R) (hh : g₂ * h ∈ Ideal.span {g₁}) : h ∈ Ideal.span {g₁} := by
  classical
  have hm : (IsLocalRing.maximalIdeal R).height = 2 := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at this
    exact WithBot.coe_injective this
  have hrel : IsRelPrime g₁ g₂ := by
    intro d hd₁ hd₂
    by_contra hd
    by_cases hd0 : d = 0
    · subst hd0
      rw [zero_dvd_iff] at hd₁ hd₂
      have h0 := hprime ⊥ Ideal.isPrime_bot (by simp [hd₁]) (by simp [hd₂])
      have : (⊥ : Ideal R).height = 0 := by simp
      rw [h0, hm] at this
      exact absurd this (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
      have hpp : Prime p := hp.prime
      have hspan : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hpp.ne_zero).2 hpp
      have heq := hprime _ hspan (Ideal.mem_span_singleton.2 (hpd.trans hd₁))
        (Ideal.mem_span_singleton.2 (hpd.trans hd₂))
      have hmin : Ideal.span {p} ∈ (Ideal.span {p}).minimalPrimes := by
        rw [Ideal.minimalPrimes_eq_subsingleton_self]; exact Set.mem_singleton _
      have hle := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {p})
        (Ideal.span {p}) hmin
      rw [heq, hm] at hle
      exact absurd hle (by norm_num)
  rw [Ideal.mem_span_singleton] at hh ⊢
  exact hrel.dvd_of_dvd_mul_left hh

/-- In a local ring, `R ⧸ J` of finite length forces every prime over `J` to be maximal. -/
theorem eq_maximalIdeal_of_length_ne_top {R : Type*} [CommRing R] [IsLocalRing R] (J : Ideal R)
    (hJ : Module.length R (R ⧸ J) ≠ ⊤) (q : Ideal R) [hq : q.IsPrime] (hJq : J ≤ q) :
    q = IsLocalRing.maximalIdeal R := by
  have h1 : IsFiniteLength R (R ⧸ J) := Module.length_ne_top_iff.1 hJ
  have h2 : IsArtinian R (R ⧸ J) := (isFiniteLength_iff_isNoetherian_isArtinian.1 h1).2
  have h3 : IsArtinianRing (R ⧸ J) := isArtinian_of_tower R h2
  have hk : RingHom.ker (Ideal.Quotient.mk J) ≤ q := by rw [Ideal.mk_ker]; exact hJq
  have hp : (q.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk
  have hmx : (q.map (Ideal.Quotient.mk J)).IsMaximal := Ideal.IsPrime.isMaximal' hp
  have hc := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective (K := q.map (Ideal.Quotient.mk J))
  rw [Ideal.comap_map_mk hJq] at hc
  exact IsLocalRing.eq_maximalIdeal hc

/-- The stalk of an effective Cartier divisor is principal. -/
theorem exists_stalk_eq_span {Y : Scheme.{0}} (D : Y.IdealSheafData)
    (hD : Stacks.Divisors.IsEffectiveCartierDivisor D) (x : Y) :
    ∃ g, IdealSheafData.stalk D x = Ideal.span {g} := by
  obtain ⟨U, hU, hxU, f, -, hf⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD x
  refine ⟨(Y.presheaf.germ U x hxU).hom f, ?_⟩
  rw [IdealSheafData.stalk_eq_map_germ D x ⟨U, hU⟩ hxU, hf, Ideal.map_span, Set.image_singleton]

/-- **(R), the cut is a Cartier divisor of `C`.** Two effective Cartier divisors `C`, `D` of an
integral locally Noetherian scheme meeting only in closed points, at which the local rings are
factorial of dimension two: `D ∩ C` is an effective Cartier divisor of `C`. -/
theorem isEffectiveCartierDivisor_comap {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsIntegral Y]
    (C D : Y.IdealSheafData) (hC : Stacks.Divisors.IsEffectiveCartierDivisor C)
    (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (hcl : ∀ x ∈ ((C ⊔ D).support : Set Y), IsClosed ({x} : Set Y))
    (hufd : ∀ x : Y, UniqueFactorizationMonoid (Y.presheaf.stalk x))
    (hdim : ∀ x : Y, IsClosed ({x} : Set Y) → ringKrullDim (Y.presheaf.stalk x) = 2)
    (hlen : ∀ x ∈ ((C ⊔ D).support : Set Y),
      Module.length (Y.presheaf.stalk x) (Y.presheaf.stalk x ⧸ IdealSheafData.stalk (C ⊔ D) x)
        ≠ ⊤) :
    Stacks.Divisors.IsEffectiveCartierDivisor (D.comap C.subschemeι) := by
  haveI : IsLocallyNoetherian C.subscheme := isLocallyNoetherian_of_isClosedImmersion C.subschemeι
  refine isEffectiveCartierDivisor_of_stalk_regular_principal _ fun y hy => ?_
  obtain ⟨g₁, hg₁⟩ := exists_stalk_eq_span C hC (C.subschemeι y)
  obtain ⟨g₂, hg₂⟩ := exists_stalk_eq_span D hD (C.subschemeι y)
  have hyD : C.subschemeι y ∈ (D.support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap] at hy; exact hy
  have hyC : C.subschemeι y ∈ (C.support : Set Y) := by
    rw [← C.range_subschemeι]; exact ⟨y, rfl⟩
  have hxm : C.subschemeι y ∈ ((C ⊔ D).support : Set Y) := by
    rw [Scheme.IdealSheafData.support_sup]; exact ⟨hyC, hyD⟩
  haveI := hufd (C.subschemeι y)
  have hprime : ∀ q : Ideal (Y.presheaf.stalk (C.subschemeι y)), q.IsPrime → g₁ ∈ q → g₂ ∈ q →
      q = IsLocalRing.maximalIdeal _ := by
    intro q hq h1 h2
    refine eq_maximalIdeal_of_length_ne_top _ (hlen _ hxm) q ?_
    rw [LocalLength.stalk_sup, hg₁, hg₂, sup_le_iff, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem]
    exact ⟨h1, h2⟩
  have key := mem_of_mul_mem (hdim _ (hcl _ hxm)) g₁ g₂ hprime
  have hker := IdealSheafData.ker_subschemeι_stalkMap_eq C y
  rw [hg₁] at hker
  have hsurj := SurjectiveOnStalks.stalkMap_surjective C.subschemeι y
  have hlr : IsLeftRegular ((C.subschemeι.stalkMap y).hom g₂) := by
    intro a b hab
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    simp only at hab
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, ← mul_sub, ← RingHom.mem_ker, hker] at hab
    have := key _ hab
    rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  refine ⟨(C.subschemeι.stalkMap y).hom g₂,
    ⟨hlr, fun a b hab => hlr (by
      simp only at hab ⊢; rw [mul_comm _ a, mul_comm _ b]; exact hab)⟩, ?_⟩
  rw [IdealSheafData.stalk_comap, hg₂, Ideal.map_span, Set.image_singleton]

/-- **(I), identification.** `D ∩ C`, formed inside `C` and pushed into `Y`, has the empty
intersection number of the closed subscheme `C ⊔ D` of `Y`. -/
theorem intersectionNumber_comap_eq_sup {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsProper f]
    (C D : Y.IdealSheafData)
    (hd : topologicalKrullDim (D.comap C.subschemeι).subscheme ≤ ((0 : ℕ) : WithBot ℕ∞))
    (hd' : topologicalKrullDim (C ⊔ D).subscheme ≤ ((0 : ℕ) : WithBot ℕ∞))
    (L0 : Fin 0 → Y.Modules) [∀ j, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L0 j)] :
    intersectionNumber ℂ f ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι) 0 hd L0 =
      intersectionNumber ℂ f (C ⊔ D).subschemeι 0 hd' L0 := by
  have hker : ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι).ker = C ⊔ D :=
    Scheme.IdealSheafData.map_comap_subschemeι C D
  rw [intersectionNumber_zero_eq_finrank_globalSections, intersectionNumber_zero_eq_finrank_globalSections]
  have hiso := finrank_globalSections_eq_of_iso ℂ
    (((D.comap C.subschemeι).subschemeι ≫ C.subschemeι).imageι ≫ f)
    (asIso ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι).toImage)
  have hp : (asIso ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι).toImage).hom ≫
      (((D.comap C.subschemeι).subschemeι ≫ C.subschemeι).imageι ≫ f) =
      ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι) ≫ f := by
    rw [asIso_hom, ← Category.assoc, Scheme.Hom.toImage_imageι]
  rw [hp] at hiso
  rw [hiso]
  have key : ∀ I : Y.IdealSheafData, I = C ⊔ D →
      (letI : Algebra ℂ Γ(I.subscheme, ⊤) :=
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (I.subschemeι ≫ f).appTop).hom.toAlgebra
      (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ)) =
      (letI : Algebra ℂ Γ((C ⊔ D).subscheme, ⊤) :=
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ ((C ⊔ D).subschemeι ≫ f).appTop).hom.toAlgebra
      (Module.finrank ℂ Γ((C ⊔ D).subscheme, ⊤) : ℤ)) := by
    rintro I rfl; rfl
  exact key _ hker

section Setting

open LengthBoundProof BasePointsClosedProof

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- At a closed point of a closed subscheme with only closed points, `𝒪_{X,x} ⧸ J_x` has finite
length. -/
theorem length_ne_top [IsProper X.hom] (Z : X.left.IdealSheafData)
    (hcl : ∀ x ∈ (Z.support : Set X.left), IsClosed ({x} : Set X.left))
    (x : X.left) (hx : x ∈ (Z.support : Set X.left)) :
    Module.length (X.left.presheaf.stalk x)
      (X.left.presheaf.stalk x ⧸ IdealSheafData.stalk Z x) ≠ ⊤ := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hZcoh : (Stacks.Ample.unitModule Z.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit ℂ (Z.subschemeι ≫ X.hom)
  haveI hFcoh : (structSheaf Z).IsCoherent :=
    isCoherent_pushforward_of_isClosedImmersion Z.subschemeι (Stacks.Ample.unitModule Z.subscheme)
  have hsupp : SheafOfModules.supp (structSheaf Z) = (Z.support : Set X.left) := by
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, Z.range_subschemeι]
  have hx' : x ∈ SheafOfModules.supp (structSheaf Z) := hsupp ▸ hx
  have hfl := Stacks.GlueSquishFactor.isFiniteLength_stalk_of_isClosed_of_forall_specializes_eq
    (structSheaf Z) hx' (hcl x hx) (fun η hη hηs => by
      have hc := hcl η (hsupp ▸ hηs)
      exact ((hc.closure_eq ▸ hη.mem_closure : x ∈ ({η} : Set X.left))).symm)
  have e := IdealSheafData.stalkPushforwardSubschemeQuotEquiv Z
    (IdealSheafData.subschemePoint Z x hx)
  exact fun h => Module.length_ne_top_iff.2 hfl (e.length_eq.trans h)

/-- **`CurveCut` proved** (round 8). -/
theorem curveCut_of (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞)) : Koszul.CurveCut L hd := by
  intro s₁ s₂ hs₁ hs₂ hcl
  haveI : Smooth X.hom := smooth_hom X
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hC := Koszul.isEffectiveCartierDivisor_zeroScheme L s₁ hs₁
  have hD := Koszul.isEffectiveCartierDivisor_zeroScheme L s₂ hs₂
  have hE : Stacks.Divisors.IsEffectiveCartierDivisor
      ((zeroScheme X.left L s₂).comap (zeroScheme X.left L s₁).subschemeι) :=
    isEffectiveCartierDivisor_comap _ _ hC hD hcl
      (fun x => haveI := isRegularLocalRing_stalk_of_smooth_over_field X.hom x
        IsRegularLocalRing.uniqueFactorizationMonoid _)
      (fun x hx => by
        rw [ringKrullDim_stalk_eq_coheight, coheight_eq_two_of_isClosed hdim hx]; rfl)
      (fun x hx => length_ne_top _ hcl x hx)
  -- `𝒪_C(D ∩ C) ≅ L|_C`
  haveI hLs : Stacks.SheafOfModules.IsInvertible X.left.presheaf
      (structureSheafRing X.left.toRingedSpace).property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (instInv L)
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible
      (zeroScheme X.left L s₁).subscheme.sheaf.obj
      (zeroScheme X.left L s₁).subscheme.ringCatSheaf.property
      ((Scheme.Modules.pullback (zeroScheme X.left L s₁).subschemeι).obj L) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      (Stacks.Modules.isInvertible_pullback _ L)
  have hpb : zeroScheme (zeroScheme X.left L s₁).subscheme
      ((Scheme.Modules.pullback (zeroScheme X.left L s₁).subschemeι).obj L)
      (pullbackGlobalSections (zeroScheme X.left L s₁).subschemeι L s₂) =
      (zeroScheme X.left L s₂).comap (zeroScheme X.left L s₁).subschemeι :=
    Stacks.Divisors.zeroScheme_pullback _ L s₂
  have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top
    ((Scheme.Modules.pullback (zeroScheme X.left L s₁).subschemeι).obj L)
    (pullbackGlobalSections (zeroScheme X.left L s₁).subschemeι L s₂)
  have hreg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _
    (Stacks.SheafOfModules.sectionsOfTop _
      (pullbackGlobalSections (zeroScheme X.left L s₁).subschemeι L s₂))).1
    (by rw [hev, hpb]; exact hE)
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme _ _ _ hreg).exists
  rw [hev, hpb] at e
  haveI := hE
  rw [intersectionNumber_congr_immersion ℂ X.hom (Category.comp_id _)]
  refine (intersectionNumber_eq_of_isEffectiveCartierDivisor' ℂ X.hom _ 0 _ _ _ e.symm).trans ?_
  haveI : ∀ t : Fin 0, SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2
      ((fun t : Fin 0 => (fun t : Fin 1 => ![L, L] t.succ) t.succ) t) := fun t => t.elim0
  rw [intersectionNumber_comap_eq_sup X.hom _ _ _ (ZeroDim.dim_le_zero _ hcl)]
  exact (ZeroDim.chi_eq_intersectionNumber_zero _ _ _).symm

end Setting

end AbelianPetri.CurveCutProof
