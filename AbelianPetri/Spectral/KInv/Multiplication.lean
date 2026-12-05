/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.KInv.Stabiliser
import AbelianPetri.Spectral.ChiPowers
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticImage
import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullback
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Divisors invariant under `X[n]` come from multiplication by `n` (Lemma A, T5)

`X` an abelian variety over `ℂ`, `n ≠ 0` an integer, `[n] = (𝟙 X) ^ n : X ⟶ X`, `X[n]` the
`ℂ`-points `a` with `a ^ n = 1`, `t_a = translate X a` (`x ↦ x * a`). Part E (E3) of the spectral
argument. Nothing here assumes the closed subscheme or the divisor reduced: the statements are
for an arbitrary ideal sheaf, and for the zero scheme of an arbitrary nonzero section.

## Proved here

* `translate_comp_zpow`: `[n] ∘ t_a = [n]` for `a ∈ X[n]`.
* `comap_ker_zpow` (**descent of an invariant closed subscheme**): if `Z ⊂ X` is a closed
  subscheme (an ideal sheaf `I`) with `t_a⁻¹ Z = Z` for all `a ∈ X[n]`, and `Z′` is the
  scheme-theoretic image of `Z` under `[n]`, then `[n]⁻¹ Z′ = Z` as closed subschemes:
  `((I.subschemeι ≫ [n]).ker).comap [n] = I`. The proof: `[n]` is flat, so `[n]⁻¹ Z′` is the
  scheme-theoretic image of `q : Z ×_X X → X` (Stacks 081I); for `a ∈ X[n]` the map
  `u_a = (𝟙, t_a) : Z → Z ×_X X` is a section of the étale projection, hence an open immersion;
  the `u_a` cover `Z ×_X X` (every closed point is a pair `(z, z a)`, and the scheme is
  Jacobson); and `q ∘ u_a = t_a|_Z` factors through `Z`. No quotient, no rank count, no
  identification of `X ×_X X` is used.
* `exists_zpow_descent` (**Lemma A**): if `s ≠ 0` is a section of an invertible `M` whose zero
  scheme is `X[n]`-invariant, there are an invertible `M′` and a section `s′ ≠ 0` of `M′` with
  `Z(s′)` = the scheme-theoretic image of `Z(s)` under `[n]`, `Z([n]^* s′) = Z(s)`, and
  `[n]^* [M′] = [M]` in `Pic X`. (`Z′` is an effective Cartier divisor by flat descent,
  `Stacks.Divisors.isEffectiveCartierDivisor_of_flat_universallyOpen_pointwise`.)
* `schemePullbackClassHom_zpow`: `[n]^* c = T(n) c + T(-n) (-1)^* c` for the class `c` of an
  invertible sheaf, `T(n) = n (n + 1) / 2` (Stacks, theorem of the cube).

On an abelian surface with `L` ample and `Pic X = ℤ [L] + Pic⁰ X` (`hdim`, `hamp`, `hNS`):

* `eq_zero_of_zsmul_cls_mem`: `j [L] ∈ Pic⁰ ⟹ j = 0`; `nonneg_of_section`: an invertible sheaf
  with a nonzero section and class `j [L]` modulo `Pic⁰` has `j ≥ 0`.
* `exists_cls_of_invariant`: under the hypothesis of Lemma A, `[M] ≡ n² k′ [L]` modulo `Pic⁰`
  with `k′ ≥ 0` the class number of `M′`. Here `(-1)^* M′ ≡ M′`: both have a nonzero section,
  and the same `χ`, so the same class number (no statement about `(-1)^* L` is needed).
* `sq_dvd_of_invariant` (**the class statement**, in the form of
  `PTorsionInvariantDivisible` of `Assembly.lean`): for a natural number `p ≠ 0`, if
  `[N] ≡ j [L]` modulo `Pic⁰` and a nonzero section of `N` has an `X[p]`-invariant zero scheme
  (reduced or not), then `p² ∣ j`.
* `sq_dvd_of_invariant_support`: the same for a reduced zero scheme whose support is
  `X[p]`-invariant (T5 as written in the design note).
* `not_invariant_of_cls`: so no nonzero section of an `N` with `[N] ≡ p [L]`, `p ≥ 2`, has an
  `X[p]`-invariant zero scheme (what Lemma B, T6, consumes).

## Not proved here

* That `[n]` is the quotient by `X[n]`, or `X ×_X X ≅ X × X[n]`: not needed.
* The isomorphism `[n]^* M′ ≅ M` carrying `[n]^* s′` to a multiple of `s`: the equality of zero
  schemes and of Picard classes is stated instead (an isomorphism exists by
  `KernelsDet.nonempty_iso_of_cls_eq`; that it carries one section to a unit multiple of the
  other is not stated).
* `(-1)^* L ≡ L` modulo `Pic⁰` (not needed). That every member of `|L|` is integral under `hNS`
  is in `Integral.lean`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.KInv

open KL IncidenceAction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]

/-- `[n] ∘ t_a = [n]` for a point `a` with `a ^ n = 1`. -/
theorem translate_comp_zpow (n : ℤ) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (ha : a ^ n = 1) :
    translate X a ≫ (𝟙 X : X ⟶ X) ^ n = (𝟙 X : X ⟶ X) ^ n := by
  have hc : IsMulCommutative (X ⟶ X) :=
    (isCommMonObj_iff_isMulCommutative X).mp inferInstance _
  have hcomm : Commute (𝟙 X : X ⟶ X) (toUnit X ≫ a) := mul_comm' _ _
  rw [GrpObj.comp_zpow, Category.comp_id, translate, hcomm.mul_zpow, ← GrpObj.comp_zpow, ha,
    MonObj.comp_one, mul_one]

/-- A closed subscheme is contained in itself: `I.comap I.subschemeι = ⊥`. -/
theorem comap_subschemeι_self {Y : Scheme} (I : Y.IdealSheafData) :
    I.comap I.subschemeι = ⊥ := by
  refine le_bot_iff.1 (Scheme.IdealSheafData.le_map_iff_comap_le.1 ?_)
  rw [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι]


/-- **Descent of an invariant closed subscheme along `[n]`.** If `t_a⁻¹ Z = Z` for every point
`a` with `a ^ n = 1`, then `Z` is the inverse image under `[n]` of its scheme-theoretic image. -/
theorem comap_ker_zpow (n : ℤ) (hn : IsUnit ((n : ℤ) : ℂ)) (I : X.left.IdealSheafData)
    (hI : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ n = 1 →
      I.comap (translate X a).left = I) :
    ((I.subschemeι ≫ ((𝟙 X : X ⟶ X) ^ n).left).ker).comap ((𝟙 X : X ⟶ X) ^ n).left = I := by
  have hfet : Etale ((𝟙 X : X ⟶ X) ^ n).left :=
    Stacks.Groupoids.etale_zpow_id_left_of_isUnit X n hn
  generalize hf : ((𝟙 X : X ⟶ X) ^ n).left = f at hfet ⊢
  have htf : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ n = 1 → (translate X a).left ≫ f = f := by
    intro a ha
    rw [← hf, ← Over.comp_left, translate_comp_zpow n a ha]
  have hfX : f ≫ X.hom = X.hom := by rw [← hf]; exact Over.w _
  rw [← ker_pullback_snd_eq_comap f (I.subschemeι ≫ f)]
  let u : ∀ a : {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X // a ^ n = 1},
      I.subscheme ⟶ pullback (I.subschemeι ≫ f) f := fun a =>
    pullback.lift (𝟙 _) (I.subschemeι ≫ (translate X a.1).left) (by
      rw [Category.id_comp, Category.assoc, htf a.1 a.2])
  have hu1 : ∀ a, u a ≫ pullback.fst _ _ = 𝟙 _ := fun a => pullback.lift_fst _ _ _
  have hu2 : ∀ a, u a ≫ pullback.snd _ _ = I.subschemeι ≫ (translate X a.1).left :=
    fun a => pullback.lift_snd _ _ _
  have hcomap : ∀ a, (I.comap (pullback.snd (I.subschemeι ≫ f) f)).comap (u a) = ⊥ := by
    intro a
    rw [← Scheme.IdealSheafData.comap_comp, hu2, Scheme.IdealSheafData.comap_comp, hI a.1 a.2,
      comap_subschemeι_self]
  have huo : ∀ a, IsOpenImmersion (u a) := by
    intro a
    have : Etale (u a ≫ pullback.fst (I.subschemeι ≫ f) f) := by rw [hu1]; infer_instance
    have : Etale (u a) := Etale.of_comp (u a) (pullback.fst (I.subschemeι ≫ f) f)
    have : Mono (u a) := mono_of_mono_fac (hu1 a)
    exact IsOpenImmersion.of_flat_of_mono (u a)
  have hsurj : ∀ x : ↥(pullback (I.subschemeι ≫ f) f), ∃ a, x ∈ Set.range (u a) := by
    have hLFT : LocallyOfFiniteType (pullback.snd (I.subschemeι ≫ f) f ≫ X.hom) := inferInstance
    have : JacobsonSpace ↥(pullback (I.subschemeι ≫ f) f) :=
      LocallyOfFiniteType.jacobsonSpace (pullback.snd (I.subschemeι ≫ f) f ≫ X.hom)
    have hopen : IsOpen (⋃ a, Set.range (u a)) :=
      isOpen_iUnion fun a => (u a).isOpenEmbedding.isOpen_range
    by_contra hx
    push Not at hx
    obtain ⟨x, hx⟩ := hx
    have hne : ((⋃ a, Set.range (u a))ᶜ ∩
        closedPoints ↥(pullback (I.subschemeι ≫ f) f)).Nonempty := by
      by_contra hemp
      have h := JacobsonSpace.closure_inter_closedPoints hopen.isClosed_compl
      rw [Set.not_nonempty_iff_eq_empty.1 hemp, closure_empty] at h
      have hxm : x ∈ (⋃ a, Set.range (u a))ᶜ := by
        simpa only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] using hx
      rw [← h] at hxm
      exact hxm
    obtain ⟨y, hyO, hyc⟩ := hne
    apply hyO
    have hyc' : IsClosed ({y} : Set ↥(pullback (I.subschemeι ≫ f) f)) := hyc
    let ρ := pointOfClosedPoint (pullback.snd (I.subschemeι ≫ f) f ≫ X.hom) y hyc'
    have hρ : ρ ≫ pullback.snd (I.subschemeι ≫ f) f ≫ X.hom = 𝟙 _ :=
      pointOfClosedPoint_comp _ y hyc'
    have hcond : pullback.fst (I.subschemeι ≫ f) f ≫ I.subschemeι ≫ f =
        pullback.snd (I.subschemeι ≫ f) f ≫ f := pullback.condition
    let xp : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X :=
      Over.homMk (ρ ≫ pullback.snd (I.subschemeι ≫ f) f) (by
        rw [Category.assoc]; exact hρ)
    let zp : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X :=
      Over.homMk (ρ ≫ pullback.fst (I.subschemeι ≫ f) f ≫ I.subschemeι) (by
        rw [← hfX, Category.assoc, Category.assoc, reassoc_of% hcond, hfX]; exact hρ)
    have hpow : zp ^ n = xp ^ n := by
      have h : zp ≫ (𝟙 X : X ⟶ X) ^ n = xp ≫ (𝟙 X : X ⟶ X) ^ n := by
        ext1
        rw [Over.comp_left, Over.comp_left, hf]
        change (ρ ≫ pullback.fst (I.subschemeι ≫ f) f ≫ I.subschemeι) ≫ f =
          (ρ ≫ pullback.snd (I.subschemeι ≫ f) f) ≫ f
        rw [Category.assoc, Category.assoc, Category.assoc, hcond]
      rwa [GrpObj.comp_zpow, GrpObj.comp_zpow, Category.comp_id, Category.comp_id] at h
    have ha : (zp⁻¹ * xp) ^ n = 1 := by
      have hc : Commute zp⁻¹ xp := point_mul_comm X _ _
      rw [hc.mul_zpow, inv_zpow, hpow, inv_mul_cancel]
    have hρeq : ρ = (ρ ≫ pullback.fst (I.subschemeι ≫ f) f) ≫ u ⟨zp⁻¹ * xp, ha⟩ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hu1, Category.comp_id]
      · rw [Category.assoc, hu2]
        have h := congrArg Over.Hom.left (KL.comp_translate X zp (zp⁻¹ * xp))
        rw [mul_inv_cancel_left] at h
        exact h.symm.trans (by rw [Category.assoc]; rfl)
    refine Set.mem_iUnion.2 ⟨⟨zp⁻¹ * xp, ha⟩,
      (ρ ≫ pullback.fst (I.subschemeι ≫ f) f) (IsLocalRing.closedPoint ℂ), ?_⟩
    have h := pointOfClosedPoint_apply (pullback.snd (I.subschemeι ≫ f) f ≫ X.hom) y hyc'
      (IsLocalRing.closedPoint ℂ)
    change ρ (IsLocalRing.closedPoint ℂ) = y at h
    rw [hρeq] at h
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans h
  apply le_antisymm
  · have h1 : u ⟨1, one_zpow n⟩ ≫ pullback.snd (I.subschemeι ≫ f) f = I.subschemeι := by
      rw [hu2, translate_one, Over.id_left, Category.comp_id]
    calc (pullback.snd (I.subschemeι ≫ f) f).ker
        = Scheme.IdealSheafData.map ⊥ (pullback.snd (I.subschemeι ≫ f) f) :=
          (Scheme.IdealSheafData.map_bot _).symm
      _ ≤ Scheme.IdealSheafData.map (u ⟨1, one_zpow n⟩).ker (pullback.snd (I.subschemeι ≫ f) f) :=
          Scheme.IdealSheafData.map_mono _ bot_le
      _ = I := by rw [Scheme.IdealSheafData.map_ker, h1, Scheme.IdealSheafData.ker_subschemeι]
  · rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le]
    refine Scheme.IdealSheafData.le_of_iSup_eq_top
      (fun i : (Σ _ : {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X // a ^ n = 1},
          I.subscheme.affineOpens) => ⟨u i.1 ''ᵁ i.2.1, i.2.2.image_of_isOpenImmersion (u i.1)⟩)
      ?_ ?_
    · refine top_le_iff.1 fun x _ => ?_
      obtain ⟨a, z, rfl⟩ := hsurj x
      obtain ⟨W, hW, hz, -⟩ := exists_isAffineOpen_mem_and_subset
        (show z ∈ (⊤ : I.subscheme.Opens) from trivial)
      exact Opens.mem_iSup.2 ⟨⟨a, ⟨W, hW⟩⟩, ⟨z, hz, rfl⟩⟩
    · rintro ⟨a, W⟩
      have e := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion
        (I.comap (pullback.snd (I.subschemeι ≫ f) f)) (u a) W
      rw [hcomap a] at e
      intro x hx
      obtain ⟨y, rfl⟩ : ∃ y, ((u a).appIso W.1).inv.hom y = x :=
        (ConcreteCategory.bijective_of_isIso ((u a).appIso W.1).inv).2 x
      have hy : y ∈ (⊥ : I.subscheme.IdealSheafData).ideal W := by
        rw [e]; exact hx
      rw [Scheme.IdealSheafData.ideal_bot] at hy
      rw [Scheme.IdealSheafData.ideal_bot]
      simp only [Pi.bot_apply, Ideal.mem_bot] at hy ⊢
      rw [hy, map_zero]


section Divisor

open LengthBoundProof BasePointsClosedProof KLVanish DegDiv ExceptionalCurveContraction
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta TranslateUnique

/-- The zero scheme of the zero section is everything. -/
theorem zeroScheme_zero {Y : Scheme.{0}} (M : Y.Modules) :
    Stacks.RegularSectionSequence.zeroScheme Y M 0 = ⊥ := by
  refine le_antisymm (Scheme.IdealSheafData.le_def.2 fun U => ?_) bot_le
  refine le_trans (Scheme.IdealSheafData.ideal_ofIdeals_le _ U) ?_
  rw [Ideal.span_le]
  rintro a ⟨φ, rfl⟩
  simp only [map_zero, SetLike.mem_coe]
  exact Submodule.zero_mem _

/-- **Lemma A.** A nonzero section `s` of an invertible `M` whose zero scheme is invariant under
the translations by all `a` with `a ^ n = 1` descends along `[n]` as a divisor: there are an
invertible `M′` and a section `s′ ≠ 0` whose zero scheme is the scheme-theoretic image of `Z(s)`,
with `Z([n]^* s′) = Z(s)` and `[n]^* [M′] = [M]`. -/
theorem exists_zpow_descent (n : ℤ) (hn : IsUnit ((n : ℤ) : ℂ)) (M : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left M] (s : Γ(M, ⊤)) (hs : s ≠ 0)
    (hinv : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ n = 1 →
      (zeroScheme X.left M s).comap (translate X a).left = zeroScheme X.left M s) :
    ∃ (M' : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left M') (s' : Γ(M', ⊤)),
      s' ≠ 0 ∧
      zeroScheme X.left M' s' =
        ((zeroScheme X.left M s).subschemeι ≫ ((𝟙 X : X ⟶ X) ^ n).left).ker ∧
      zeroScheme X.left ((Scheme.Modules.pullback ((𝟙 X : X ⟶ X) ^ n).left).obj M')
        (pullbackGlobalSections ((𝟙 X : X ⟶ X) ^ n).left M' s') = zeroScheme X.left M s ∧
      Stacks.Picard.schemePullbackClassHom ((𝟙 X : X ⟶ X) ^ n).left (cls M') = cls M := by
  have : IsIntegral X.left := inferInstance
  have hJ := comap_ker_zpow n hn (zeroScheme X.left M s) hinv
  have hfet : Etale ((𝟙 X : X ⟶ X) ^ n).left :=
    Stacks.Groupoids.etale_zpow_id_left_of_isUnit X n hn
  have hfsurj : Surjective ((𝟙 X : X ⟶ X) ^ n).left :=
    Stacks.Groupoids.surjective_zpow_id_left_of_isUnit X n hn
  generalize ((𝟙 X : X ⟶ X) ^ n).left = f at hJ hfet hfsurj ⊢
  generalize ((zeroScheme X.left M s).subschemeι ≫ f).ker = J at hJ ⊢
  have hIc : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X.left M s) :=
    Koszul.isEffectiveCartierDivisor_zeroScheme M s hs
  have hJc : Stacks.Divisors.IsEffectiveCartierDivisor J :=
    Stacks.Divisors.isEffectiveCartierDivisor_of_flat_universallyOpen_pointwise J fun y =>
      ⟨X.left, f, inferInstance, inferInstance, f.surjective y, by rw [hJ]; exact hIc⟩
  obtain ⟨M', hM', s', hz⟩ : ∃ (M' : X.left.Modules)
      (_ : Stacks.Ample.IsInvertibleModule X.left M') (s' : Γ(M', ⊤)),
      Stacks.RegularSectionSequence.zeroScheme X.left M' s' = J :=
    ⟨Stacks.Divisors.invertibleSheaf' J, inferInstance,
      (Stacks.Divisors.canonicalSection' J).eval (Opposite.op ⊤),
      Stacks.Divisors.zeroScheme_canonicalSection J⟩
  have hM'p : Stacks.Ample.IsInvertibleModule X.left ((Scheme.Modules.pullback f).obj M') :=
    isInvertible_pullbackObj _ _
  have hzp : Stacks.RegularSectionSequence.zeroScheme X.left ((Scheme.Modules.pullback f).obj M')
      (pullbackGlobalSections f M' s') = zeroScheme X.left M s :=
    (Stacks.Divisors.zeroScheme_pullback f M' s').trans (by rw [← hJ, ← hz]; rfl)
  have hI0 : zeroScheme X.left M s ≠ ⊥ := fun h => hs (eq_zero_of_zeroScheme_eq_bot M h)
  have hs' : s' ≠ 0 := by
    intro h0
    rw [h0, zeroScheme_zero] at hz
    rw [← hz, Scheme.IdealSheafData.comap_bot] at hJ
    exact hI0 hJ.symm
  have hps' : pullbackGlobalSections f M' s' ≠ 0 := by
    intro h0
    rw [h0, zeroScheme_zero] at hzp
    exact hI0 hzp.symm
  refine ⟨M', hM', s', hs', hz, hzp, ?_⟩
  exact (schemePullbackClass_cls f M').trans (cls_eq_of_zeroScheme_eq _ _ s hps' hs hzp)

end Divisor

section Class

open LengthBoundProof BasePointsClosedProof KLVanish DegDiv ExceptionalCurveContraction
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Zeta TranslateUnique

/-- `[n]^* c = T(n) c + T(-n) (-1)^* c` for the class `c` of an invertible sheaf. -/
theorem schemePullbackClassHom_zpow (n : ℤ) (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] :
    Stacks.Picard.schemePullbackClassHom ((𝟙 X : X ⟶ X) ^ n).left (cls N) =
      Stacks.Groupoids.triangularNumber n • cls N +
        Stacks.Groupoids.triangularNumber (-n) •
          Stacks.Picard.schemePullbackClassHom (ι : X ⟶ X).left (cls N) := by
  have h : Stacks.SheafOfModules.pullbackPicardClass ((𝟙 X : X ⟶ X) ^ n).left N (KL.hInv X N) =
      Stacks.Groupoids.triangularNumber n • cls N +
        Stacks.Groupoids.triangularNumber (-n) •
          Stacks.SheafOfModules.pullbackPicardClass (ι : X ⟶ X).left N (KL.hInv X N) :=
    Stacks.Groupoids.zpowIdPicardClass_eq X N (KL.hInv X N) (hasCube X) n
  rw [ppc_eq, ppc_eq] at h
  exact h

variable (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)

include hdim hamp hNS in
/-- `[L]` is not torsion modulo `Pic⁰`: `χ(𝒪) = 0 = χ(L) j²`. -/
theorem eq_zero_of_zsmul_cls_mem (j : ℤ) (h : j • cls L ∈ Faltings.picZero ℂ X) : j = 0 := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have hu : cls (SheafOfModules.unit X.left.ringCatSheaf) - (-j) • cls L ∈
      Faltings.picZero ℂ X := by
    rw [KernelsDet.cls_unit, neg_zsmul, zero_sub, neg_neg]
    exact h
  have h1 := chi_eq_of_cls hdim L hamp hNS (SheafOfModules.unit X.left.ringCatSheaf) (-j) hu
  rw [chiStructureZero X hdim2 L hamp] at h1
  have hpos := PicZeroFamily.chi_pos hdim L hamp
  have h2 : (-j) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · omega
    · exact h
  simpa using h2

include hdim hamp hNS in
/-- An invertible sheaf with a nonzero section has class `j [L]` modulo `Pic⁰` with `j ≥ 0`. -/
theorem nonneg_of_section (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]
    (t : Γ(N, ⊤)) (ht : t ≠ 0) (j : ℤ) (h : cls N - j • cls L ∈ Faltings.picZero ℂ X) :
    0 ≤ j := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have hχ := PicZeroFamily.chi_pos hdim L hamp
  by_cases hne : ((zeroScheme X.left N t).support : Set X.left).Nonempty
  · have hpos := KL.β_cls_pos_of_section hdim L hamp N t ht hne
    have hL : cls L - (1 : ℤ) • cls L ∈ Faltings.picZero ℂ X := by
      rw [one_zsmul, sub_self]; exact zero_mem _
    rw [β_cls_of_cls hdim L hamp hNS L N 1 j hL h] at hpos
    nlinarith
  · have : IsIntegral X.left := inferInstance
    have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top N t
    obtain ⟨e⟩ := nonempty_unit_iso_of_supportSet_zeroScheme_eq_empty N
      (Stacks.SheafOfModules.sectionsOfTop N t) (by rw [hev]; exact ht)
      (by rw [hev]; exact Set.not_nonempty_iff_eq_empty.1 hne)
    have h1 := chi_eq_of_cls hdim L hamp hNS N j h
    rw [← chi_congr X e, chiStructureZero X hdim2 L hamp] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · omega
    · exact (pow_eq_zero_iff (two_ne_zero)).1 h ▸ le_rfl

include hdim hamp hNS in
/-- **The class of an `X[n]`-invariant effective divisor is `n² k′ [L]`** modulo `Pic⁰`, with
`k′ ≥ 0`. -/
theorem exists_cls_of_invariant (n : ℤ) (hn : IsUnit ((n : ℤ) : ℂ)) (M : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left M] (s : Γ(M, ⊤)) (hs : s ≠ 0)
    (hinv : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ n = 1 →
      (zeroScheme X.left M s).comap (translate X a).left = zeroScheme X.left M s) :
    ∃ k' : ℤ, 0 ≤ k' ∧ cls M - (n ^ 2 * k') • cls L ∈ Faltings.picZero ℂ X := by
  obtain ⟨M', hM', s', hs', -, -, hcls⟩ := exists_zpow_descent n hn M s hs hinv
  obtain ⟨k', hk'⟩ := hNS (cls M')
  have hN : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (ι : X ⟶ X).left).obj M') := isInvertible_pullbackObj _ _
  obtain ⟨m', hm'⟩ := hNS (cls ((Scheme.Modules.pullback (ι : X ⟶ X).left).obj M'))
  have hk0 := nonneg_of_section hdim L hamp hNS M' s' hs' k' hk'
  have hm0 := nonneg_of_section hdim L hamp hNS _
    (pullbackGlobalSections (ι : X ⟶ X).left M' s')
    (Stacks.ChernCap42.pullbackGlobalSections_ne_zero_of_isIso M' s' hs' (ι : X ⟶ X).left) m' hm'
  have hχ := PicZeroFamily.chi_pos hdim L hamp
  have e1 := chi_eq_of_cls hdim L hamp hNS M' k' hk'
  have e2 := chi_eq_of_cls hdim L hamp hNS _ m' hm'
  rw [KL.chi_pullback_of_isIso X (ι : X ⟶ X) M', e1] at e2
  have hmk : m' = k' := by
    have h3 : k' ^ 2 = m' ^ 2 := mul_left_cancel₀ hχ.ne' e2
    nlinarith
  subst hmk
  refine ⟨m', hk0, ?_⟩
  have hι : Stacks.Picard.schemePullbackClassHom (ι : X ⟶ X).left (cls M') =
      cls ((Scheme.Modules.pullback (ι : X ⟶ X).left).obj M') :=
    schemePullbackClass_cls (ι : X ⟶ X).left M'
  rw [← hcls, schemePullbackClassHom_zpow n M', hι]
  have hT : Stacks.Groupoids.triangularNumber n + Stacks.Groupoids.triangularNumber (-n) =
      n ^ 2 := by
    have h1 := Stacks.Groupoids.two_mul_triangularNumber n
    have h2 := Stacks.Groupoids.two_mul_triangularNumber (-n)
    nlinarith
  have hsplit : Stacks.Groupoids.triangularNumber n • cls M' +
      Stacks.Groupoids.triangularNumber (-n) •
        cls ((Scheme.Modules.pullback (ι : X ⟶ X).left).obj M') - (n ^ 2 * m') • cls L =
      Stacks.Groupoids.triangularNumber n • (cls M' - m' • cls L) +
      Stacks.Groupoids.triangularNumber (-n) •
        (cls ((Scheme.Modules.pullback (ι : X ⟶ X).left).obj M') - m' • cls L) := by
    rw [← hT, add_mul, add_smul, mul_smul, mul_smul, smul_sub, smul_sub]
    abel
  rw [hsplit]
  exact add_mem (zsmul_mem hk' _) (zsmul_mem hm' _)

variable (hdim2 : topologicalKrullDim X.left = 2)

include hdim2 hamp hNS in
/-- **Lemma A, class form.** For `p ≠ 0`, if `[N] ≡ j [L]` modulo `Pic⁰` and a nonzero section
of `N` has a zero scheme (reduced or not) invariant under the translations by all `a` with
`a ^ p = 1`, then `p² ∣ j`. -/
theorem sq_dvd_of_invariant {p : ℕ} (hp : p ≠ 0) (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] (j : ℤ)
    (hcls : cls N - j • cls L ∈ Faltings.picZero ℂ X) (s : Γ(N, ⊤)) (hs : s ≠ 0)
    (hinv : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ p = 1 →
      (zeroScheme X.left N s).comap (translate X a).left = zeroScheme X.left N s) :
    (p : ℤ) ^ 2 ∣ j := by
  have hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := hdim2
  have hu : IsUnit (((p : ℤ) : ℤ) : ℂ) :=
    isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 hp))
  obtain ⟨k', -, hk'⟩ := exists_cls_of_invariant hdim L hamp hNS (p : ℤ) hu N s hs
    fun a ha => hinv a (by rwa [zpow_natCast] at ha)
  have hmem : (j - (p : ℤ) ^ 2 * k') • cls L ∈ Faltings.picZero ℂ X := by
    have h := sub_mem hk' hcls
    have e : cls N - ((p : ℤ) ^ 2 * k') • cls L - (cls N - j • cls L) =
        (j - (p : ℤ) ^ 2 * k') • cls L := by
      rw [sub_smul]; abel
    rwa [e] at h
  have h0 := eq_zero_of_zsmul_cls_mem hdim L hamp hNS _ hmem
  exact ⟨k', by linarith⟩

include hdim2 hamp hNS in
/-- **Lemma A for a reduced divisor** (T5): if the zero scheme of a nonzero section of `N` is
reduced and its support is invariant under the translations by all `a` with `a ^ p = 1`, and
`[N] ≡ j [L]` modulo `Pic⁰`, then `p² ∣ j`. -/
theorem sq_dvd_of_invariant_support {p : ℕ} (hp : p ≠ 0) (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N] (j : ℤ)
    (hcls : cls N - j • cls L ∈ Faltings.picZero ℂ X) (s : Γ(N, ⊤)) (hs : s ≠ 0)
    [IsReduced (zeroScheme X.left N s).subscheme]
    (hinv : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ p = 1 →
      (translate X a).left ⁻¹' ((zeroScheme X.left N s).support : Set X.left) =
        ((zeroScheme X.left N s).support : Set X.left)) :
    (p : ℤ) ^ 2 ∣ j := by
  refine sq_dvd_of_invariant L hamp hNS hdim2 hp N j hcls s hs fun a ha => ?_
  refine mem_stabiliser_of_support _ a (SetLike.coe_injective ?_)
  rw [Scheme.IdealSheafData.support_comap]
  exact hinv a ha

include hdim2 hamp hNS in
/-- **What Lemma B (T6) consumes.** If `[N] ≡ p [L]` modulo `Pic⁰` with `p ≥ 2`, no nonzero
section of `N` has a zero scheme invariant under the translations by all `a` with `a ^ p = 1`. -/
theorem not_invariant_of_cls {p : ℕ} (hp : 2 ≤ p) (N : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left N]
    (hcls : cls N - (p : ℤ) • cls L ∈ Faltings.picZero ℂ X) (s : Γ(N, ⊤)) (hs : s ≠ 0) :
    ¬ ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, a ^ p = 1 →
      (zeroScheme X.left N s).comap (translate X a).left = zeroScheme X.left N s := by
  intro hinv
  have hd : (p : ℤ) ^ 2 ∣ (p : ℤ) :=
    sq_dvd_of_invariant L hamp hNS hdim2 (by omega) N p hcls s hs hinv
  have hd' : p ^ 2 ∣ p := by exact_mod_cast hd
  have hle := Nat.le_of_dvd (by omega) hd'
  nlinarith

end Class

end AbelianPetri.Spectral.KInv
