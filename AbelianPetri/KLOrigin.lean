/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.TwoParam
import StacksFrontier.AlgebraicGeometry.Variety.Tangent.Defs
import StacksFrontier.AlgebraicGeometry.PullbackInvertible.RingedSpace
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothFormallySmooth
import StacksFrontier.AlgebraicGeometry.Thickenings.Existence.Affine
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.SmoothCharacteristicZero
import StacksFrontier.AlgebraicGeometry.ClosedSupportFiniteness.Basic
import StacksFrontier.AlgebraicGeometry.GroupScheme.Subgroups.Defs
import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized

/-!
# `T₀K(L) = 0`

`K(L)` is reduced in characteristic `0` (Cartier); here through its germ at the origin. A chart
model of the kernel functor at `0` (a kernel model of `H⁰` for the Mumford family, cut down to the
origin since `K(L)` is finite) gives a finite group scheme through which every first-order point of
`K(L)` factors; Cartier makes it reduced, so the tangent space vanishes
(`openTangentKernelZeroPic`).
-/

/-! ## `TangentKernelZeroPic` from the kernel as a finite group scheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace AbelianPetri
namespace KL

open InfBN

/-- `ker (ℂ[ε] → ℂ)` has square zero. -/
theorem ker_fstHom_sq : RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff]
  refine Ideal.mul_le.2 fun a ha b hb => ?_
  rw [RingHom.mem_ker] at ha hb
  change a.fst = 0 at ha
  change b.fst = 0 at hb
  rw [Ideal.mem_bot]
  ext <;> simp [ha, hb]

/-- **The closed point of `Spec ℂ[ε]` is a first-order thickening.** -/
theorem isFirstOrderThickening_dualClosedPoint :
    Stacks.Thickenings.IsFirstOrderThickening dualClosedPoint :=
  Stacks.Thickenings.isFirstOrderThickening_specMap _
    (fun z => ⟨TrivSqZeroExt.inl z, by simp⟩) ker_fstHom_sq

/-- **A reduced finite `ℂ`-algebra is formally unramified** (a finite product of finite, hence
separable, field extensions of `ℂ`: Mathlib's `FormallyEtale.pi_iff`). -/
theorem formallyUnramified_of_isReduced_of_finite (A : Type) [CommRing A] [Algebra ℂ A]
    [IsReduced A] [Module.Finite ℂ A] : Algebra.FormallyUnramified ℂ A := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  have : Algebra.FormallyEtale ℂ A := by
    rw [Algebra.FormallyEtale.iff_of_equiv ((IsArtinianRing.equivPi A).restrictScalars ℂ),
      Algebra.FormallyEtale.pi_iff]
    intro I
    have := I.isMaximal
    let : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have : Algebra.IsAlgebraic ℂ (A ⧸ I.asIdeal) := Algebra.IsIntegral.isAlgebraic
    have : Algebra.IsSeparable ℂ (A ⧸ I.asIdeal) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact Algebra.FormallyEtale.of_isSeparable ℂ _
  infer_instance

/-- **A reduced scheme finite over `ℂ` is formally unramified over `ℂ`.** -/
theorem formallyUnramified_of_isReduced_of_isFinite (K : Over (Spec (.of ℂ))) [IsReduced K.left]
    [IsFinite K.hom] : FormallyUnramified K.hom := by
  have : IsAffine K.left := isAffine_of_isAffineHom K.hom
  rw [HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified),
    ← RingHom.FormallyUnramified.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of ℂ)).inv]
  have hfin : RingHom.Finite (K.hom.appTop).hom :=
    K.hom.finite_appTop
  rw [← RingHom.finite_respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of ℂ)).inv] at hfin
  let := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ K.hom.appTop).hom.toAlgebra
  have : Module.Finite ℂ Γ(K.left, ⊤) := hfin
  exact formallyUnramified_of_isReduced_of_finite Γ(K.left, ⊤)

/-- **A `ℂ[ε]`-point of a reduced scheme finite over `ℂ` is constant**: it is the composite of
`Spec ℂ[ε] → Spec ℂ` with its closed point (Stacks `lift_unique` along `Spec ℂ → Spec ℂ[ε]`). -/
theorem eq_const_of_isReduced_of_isFinite (K : Over (Spec (.of ℂ))) [IsReduced K.left]
    [IsFinite K.hom] (g : Spec (.of (DualNumber ℂ)) ⟶ K.left) (hg : g ≫ K.hom = dualStructure) :
    g = dualStructure ≫ dualClosedPoint ≫ g := by
  have := formallyUnramified_of_isReduced_of_isFinite K
  refine Stacks.Smooth.lift_unique K.hom isFirstOrderThickening_dualClosedPoint
    (a := dualClosedPoint ≫ g) hg ?_ rfl ?_
  · simp only [Category.assoc, hg, dualClosedPoint_comp_dualStructure', Category.comp_id]
  · rw [← Category.assoc, dualClosedPoint_comp_dualStructure', Category.id_comp]

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom]

/-- **A constant tangent vector is `0`**: `ξ = (Spec ℂ[ε] → Spec ℂ → X)` at the origin is the zero
dotted arrow of Stacks 0B2B (`zero_apply`). -/
theorem tangentVector_eq_zero_of_const (ξ : TangentVector X)
    (h : ξ.ξ = dualStructure ≫ η[X].left) : ξ = 0 := by
  let := (dottedStr X).addCommGroup
  apply (tangentEquiv X).injective
  have h0 : (tangentEquiv X) 0 = 0 := (tangentEquiv X).apply_symm_apply 0
  rw [h0]
  apply Subtype.ext
  rw [(dottedStr X).zero_apply]
  change specDualToC X ≫ ξ.ξ = _
  rw [h, ← Category.assoc, specDualToC_structure, Category.assoc, fromSpec_origin]
  rfl

variable (L : X.left.Modules)

/-- **Named (narrow): `K(L) = ker φ_L` as a finite group scheme.** There is a group scheme `K`
finite over `ℂ` with a morphism `ι : K → X` over `ℂ` through which every first-order point of
`K(L)` at the origin (`ξ` with `dφ_L(ξ) = 0`) factors. True: `K` is the closed subscheme of `X`
over which the Mumford bundle `m^* L ⊗ p₁^* L^∨ ⊗ p₂^* L^∨` is trivial on the fibres of `p₁`
(seesaw, Mumford §10), a subgroup scheme; it is finite since `K(L)` is a finite set and
`X` is proper; `ξ` with `dφ_L(ξ) = 0` is a `ℂ[ε]`-point of it by its universal property. -/
def KernelGroupScheme [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∃ (K : Over (Spec (.of ℂ))) (_ : GrpObj K) (_ : IsFinite K.hom) (iv : K.left ⟶ X.left),
    iv ≫ X.hom = K.hom ∧
    ∀ ξ : TangentVector X, dPhiPic L ξ = 0 →
      ∃ ξ' : Spec (.of (DualNumber ℂ)) ⟶ K.left, ξ' ≫ iv = ξ.ξ

/-- **`TangentKernelZeroPic` from the kernel group scheme**, by Cartier (Stacks 047N,
`isReduced_of_groupScheme_of_charZero`): `K` is reduced, finite over `ℂ`, hence formally
unramified, so the `ℂ[ε]`-point `ξ'` of `K` is constant and `ξ = ξ' ≫ ι` is `0`. -/
theorem tangentKernelZeroPic_of_kernelGroupScheme [Stacks.Ample.IsInvertibleModule X.left L]
    (h : KernelGroupScheme L) : TangentKernelZeroPic L := by
  obtain ⟨K, _, _, iv, hι, hfac⟩ := h
  intro ξ hξ
  obtain ⟨ξ', hξ'⟩ := hfac ξ hξ
  have : GrpObj (Over.mk K.hom) := inferInstanceAs (GrpObj K)
  have : IsReduced K.left := isReduced_of_groupScheme_of_charZero ℂ K.left K.hom
  have hg : ξ' ≫ K.hom = dualStructure := by rw [← hι, ← Category.assoc, hξ', ξ.overC]
  have hc := eq_const_of_isReduced_of_isFinite K ξ' hg
  apply tangentVector_eq_zero_of_const
  calc ξ.ξ = ξ' ≫ iv := hξ'.symm
    _ = (dualStructure ≫ dualClosedPoint ≫ ξ') ≫ iv := by rw [← hc]
    _ = dualStructure ≫ dualClosedPoint ≫ ξ.ξ := by rw [← hξ']; simp only [Category.assoc]
    _ = dualStructure ≫ η[X].left := by rw [ξ.origin]

/-- **Named (narrower form): `K(L)` as a zero-dimensional closed subgroup scheme of `X`.** A group
scheme `K` over `ℂ` with a closed immersion `K → X` over `ℂ`, of dimension `≤ 0` (its points are
the finite set `K(L)`), through which every first-order point `ξ` of `K(L)` at the
origin factors (`dφ_L(ξ) = 0`). True: the seesaw closed subscheme (Mumford §10). -/
def KernelClosedSubgroup [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∃ (K : Over (Spec (.of ℂ))) (_ : GrpObj K) (iv : K.left ⟶ X.left) (_ : IsClosedImmersion iv),
    iv ≫ X.hom = K.hom ∧ topologicalKrullDim K.left ≤ 0 ∧
    ∀ ξ : TangentVector X, dPhiPic L ξ = 0 →
      ∃ ξ' : Spec (.of (DualNumber ℂ)) ⟶ K.left, ξ' ≫ iv = ξ.ξ

omit [LocallyOfFiniteType X.hom] in
/-- `K` proper (closed in the proper `X`) of dimension `≤ 0` is finite over `ℂ`
(`isFinite_of_isProper_of_topologicalKrullDim_le_zero`). -/
theorem kernelGroupScheme_of_closedSubgroup [IsProper X.hom]
    [Stacks.Ample.IsInvertibleModule X.left L] (h : KernelClosedSubgroup L) :
    KernelGroupScheme L := by
  obtain ⟨K, hG, iv, hiv, hcomp, hdim, hfac⟩ := h
  have : IsProper K.hom := hcomp ▸ inferInstance
  exact ⟨K, hG, isFinite_of_isProper_of_topologicalKrullDim_le_zero K.hom hdim, iv, hcomp, hfac⟩

set_option linter.overlappingInstances false in
/-- **`TangentKernelZeroPic` from `K(L)` as a closed subgroup scheme of dimension `≤ 0`.** -/
theorem tangentKernelZeroPic_of_closedSubgroup [IsProper X.hom]
    [Stacks.Ample.IsInvertibleModule X.left L] (h : KernelClosedSubgroup L) :
    TangentKernelZeroPic L :=
  tangentKernelZeroPic_of_kernelGroupScheme L (kernelGroupScheme_of_closedSubgroup L h)


/-! ### the kernel functor on finite `ℂ`-schemes, and its subgroup structure -/

open CartesianMonoidalCategory MonoidalCategory

variable [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A `T`-point of `K(L)`** (absolute form, right for `T` finite over `ℂ`, where `Pic T = 0`):
on `T × X`, `(p₂ · a p₁)^* L ≅ p₂^* L`. -/
def KerPoint {T : Over (Spec (.of ℂ))} (a : T ⟶ X) : Prop :=
  Stacks.SheafOfModules.pullbackPicardClass (snd T X * (fst T X ≫ a)).left L (hInv X L) =
    Stacks.SheafOfModules.pullbackPicardClass (snd T X).left L (hInv X L)

omit [LocallyOfFiniteType X.hom] [GrpObj X] in
/-- Pulling a class equality back along `σ`. -/
theorem picardClass_congr_comp {T W : Over (Spec (.of ℂ))} (σ : W ⟶ T ⊗ X)
    {f g : T ⊗ X ⟶ X}
    (h : Stacks.SheafOfModules.pullbackPicardClass f.left L (hInv X L) =
      Stacks.SheafOfModules.pullbackPicardClass g.left L (hInv X L)) :
    Stacks.SheafOfModules.pullbackPicardClass (σ ≫ f).left L (hInv X L) =
      Stacks.SheafOfModules.pullbackPicardClass (σ ≫ g).left L (hInv X L) := by
  rw [Over.comp_left, Over.comp_left, pullbackPicardClass_comp_hom, pullbackPicardClass_comp_hom, h]

omit [LocallyOfFiniteType X.hom] in
theorem kerPoint_one {T : Over (Spec (.of ℂ))} : KerPoint L (1 : T ⟶ X) := by
  unfold KerPoint
  rw [MonObj.comp_one, mul_one]

omit [LocallyOfFiniteType X.hom] in
/-- **Theorem of the square for `K(L)`-points over any `T`** (absolute form): it is the hypothesis
on `b`, pulled back along the shear `(t, y) ↦ (t, y · a t)`. -/
theorem kerPoint_mul {T : Over (Spec (.of ℂ))} {a b : T ⟶ X} (ha : KerPoint L a)
    (hb : KerPoint L b) : KerPoint L (a * b) := by
  unfold KerPoint at *
  have h := picardClass_congr_comp L (lift (fst T X) (snd T X * (fst T X ≫ a))) hb
  rw [MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd] at h
  rw [MonObj.comp_mul, ← mul_assoc, h, ha]

omit [LocallyOfFiniteType X.hom] in
theorem kerPoint_inv {T : Over (Spec (.of ℂ))} {a : T ⟶ X} (ha : KerPoint L a) :
    KerPoint L a⁻¹ := by
  unfold KerPoint at *
  have h := picardClass_congr_comp L (lift (fst T X) (snd T X * (fst T X ≫ a⁻¹))) ha
  rw [MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd, GrpObj.comp_inv, mul_assoc,
    inv_mul_cancel, mul_one] at h
  exact h.symm

omit [LocallyOfFiniteType X.hom] in
theorem kerPoint_comp {T T' : Over (Spec (.of ℂ))} (c : T' ⟶ T) {a : T ⟶ X} (ha : KerPoint L a) :
    KerPoint L (c ≫ a) := by
  unfold KerPoint at *
  have h := picardClass_congr_comp L (lift (fst T' X ≫ c) (snd T' X)) ha
  rw [MonObj.comp_mul, lift_snd, ← Category.assoc, lift_fst, Category.assoc] at h
  exact h

/-- **Named (narrowest): `K(L)` is represented on finite `ℂ`-schemes by a zero-dimensional closed
subscheme.** `Z ↪ X` closed, `dim Z ≤ 0`, `iv` itself a `Z`-point of `K(L)`, and every `T`-point
of `K(L)` with `T` finite over `ℂ` factors through `Z`. True: `Z` is the determinantal locus of
`Sard.H0BaseChangeComplex` for the Mumford bundle (minors of `d` and `d^∨`, where `h⁰` of the
fibre and of its dual jump to `1`), its points are the finite set `K(L)`. -/
def KernelLocus : Prop :=
  ∃ (Z : Over (Spec (.of ℂ))) (iv : Z ⟶ X) (_ : IsClosedImmersion iv.left),
    topologicalKrullDim Z.left ≤ 0 ∧ KerPoint L iv ∧
    ∀ (T : Over (Spec (.of ℂ))) (_ : IsFinite T.hom) (x : T ⟶ X), KerPoint L x →
      ∃ y : T ⟶ Z, y ≫ iv = x

/-- `Spec ℂ[ε]` as an object over `ℂ`. -/
noncomputable abbrev dualOver : Over (Spec (.of ℂ)) := Over.mk dualStructure

instance : IsFinite (dualOver).hom := by
  change IsFinite (Spec.map _)
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite ℂ (ℂ × ℂ)))

/-- `ξ` as a morphism over `ℂ`. -/
noncomputable abbrev tangentOver (ξ : TangentVector X) : dualOver ⟶ X := Over.homMk ξ.ξ ξ.overC

omit [LocallyOfFiniteType X.hom] in
/-- **`dφ_L(ξ) = 0` makes `ξ` a `ℂ[ε]`-point of `K(L)`**: pull the equality on `X[ε]` back along
`Spec ℂ[ε] × X ≅ X[ε]`. -/
theorem kerPoint_of_dPhiPic (ξ : TangentVector X)
    (h : dPhiPic L ξ = 0) : KerPoint L (tangentOver ξ) := by
  rw [dPhiPic, sub_eq_zero] at h
  let t : dualOver ⊗ X ⟶ XeO X := Over.homMk
    (pullback.lift (pullback.snd dualStructure X.hom) (pullback.fst dualStructure X.hom)
      pullback.condition.symm) (by
        change _ ≫ pullback.fst X.hom dualStructure ≫ X.hom = _
        rw [pullback.lift_fst_assoc]; exact (Over.w (snd dualOver X)))
  have h1 : t ≫ prO X = snd dualOver X := by ext1; exact pullback.lift_fst _ _ _
  have h2 : t ≫ ξ.v = fst dualOver X ≫ tangentOver ξ := by
    ext1
    change pullback.lift _ _ _ ≫ pullback.snd X.hom dualStructure ≫ ξ.ξ = _
    rw [pullback.lift_snd_assoc]; rfl
  unfold KerPoint
  rw [← h1, ← h2, ← MonObj.comp_mul, Over.comp_left, Over.comp_left, pullbackPicardClass_comp_hom,
    pullbackPicardClass_comp_hom]
  congr 1
  have hs : (prO X * ξ.v).left = ξ.translate ≫ pullback.fst X.hom dualStructure :=
    (InfBN.shear_fst X ξ.v).symm
  rw [hs]
  exact h

omit [LocallyOfFiniteType X.hom] in
/-- **`KernelLocus` gives the kernel group scheme**: `Z` is a closed subgroup scheme of `X` by the
factorization criterion (Stacks 0G8L, `isClosedSubgroupScheme_iff_factor`), since `1`, products
and inverses of `K(L)`-points are `K(L)`-points (`kerPoint_one`, `kerPoint_mul`, `kerPoint_inv`)
over the finite `ℂ`-schemes `Spec ℂ`, `Z × Z`, `Z`; `Z` is finite over `ℂ` (proper, dimension `0`).
-/
theorem kernelGroupScheme_of_kernelLocus [IsProper X.hom]
    (h : KernelLocus L) : KernelGroupScheme L := by
  obtain ⟨Z, iv, hiv, hdim, hZ, hrep⟩ := h
  have : IsProper Z.hom := by rw [← Over.w iv]; infer_instance
  have hZf : IsFinite Z.hom := isFinite_of_isProper_of_topologicalKrullDim_le_zero Z.hom hdim
  have hfac := (isClosedSubgroupScheme_iff_factor (Grp.mk X) iv).2 ⟨?_, ?_, ?_⟩
  · obtain ⟨K, e, he⟩ := hfac
    refine ⟨K.carrier.X, inferInstance, ?_, K.ι.hom.hom.left, Over.w _, fun ξ hξ => ?_⟩
    · have : K.carrier.X.hom = e.inv.left ≫ Z.hom := (Over.w e.inv).symm
      rw [this]; infer_instance
    · obtain ⟨y, hy⟩ := hrep dualOver inferInstance (tangentOver ξ) (kerPoint_of_dPhiPic L ξ hξ)
      refine ⟨y.left ≫ e.hom.left, ?_⟩
      rw [Category.assoc, ← Over.comp_left, ← he, ← Over.comp_left, hy]
      rfl
  · obtain ⟨y, hy⟩ := hrep (𝟙_ _) (by change IsFinite (𝟙 _); infer_instance) η[X] (by
      have := kerPoint_one L (T := 𝟙_ (Over (Spec (.of ℂ)))) (X := X)
      rwa [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp] at this)
    exact ⟨y, hy⟩
  · have hfin : IsFinite (Z ⊗ Z).hom := by
      change IsFinite (pullback.fst Z.hom Z.hom ≫ Z.hom); infer_instance
    obtain ⟨y, hy⟩ := hrep (Z ⊗ Z) hfin ((iv ⊗ₘ iv) ≫ μ[X]) (by
      rw [← lift_fst_comp_snd_comp, ← Hom.mul_def]
      exact kerPoint_mul L (kerPoint_comp L _ hZ) (kerPoint_comp L _ hZ))
    exact ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := hrep Z hZf (iv ≫ ι[X]) (by
      rw [← Hom.inv_def]; exact kerPoint_inv L hZ)
    exact ⟨y, hy⟩

set_option linter.overlappingInstances false in
/-- **`TangentKernelZeroPic` from `KernelLocus`** (Cartier, Stacks 047N, at the end). -/
theorem tangentKernelZeroPic_of_kernelLocus [IsProper X.hom]
    (h : KernelLocus L) : TangentKernelZeroPic L :=
  tangentKernelZeroPic_of_kernelGroupScheme L (kernelGroupScheme_of_kernelLocus L h)


/-! ### Only the origin matters

A copy of Stacks' private `AlgebraicGeometry.groupObjectOfFactors` (GroupScheme/Subgroups/Defs.lean,
lines 78–149), renamed `KL.grpObjOfFactors`: a mono into a group object through which `η`, `μ`,
`ι` factor is a group object. -/

universe u

/-- A monomorphism into a group object carries a group-object structure as soon as the identity,
the multiplication and the inverse factor through it. -/
@[instance_reducible]
def grpObjOfFactors {C : Type u} [Category C] [CartesianMonoidalCategory C]
    (G : Grp C) (H : C) (j : H ⟶ G.X)
    [Mono j] (e : 𝟙_ C ⟶ H) (m : H ⊗ H ⟶ H) (i : H ⟶ H)
    (he : e ≫ j = η[G.X])
    (hm : m ≫ j = (j ⊗ₘ j) ≫ μ[G.X])
    (hi : i ≫ j = j ≫ ι[G.X]) : GrpObj H := by
  letI : MonObj H :=
    { one := e
      mul := m
      one_mul := by
        apply (cancel_mono j).1
        calc
          (e ▷ H ≫ m) ≫ j = (e ▷ H) ≫ (j ⊗ₘ j) ≫ μ[G.X] := by rw [Category.assoc, hm]
          _ = (η[G.X] ⊗ₘ j) ≫ μ[G.X] := by rw [whiskerRight_comp_tensorHom_assoc, he]
          _ = (λ_ H).hom ≫ j := MonObj.one_mul_hom j
      mul_one := by
        apply (cancel_mono j).1
        calc
          (H ◁ e ≫ m) ≫ j = (H ◁ e) ≫ (j ⊗ₘ j) ≫ μ[G.X] := by rw [Category.assoc, hm]
          _ = (j ⊗ₘ η[G.X]) ≫ μ[G.X] := by rw [whiskerLeft_comp_tensorHom_assoc, he]
          _ = (ρ_ H).hom ≫ j := MonObj.mul_one_hom j
      mul_assoc := by
        apply (cancel_mono j).1
        calc
          (m ▷ H ≫ m) ≫ j = (m ▷ H) ≫ (j ⊗ₘ j) ≫ μ[G.X] := by rw [Category.assoc, hm]
          _ = (m ≫ j ⊗ₘ j) ≫ μ[G.X] := by rw [whiskerRight_comp_tensorHom_assoc]
          _ = ((j ⊗ₘ j) ≫ μ[G.X] ⊗ₘ j) ≫ μ[G.X] := by rw [hm]
          _ = ((j ⊗ₘ j) ⊗ₘ j) ≫ (μ[G.X] ▷ G.X) ≫ μ[G.X] := by
            rw [← tensorHom_comp_whiskerRight_assoc]
          _ = ((j ⊗ₘ j) ⊗ₘ j) ≫ ((α_ G.X G.X G.X).hom ≫ (G.X ◁ μ[G.X]) ≫ μ[G.X]) := by
            rw [MonObj.mul_assoc]
          _ = ((α_ H H H).hom ≫ (j ⊗ₘ (j ⊗ₘ j))) ≫ (G.X ◁ μ[G.X]) ≫ μ[G.X] := by
            simp [Category.assoc]
          _ = ((α_ H H H).hom ≫ (j ⊗ₘ ((j ⊗ₘ j) ≫ μ[G.X]))) ≫ μ[G.X] := by
            simpa [Category.assoc] using congrArg (fun f => (α_ H H H).hom ≫ f ≫ μ[G.X])
              (tensorHom_comp_whiskerLeft j (j ⊗ₘ j) μ[G.X])
          _ = ((α_ H H H).hom ≫ (j ⊗ₘ (m ≫ j))) ≫ μ[G.X] := by rw [← hm]
          _ = ((α_ H H H).hom ≫ (H ◁ m) ≫ (j ⊗ₘ j)) ≫ μ[G.X] := by
            simpa [Category.assoc] using congrArg (fun f => (α_ H H H).hom ≫ f ≫ μ[G.X])
              (whiskerLeft_comp_tensorHom j m j).symm
          _ = ((α_ H H H).hom ≫ (H ◁ m) ≫ m) ≫ j := by
            simpa [Category.assoc] using
              congrArg (fun f => ((α_ H H H).hom ≫ (H ◁ m)) ≫ f) hm.symm }
  letI : IsMonHom j := ⟨he, hm⟩
  letI : GrpObj H :=
    { toMonObj := inferInstance
      inv := i
      left_inv := by
        apply (cancel_mono j).1
        calc
          (lift i (𝟙 H) ≫ m) ≫ j = lift i (𝟙 H) ≫ (j ⊗ₘ j) ≫ μ[G.X] := by
            rw [Category.assoc, hm]
          _ = lift (i ≫ j) ((𝟙 H) ≫ j) ≫ μ[G.X] := by
            simp
          _ = j ≫ (lift ι[G.X] (𝟙 G.X) ≫ μ[G.X]) := by
            simp only [hi, Category.id_comp]
            simp
          _ = (toUnit H ≫ e) ≫ j := by rw [GrpObj.left_inv]; simp [he]
      right_inv := by
        apply (cancel_mono j).1
        calc
          (lift (𝟙 H) i ≫ m) ≫ j = lift (𝟙 H) i ≫ (j ⊗ₘ j) ≫ μ[G.X] := by
            rw [Category.assoc, hm]
          _ = lift ((𝟙 H) ≫ j) (i ≫ j) ≫ μ[G.X] := by
            simp
          _ = j ≫ (lift (𝟙 G.X) ι[G.X] ≫ μ[G.X]) := by
            simp only [hi, Category.id_comp]
            simp
          _ = (toUnit H ≫ e) ≫ j := by rw [GrpObj.right_inv]; simp [he] }
  exact inferInstance


/-- **A `T`-point concentrated at the origin**: every `ℂ`-point of `T` goes to `1`. -/
def AtOrigin {T : Over (Spec (.of ℂ))} (x : T ⟶ X) : Prop :=
  ∀ p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T, p ≫ x = 1

omit [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem eta_eq_one : η[X] = (1 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) := by
  rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

omit [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem atOrigin_one {T : Over (Spec (.of ℂ))} : AtOrigin (1 : T ⟶ X) := fun p =>
  MonObj.comp_one p

omit [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem atOrigin_mul {T : Over (Spec (.of ℂ))} {a b : T ⟶ X} (ha : AtOrigin a)
    (hb : AtOrigin b) : AtOrigin (a * b) := fun p => by
  rw [MonObj.comp_mul, ha p, hb p, mul_one]

omit [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem atOrigin_inv {T : Over (Spec (.of ℂ))} {a : T ⟶ X} (ha : AtOrigin a) :
    AtOrigin a⁻¹ := fun p => by
  rw [GrpObj.comp_inv, ha p, inv_one]

omit [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem atOrigin_comp {T T' : Over (Spec (.of ℂ))} (c : T' ⟶ T) {a : T ⟶ X}
    (ha : AtOrigin a) : AtOrigin (c ≫ a) := fun p => by
  rw [← Category.assoc, ha]

/-- The only `ℂ`-point of `Spec ℂ[ε]` over `ℂ` is the closed point. -/
theorem left_eq_dualClosedPoint (p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ dualOver) :
    p.left = dualClosedPoint := by
  have hw : p.left ≫ dualStructure = 𝟙 _ := Over.w p
  obtain ⟨φ, hφ⟩ := Spec.map_surjective p.left
  rw [← hφ] at hw ⊢
  have h1 : CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)) ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hw, Spec.map_id]
    rfl
  have hinl : ∀ a : ℂ, φ.hom (TrivSqZeroExt.inl a) = a := fun a => by
    have := congrArg (fun k => k.hom a) h1
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using this
  have hinr : ∀ b : ℂ, φ.hom (TrivSqZeroExt.inr b) = 0 := fun b => by
    have h2 : φ.hom (TrivSqZeroExt.inr b) ^ 2 = 0 := by
      rw [pow_two, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  change φ.hom x = TrivSqZeroExt.fst x
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, map_add, hinl, hinr, add_zero]
  simp

omit [Stacks.Ample.IsInvertibleModule X.left L] [LocallyOfFiniteType X.hom] in
theorem atOrigin_tangentOver (ξ : TangentVector X) : AtOrigin (tangentOver ξ) := fun p => by
  rw [← eta_eq_one]
  ext1
  rw [Over.comp_left, left_eq_dualClosedPoint p]
  exact ξ.origin

/-- **Named (narrowest, local at the origin): the germ of `K(L)` at `0` is represented on finite
`ℂ`-schemes.** A finite `ℂ`-scheme `Z` with a monomorphism `iv : Z → X` over `ℂ`, concentrated at
the origin, itself a `Z`-point of `K(L)`, through which every `T`-point of `K(L)` concentrated at
the origin factors (`T` finite over `ℂ`). No gluing, no other point of `K(L)`, no closed immersion.
Construction: `Spec (A_g ⧸ (I + I^∨))`, `I`, `I^∨` the entries of the (column) kernel models
`exists_away_kernelModel` of the Mumford bundle and of its dual at `0` (`r = 1` there), `g`
chosen so that `D(g) ∩ K(L) = {0}` (`K(L)` finite). -/
def KernelLocusOrigin : Prop :=
  ∃ (Z : Over (Spec (.of ℂ))) (iv : Z ⟶ X) (_ : Mono iv) (_ : IsFinite Z.hom),
    AtOrigin iv ∧ KerPoint L iv ∧
    ∀ (T : Over (Spec (.of ℂ))) (_ : IsFinite T.hom) (x : T ⟶ X), KerPoint L x → AtOrigin x →
      ∃ y : T ⟶ Z, y ≫ iv = x

omit [LocallyOfFiniteType X.hom] in
/-- **`KernelLocusOrigin` gives the kernel group scheme** (the germ of `K(L)` at `0`), through the
copied factorization criterion. -/
theorem kernelGroupScheme_of_kernelLocusOrigin (h : KernelLocusOrigin L) :
    KernelGroupScheme L := by
  obtain ⟨Z, iv, hmono, hfin, hZ0, hZ, hrep⟩ := h
  have hfin2 : IsFinite (Z ⊗ Z).hom := by
    change IsFinite (pullback.fst Z.hom Z.hom ≫ Z.hom); infer_instance
  obtain ⟨e, he⟩ := hrep (𝟙_ _) (by change IsFinite (𝟙 _); infer_instance) η[X]
    (by rw [eta_eq_one]; exact kerPoint_one L) (by rw [eta_eq_one]; exact atOrigin_one)
  obtain ⟨m, hm⟩ := hrep (Z ⊗ Z) hfin2 ((iv ⊗ₘ iv) ≫ μ[X])
    (by
      rw [← lift_fst_comp_snd_comp, ← Hom.mul_def]
      exact kerPoint_mul L (kerPoint_comp L _ hZ) (kerPoint_comp L _ hZ))
    (by
      rw [← lift_fst_comp_snd_comp, ← Hom.mul_def]
      exact atOrigin_mul (atOrigin_comp _ hZ0) (atOrigin_comp _ hZ0))
  obtain ⟨i, hi⟩ := hrep Z hfin (iv ≫ ι[X])
    (by rw [← Hom.inv_def]; exact kerPoint_inv L hZ)
    (by rw [← Hom.inv_def]; exact atOrigin_inv hZ0)
  let : GrpObj Z := grpObjOfFactors (Grp.mk X) Z iv e m i he hm hi
  refine ⟨Z, this, hfin, iv.left, Over.w iv, fun ξ hξ => ?_⟩
  obtain ⟨y, hy⟩ := hrep dualOver inferInstance (tangentOver ξ) (kerPoint_of_dPhiPic L ξ hξ)
    (atOrigin_tangentOver ξ)
  exact ⟨y.left, by rw [← Over.comp_left, hy]; rfl⟩

/-- **`TangentKernelZeroPic` from the germ of `K(L)` at `0`** (Cartier at the end). -/
theorem tangentKernelZeroPic_of_kernelLocusOrigin (h : KernelLocusOrigin L) :
    TangentKernelZeroPic L :=
  tangentKernelZeroPic_of_kernelGroupScheme L (kernelGroupScheme_of_kernelLocusOrigin L h)


/-! ### `KernelLocusOrigin` from a chart model at the origin -/

/-- `Spec B` as an object over `ℂ`. -/
noncomputable abbrev specOver (B : Type) [CommRing B] [Algebra ℂ B] : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))

theorem specMap_algHom_comp {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (ψ : A →ₐ[ℂ] B) :
    Spec.map (CommRingCat.ofHom (ψ : A →+* B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]

theorem specMap_algebraMap_self :
    Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 (Spec (.of ℂ)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- `Spec ψ` over `ℂ`. -/
noncomputable def specOverHom {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (ψ : A →ₐ[ℂ] B) : specOver B ⟶ specOver A :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ : A →+* B))) (specMap_algHom_comp ψ)

/-- A morphism `Spec B → Spec A` over `ℂ` is `Spec ψ` for a `ℂ`-algebra map `ψ`. -/
theorem exists_algHom_of_over {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : Spec (.of B) ⟶ Spec (.of A))
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) :
    ∃ ψ : A →ₐ[ℂ] B, f = Spec.map (CommRingCat.ofHom (ψ : A →+* B)) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have h1 : CommRingCat.ofHom (algebraMap ℂ A) ≫ φ = CommRingCat.ofHom (algebraMap ℂ B) := by
    apply Spec.map_injective; rw [Spec.map_comp, hf]
  exact ⟨{ toRingHom := φ.hom, commutes' := fun r => congrArg (fun k => k.hom r) h1 }, rfl⟩

/-- A `ℂ`-point of `Spec B` is `Spec φ` for a `ℂ`-algebra map `φ : B → ℂ`. -/
theorem exists_algHom_of_point {B : Type} [CommRing B] [Algebra ℂ B]
    (p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ specOver B) :
    ∃ φ : B →ₐ[ℂ] ℂ, p.left = Spec.map (CommRingCat.ofHom (φ : B →+* ℂ)) :=
  exists_algHom_of_over p.left ((Over.w p).trans specMap_algebraMap_self.symm)

/-- The `ℂ`-point `Spec φ` of `Spec B`. -/
noncomputable def pointOver {B : Type} [CommRing B] [Algebra ℂ B] (φ : B →ₐ[ℂ] ℂ) :
    𝟙_ (Over (Spec (.of ℂ))) ⟶ specOver B :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : B →+* ℂ)))
    ((specMap_algHom_comp φ).trans specMap_algebraMap_self)

/-- The `Spec B`-point `Spec ψ ≫ j` of `X`, for a chart `j : Spec A → X` over `ℂ`. -/
noncomputable def chartPoint {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (j : Spec (.of A) ⟶ X.left) (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (ψ : A →ₐ[ℂ] B) : specOver B ⟶ X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ : A →+* B)) ≫ j) (by
    rw [Category.assoc, hj]; exact specMap_algHom_comp ψ)

/-- **Named (the chart model at `0`).** An open chart `j : Spec A → X` over `ℂ` with a point `ψ₀`
at the origin, and an ideal `I` (the entries of the column kernel model `D` of the Mumford bundle
at `0`, `exists_away_kernelModel`, `r = 1`) such that `A ⧸ I` is finite over `ℂ`, `ψ₀` is the only
`ℂ`-point of `V(I)` (`D(g) ∩ K(L) = {0}`, `K(L)` finite, `hi_fibreBundle_eq_zero`), and for every
finite `ℂ`-algebra `B` and `ψ : A → B` concentrated at `ψ₀`, `ψ` is a `K(L)`-point iff `ψ(I) = 0`
(P3: `H⁰(M_B) ≅ ker ψ(D)`, trivial iff that kernel is free of rank `1`). -/
def OriginModel : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (j : Spec (.of A) ⟶ X.left)
    (_ : IsOpenImmersion j) (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (I : Ideal A) (ψ0 : A →ₐ[ℂ] ℂ),
    Spec.map (CommRingCat.ofHom (ψ0 : A →+* ℂ)) ≫ j = η[X].left ∧
    Module.Finite ℂ (A ⧸ I) ∧
    (∀ φ : A →ₐ[ℂ] ℂ, (∀ a ∈ I, φ a = 0) → φ = ψ0) ∧
    ∀ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Module.Finite ℂ B) (ψ : A →ₐ[ℂ] B),
      (∀ p : B →ₐ[ℂ] ℂ, p.comp ψ = ψ0) →
        (KerPoint L (chartPoint j hj ψ) ↔ ∀ a ∈ I, ψ a = 0)

omit [Stacks.Ample.IsInvertibleModule X.left L] [LocallyOfFiniteType X.hom] in
theorem atOrigin_chartPoint {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (j : Spec (.of A) ⟶ X.left) (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (ψ0 : A →ₐ[ℂ] ℂ) (h0 : Spec.map (CommRingCat.ofHom (ψ0 : A →+* ℂ)) ≫ j = η[X].left)
    (ψ : A →ₐ[ℂ] B) (hc : ∀ p : B →ₐ[ℂ] ℂ, p.comp ψ = ψ0) : AtOrigin (chartPoint j hj ψ) :=
  fun p => by
    obtain ⟨φ, hφ⟩ := exists_algHom_of_point p
    rw [← eta_eq_one]
    ext1
    rw [Over.comp_left, hφ, ← h0, ← hc φ]
    change Spec.map _ ≫ Spec.map _ ≫ j = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl

omit [LocallyOfFiniteType X.hom] in
/-- **`KernelLocusOrigin` from the chart model**: `Z = Spec (A ⧸ I)`; a finite `T`-point at the
origin is `Spec ψ ≫ j` (`T ≅ Spec Γ(T)`, all points of `T` go to `0 ∈ j(Spec A)`), and factors
through `Z` by P3. -/
theorem kernelLocusOrigin_of_originModel (h : OriginModel L) : KernelLocusOrigin L := by
  obtain ⟨A, _, _, j, _, hj, I, ψ0, h0, hfinI, huniq, hmodel⟩ := h
  let Z := specOver (A ⧸ I)
  let iv : Z ⟶ X := chartPoint j hj (Ideal.Quotient.mkₐ ℂ I)
  have hconc : ∀ p : A ⧸ I →ₐ[ℂ] ℂ, p.comp (Ideal.Quotient.mkₐ ℂ I) = ψ0 := fun p =>
    huniq _ fun a ha => by simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
  refine ⟨Z, iv, ?_, ?_, atOrigin_chartPoint j hj ψ0 h0 _ hconc,
    (hmodel (A ⧸ I) _ _ hfinI _ hconc).2 fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha, ?_⟩
  · have : Mono (Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mkₐ ℂ I : A →ₐ[ℂ] A ⧸ I) : A →+* A ⧸ I)) ≫ j) := by
      have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mkₐ ℂ I : A →ₐ[ℂ] A ⧸ I) : A →+* A ⧸ I))) :=
        IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
      infer_instance
    have : Mono iv.left := this
    exact Over.mono_of_mono_left iv
  · change IsFinite (Spec.map _)
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 hfinI
  · intro T hT x hx hx0
    have : IsAffine T.left := isAffine_of_isAffineHom T.hom
    let B := Γ(T.left, ⊤)
    let : Algebra ℂ B := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ T.hom.appTop).hom.toAlgebra
    have hfinB : Module.Finite ℂ B := by
      have hfin : RingHom.Finite (T.hom.appTop).hom := T.hom.finite_appTop
      rw [← RingHom.finite_respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of ℂ)).inv] at hfin
      exact hfin
    have hT : T.left.isoSpec.inv ≫ T.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
      rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      rfl
    let eT : specOver B ≅ T := Over.isoMk T.left.isoSpec.symm hT
    let x' := eT.hom ≫ x
    have hx'0 : AtOrigin x' := atOrigin_comp _ hx0
    have : IsArtinianRing B := isArtinian_of_tower ℂ inferInstance
    have : Algebra.FiniteType ℂ B := inferInstance
    have hrange : Set.range x'.left.base ⊆ Set.range j.base := by
      rintro _ ⟨t, rfl⟩
      have : t.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime t.asIdeal
      obtain ⟨p, hp⟩ := KLSeesaw.exists_algHom_of_isMaximal t.asIdeal
      have hker : RingHom.ker (p : B →+* ℂ) = t.asIdeal :=
        (Ideal.IsMaximal.eq_of_le inferInstance (RingHom.ker_ne_top _)
          (fun y hy => hp y hy)).symm
      have hpt : t = (Spec.map (CommRingCat.ofHom (p : B →+* ℂ))).base
          (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ) := by
        apply PrimeSpectrum.ext
        change t.asIdeal = Ideal.comap (p : B →+* ℂ) ⊥
        rw [← RingHom.ker_eq_comap_bot, hker]
      have h1 := hx'0 (pointOver p)
      have h2 : Spec.map (CommRingCat.ofHom (p : B →+* ℂ)) ≫ x'.left =
          Spec.map (CommRingCat.ofHom (ψ0 : A →+* ℂ)) ≫ j := by
        rw [h0, eta_eq_one, ← h1]; rfl
      obtain ⟨pt, hpt'⟩ : ∃ pt : Spec (.of ℂ),
          t = (Spec.map (CommRingCat.ofHom (p : B →+* ℂ))).base pt := ⟨_, hpt⟩
      have h3 := congrArg (fun k : Spec (.of ℂ) ⟶ X.left => k.base pt) h2
      simp only [Scheme.Hom.comp_apply] at h3
      exact ⟨_, hpt' ▸ h3.symm⟩
    let f := IsOpenImmersion.lift j x'.left hrange
    have hf : f ≫ j = x'.left := IsOpenImmersion.lift_fac _ _ _
    have hfo : f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
      rw [← hj, ← Category.assoc, hf]; exact Over.w x'
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_over f hfo
    have hx'eq : x' = chartPoint j hj ψ := by
      ext1; change x'.left = Spec.map _ ≫ j; rw [← hψ, hf]
    have hcψ : ∀ p : B →ₐ[ℂ] ℂ, p.comp ψ = ψ0 := by
      intro p
      have h1 := hx'0 (pointOver p)
      have h2 : Spec.map (CommRingCat.ofHom ((p.comp ψ : A →ₐ[ℂ] ℂ) : A →+* ℂ)) ≫ j =
          Spec.map (CommRingCat.ofHom (ψ0 : A →+* ℂ)) ≫ j := by
        rw [h0, eta_eq_one, ← h1, hx'eq]
        change _ = Spec.map _ ≫ Spec.map _ ≫ j
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      have h3 := Spec.map_injective ((cancel_mono j).1 h2)
      ext a
      exact congrArg (fun k => k.hom a) h3
    have hI := (hmodel B _ _ hfinB ψ hcψ).1 (by rw [← hx'eq]; exact kerPoint_comp L eT.hom hx)
    let ψb : A ⧸ I →ₐ[ℂ] B := Ideal.Quotient.liftₐ I ψ hI
    refine ⟨eT.inv ≫ specOverHom ψb, ?_⟩
    have hy : specOverHom ψb ≫ iv = x' := by
      rw [hx'eq]
      ext1
      change Spec.map _ ≫ Spec.map _ ≫ j = Spec.map _ ≫ j
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    rw [Category.assoc, hy, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **`TangentKernelZeroPic` from the chart model at `0`.** -/
theorem tangentKernelZeroPic_of_originModel (h : OriginModel L) : TangentKernelZeroPic L :=
  tangentKernelZeroPic_of_kernelLocusOrigin L (kernelLocusOrigin_of_originModel L h)


/-! ### pieces of `OriginModel` -/

omit [LocallyOfFiniteType X.hom] in
/-- **(a) `KerPoint` is an isomorphism of pullbacks** (`picardClass_eq_iff`, scheme spelling via
`ProjectiveBundleQuotients.pullbackIso`). -/
theorem kerPoint_iff {T : Over (Spec (.of ℂ))} (x : T ⟶ X) :
    KerPoint L x ↔ Nonempty ((Scheme.Modules.pullback (snd T X * (fst T X ≫ x)).left).obj L ≅
      (Scheme.Modules.pullback (snd T X).left).obj L) := by
  unfold KerPoint Stacks.SheafOfModules.pullbackPicardClass
  refine (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).trans
    ⟨fun ⟨e⟩ => ⟨(Stacks.ProjectiveBundleQuotients.pullbackIso _).app L ≪≫ e ≪≫
      ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app L).symm⟩,
     fun ⟨e⟩ => ⟨((Stacks.ProjectiveBundleQuotients.pullbackIso _).app L).symm ≪≫ e ≪≫
      (Stacks.ProjectiveBundleQuotients.pullbackIso _).app L⟩⟩

/-- **(d), the algebra**: for a finite `ℂ`-algebra `B` and a column `D`, if the kernel of
`D : B → B^β` is `≅ B` (as `B`-modules), then `D = 0`. -/
theorem column_eq_zero_of_ker_equiv {B : Type} [CommRing B] [Algebra ℂ B] [Module.Finite ℂ B]
    {β : ℕ} (D : Matrix (Fin β) (Fin 1) B)
    (e : LinearMap.ker (Matrix.mulVecLin D) ≃ₗ[B] B) : ∀ i, D i 0 = 0 := by
  let K := (LinearMap.ker (Matrix.mulVecLin D)).restrictScalars ℂ
  have h1 : Module.finrank ℂ K = Module.finrank ℂ (Fin 1 → B) := by
    rw [Module.finrank_pi_fintype, Fintype.sum_unique]
    exact (e.restrictScalars ℂ).finrank_eq
  have htop : K = ⊤ := Submodule.eq_top_of_finrank_eq h1
  have hv : Pi.single (0 : Fin 1) (1 : B) ∈ LinearMap.ker (Matrix.mulVecLin D) := by
    have : Pi.single (0 : Fin 1) (1 : B) ∈ K := htop ▸ Submodule.mem_top
    exact this
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hv
  intro i
  simpa using congrFun hv i

/-- **(c), the algebra**: a column vanishing under `ψ` has `(1)` in its kernel. -/
theorem one_mem_ker_of_column {B : Type} [CommRing B] {β : ℕ} (D : Matrix (Fin β) (Fin 1) B)
    (hD : ∀ i, D i 0 = 0) : (fun _ => (1 : B)) ∈ LinearMap.ker (Matrix.mulVecLin D) := by
  rw [LinearMap.mem_ker]
  ext i
  simp [Matrix.mulVec, dotProduct, hD]


/-! ### shared bookkeeping -/

section Mon

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- `D ⊗ B ≅ 𝟙`, `A ⊗ D ≅ 𝟙` give `A ≅ B`. -/
noncomputable def isoOfTensorUnit {A B D : C} (e1 : D ⊗ B ≅ 𝟙_ C) (e2 : A ⊗ D ≅ 𝟙_ C) : A ≅ B :=
  (ρ_ A).symm ≪≫ whiskerLeftIso A e1.symm ≪≫ (α_ A D B).symm ≪≫ whiskerRightIso e2 B ≪≫ λ_ B

/-- `A ≅ B`, `B ⊗ D ≅ 𝟙` give `A ⊗ D ≅ 𝟙`. -/
noncomputable def tensorUnitOfIso {A B D : C} (e : A ≅ B) (e3 : B ⊗ D ≅ 𝟙_ C) : A ⊗ D ≅ 𝟙_ C :=
  whiskerRightIso e D ≪≫ e3

/-- `D ⊗ B ≅ 𝟙` gives `B ⊗ D ≅ 𝟙` when `- ⊗ B` is fully faithful. -/
noncomputable def swapTensorUnit {B D : C} [(tensorRight B).Full] [(tensorRight B).Faithful]
    (e1 : D ⊗ B ≅ 𝟙_ C) : B ⊗ D ≅ 𝟙_ C :=
  (tensorRight B).preimageIso (α_ B D B ≪≫ whiskerLeftIso B e1 ≪≫ ρ_ B ≪≫ (λ_ B).symm)

end Mon

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
theorem isFiniteLocallyFree_L :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L := by
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hL1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1

/-- `f^* L^∨ ⊗ f^* L ≅ 𝒪`. -/
noncomputable def pullbackDualTensorIso {Y : Scheme.{0}} (f : Y ⟶ X.left) :
    tens Y ((Scheme.Modules.pullback f).obj (Stacks.Duality.dualModule L))
      ((Scheme.Modules.pullback f).obj L) ≅ SheafOfModules.unit Y.ringCatSheaf :=
  (KL.pullbackTensIso f _ L).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (dualTensorSelfIso X.left L (isFiniteLocallyFree_L L)) ≪≫
    Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso f

omit [GrpObj X] [LocallyOfFiniteType X.hom] in
/-- **Triviality criterion**: for `f, g : Y → X`, `f^* L ≅ g^* L` iff `f^* L ⊗ g^* L^∨ ≅ 𝒪`. -/
theorem nonempty_iso_iff_tens {Y : Scheme.{0}} (f g : Y ⟶ X.left) :
    Nonempty ((Scheme.Modules.pullback f).obj L ≅ (Scheme.Modules.pullback g).obj L) ↔
      Nonempty (tens Y ((Scheme.Modules.pullback f).obj L)
        ((Scheme.Modules.pullback g).obj (Stacks.Duality.dualModule L)) ≅
          SheafOfModules.unit Y.ringCatSheaf) := by
  have e1 := pullbackDualTensorIso L g
  have : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback g).obj L) :=
    isInvertible_pullbackObj g L
  have : (@MonoidalCategory.tensorRight _ _ (monY Y)
      ((Scheme.Modules.pullback g).obj L)).IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence Y.presheaf
      Y.ringCatSheaf.property _
  constructor
  · rintro ⟨e⟩
    exact ⟨@tensorUnitOfIso _ _ (monY Y) _ _ _ e
        (@swapTensorUnit _ _ (monY Y) _ _ inferInstance inferInstance e1)⟩
  · rintro ⟨e2⟩
    exact ⟨@isoOfTensorUnit _ _ (monY Y) _ _ _ e1 e2⟩

omit [LocallyOfFiniteType X.hom] in
/-- **(a') `KerPoint` as triviality of `(snd·(fst≫x))^* L ⊗ snd^* L^∨`.** -/
theorem kerPoint_iff_tens {T : Over (Spec (.of ℂ))} (x : T ⟶ X) :
    KerPoint L x ↔ Nonempty (tens (T ⊗ X).left
      ((Scheme.Modules.pullback (snd T X * (fst T X ≫ x)).left).obj L)
      ((Scheme.Modules.pullback (snd T X).left).obj (Stacks.Duality.dualModule L)) ≅
        SheafOfModules.unit (T ⊗ X).left.ringCatSheaf) :=
  (kerPoint_iff L x).trans (nonempty_iso_iff_tens L _ _)


/-- **The family `Q = (p₂·p₁)^* L ⊗ p₂^* L^∨` on `X × X`**, over the first factor. -/
noncomputable def familyQ : (X ⊗ X).left.Modules :=
  tens _ ((Scheme.Modules.pullback (snd X X * fst X X).left).obj L)
    ((Scheme.Modules.pullback (snd X X).left).obj (Stacks.Duality.dualModule L))

omit [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem whisker_comp_mul {T : Over (Spec (.of ℂ))} (x : T ⟶ X) :
    (lift (fst T X ≫ x) (snd T X)).left ≫ (snd X X * fst X X).left =
      (snd T X * (fst T X ≫ x)).left := by
  rw [← Over.comp_left, MonObj.comp_mul, lift_fst, lift_snd]

omit [GrpObj X] [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem whisker_comp_snd {T : Over (Spec (.of ℂ))} (x : T ⟶ X) :
    (lift (fst T X ≫ x) (snd T X)).left ≫ (snd X X).left = (snd T X).left := by
  rw [← Over.comp_left, lift_snd]

/-- **`(x × 𝟙)^* Q` is the `KerPoint` bundle.** -/
noncomputable def pullbackFamilyQIso {T : Over (Spec (.of ℂ))} (x : T ⟶ X) :
    (Scheme.Modules.pullback (lift (fst T X ≫ x) (snd T X)).left).obj (familyQ L) ≅
      tens (T ⊗ X).left ((Scheme.Modules.pullback (snd T X * (fst T X ≫ x)).left).obj L)
        ((Scheme.Modules.pullback (snd T X).left).obj (Stacks.Duality.dualModule L)) :=
  KL.pullbackTensIso _ _ _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨(T ⊗ X).left.toRingedSpace.presheaf, (T ⊗ X).left.toRingedSpace.IsSheaf⟩).mapIso
        (KLSeesaw.pbIso _ _ _ (whisker_comp_mul x) L)).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨(T ⊗ X).left.toRingedSpace.presheaf, (T ⊗ X).left.toRingedSpace.IsSheaf⟩).obj _).mapIso
        (KLSeesaw.pbIso _ _ _ (whisker_comp_snd x) _)

omit [LocallyOfFiniteType X.hom] in
/-- **`KerPoint x` iff `(x × 𝟙)^* Q` is trivial.** -/
theorem kerPoint_iff_familyQ {T : Over (Spec (.of ℂ))} (x : T ⟶ X) :
    KerPoint L x ↔ Nonempty ((Scheme.Modules.pullback (lift (fst T X ≫ x) (snd T X)).left).obj
      (familyQ L) ≅ SheafOfModules.unit (T ⊗ X).left.ringCatSheaf) :=
  (kerPoint_iff_tens L x).trans
    ⟨fun ⟨e⟩ => ⟨pullbackFamilyQIso L x ≪≫ e⟩, fun ⟨e⟩ => ⟨(pullbackFamilyQIso L x).symm ≪≫ e⟩⟩


omit [GrpObj X] [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **`T × X` is the base change of the family `p₁ : X × X → X` along `x : T → X`.** -/
theorem isPullback_whisker {T : Over (Spec (.of ℂ))} (x : T ⟶ X) :
    IsPullback (lift (fst T X ≫ x) (snd T X)).left (fst T X).left (fst X X).left x.left := by
  have hright : IsPullback (snd X X).left (fst X X).left X.hom X.hom :=
    (IsPullback.of_hasPullback X.hom X.hom).flip
  have hbig : IsPullback ((lift (fst T X ≫ x) (snd T X)).left ≫ (snd X X).left) (fst T X).left
      X.hom (x.left ≫ X.hom) := by
    rw [← Over.comp_left, lift_snd, Over.w x]
    exact (IsPullback.of_hasPullback T.hom X.hom).flip
  refine IsPullback.of_right hbig ?_ hright
  rw [← Over.comp_left, ← Over.comp_left, lift_fst]


/-! ### (d) from the kernel-model isomorphisms -/

/-- The family `Q` over `Spec B` along `ψ`: `(x_ψ × 𝟙)^* Q` on `Spec B × X`. -/
noncomputable abbrev familyQAt {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (j : Spec (.of A) ⟶ X.left) (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (ψ : A →ₐ[ℂ] B) : (specOver B ⊗ X).left.Modules :=
  (Scheme.Modules.pullback (lift (fst (specOver B) X ≫ chartPoint j hj ψ)
    (snd (specOver B) X)).left).obj (familyQ L)

/-- `𝒪` on `Spec B × X`. -/
noncomputable abbrev unitAt (B : Type) [CommRing B] [Algebra ℂ B] : (specOver B ⊗ X).left.Modules :=
  SheafOfModules.unit (specOver B ⊗ X).left.ringCatSheaf

omit [LocallyOfFiniteType X.hom] in
/-- **(d)**: if `Γ(Q_B) ≅ ker ψ(D)` and `Γ(𝒪_{Spec B × X}) ≅ B` (as `B`-modules: the kernel
models of `Q` and of `𝒪`), a `K(L)`-point `ψ` kills the column `D`. -/
theorem column_zero_of_kerPoint {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] [Module.Finite ℂ B]
    (j : Spec (.of A) ⟶ X.left) (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (ψ : A →ₐ[ℂ] B) {β : ℕ} (D : Matrix (Fin β) (Fin 1) A)
    (eQ : letI := Stacks.Cech.sectionsModule (fst (specOver B) X).left (familyQAt L j hj ψ) ⊤
      Γ(familyQAt L j hj ψ, ⊤) ≃ₗ[B] LinearMap.ker (Matrix.mulVecLin (D.map (ψ : A →+* B))))
    (eO : letI := Stacks.Cech.sectionsModule (fst (specOver B) X).left (unitAt (X := X) B) ⊤
      Γ(unitAt (X := X) B, ⊤) ≃ₗ[B] B)
    (h : KerPoint L (chartPoint j hj ψ)) : ∀ i, ψ (D i 0) = 0 := by
  obtain ⟨e⟩ := (kerPoint_iff_familyQ L _).1 h
  have := column_eq_zero_of_ker_equiv (D.map (ψ : A →+* B))
    ((eQ.symm.trans (KLSeesaw.sectionsEquivOfIso (fst (specOver B) X).left e)).trans eO)
  intro i
  simpa using this i


omit [GrpObj X] [LocallyOfFiniteType X.hom] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- **`Spec B × X` is the base change of the chart family** `pullback p₁ Uv → Spec A₀` along
`φ : A₀ → B`, when `x = Spec φ ≫ Uv`. -/
theorem isPullback_chartFamily {A0 B : Type} [CommRing A0] [CommRing B] [Algebra ℂ B]
    (Uv : Spec (.of A0) ⟶ X.left) (φ : A0 →+* B) (x : specOver B ⟶ X)
    (hx : x.left = Spec.map (CommRingCat.ofHom φ) ≫ Uv) :
    IsPullback
      (pullback.lift (lift (fst (specOver B) X ≫ x) (snd (specOver B) X)).left
        ((fst (specOver B) X).left ≫ Spec.map (CommRingCat.ofHom φ)) (by
          rw [Category.assoc, ← hx, ← Over.comp_left, ← Over.comp_left, lift_fst]))
      (fst (specOver B) X).left (pullback.snd (fst X X).left Uv)
      (Spec.map (CommRingCat.ofHom φ)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_fst, ← hx]
  exact isPullback_whisker x


/-! ### The kernel model on a chart, with minimality

`KL.kernelModelMin_at`: Stacks' `exists_away_kernelModel` transported to an affine chart, keeping
the minimality `D i j ∈ y` (it gives `r = h⁰` at `y`). -/

open Matrix in
theorem kernelModelMin_at {S P : Scheme.{0}} (q : P ⟶ S) [IsProper q] [Flat q] (F : P.Modules)
    [Stacks.Ample.IsInvertibleModule P F] {A : Type} [CommRing A] [IsNoetherianRing A]
    (U : Spec (.of A) ⟶ S) (y : Spec (.of A)) :
    ∃ (g : A) (_ : g ∉ y.asIdeal) (r β : ℕ) (D : Matrix (Fin β) (Fin r) A)
      (_ : ∀ i j, D i j ∈ y.asIdeal)
      (Φ : ∀ {B : Type} [CommRing B] (φ : A →+* B) (_ : IsUnit (φ g)) {X' : Scheme.{0}}
          {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
          (_ : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ))),
          letI := Stacks.Cech.sectionsModule f'
            ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F))
                ⊤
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
  obtain ⟨g, hg, r, β, D, hD, Φ, hnat⟩ :=
    Stacks.AlgebraicGeometry.ProperFlatGlobalSections.exists_away_kernelModel f F0 hflat
      y.asIdeal
  exact ⟨g, hg, r, β, D, hD, Φ, hnat⟩


/-! ### The basis, on a piece of the stratum -/



/-- **(d) algebra, any number of columns**: if `ker (M : Bʳ → Bᵝ)` has `ℂ`-dimension
`r · dim B`, then `M = 0`. -/
theorem matrix_eq_zero_of_finrank_ker {B : Type} [CommRing B] [Algebra ℂ B] [Module.Finite ℂ B]
    {β r : ℕ} (M : Matrix (Fin β) (Fin r) B)
    (h : Module.finrank ℂ ((LinearMap.ker (Matrix.mulVecLin M)).restrictScalars ℂ) =
      r * Module.finrank ℂ B) : M = 0 := by
  let K := (LinearMap.ker (Matrix.mulVecLin M)).restrictScalars ℂ
  have h1 : Module.finrank ℂ K = Module.finrank ℂ (Fin r → B) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact h
  have htop : K = ⊤ := Submodule.eq_top_of_finrank_eq h1
  ext i k
  have hv : Pi.single k (1 : B) ∈ LinearMap.ker (Matrix.mulVecLin M) := by
    have : Pi.single k (1 : B) ∈ K := htop ▸ Submodule.mem_top
    exact this
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hv
  simpa using congrFun hv i

end KL
end AbelianPetri



/-! # `OriginModel L`: the chart model of `K(L)` at the origin 

Part A: algebra, squares, the kernel model packaged. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AbelianPetri
namespace KL

open InfBN

/-! ### Algebra -/

/-- If `ker M ≃ₗ[B] ker 0` for matrices over a finite `ℂ`-algebra `B`, then `M = 0`. -/
theorem matrix_eq_zero_of_ker_equiv {B : Type} [CommRing B] [Algebra ℂ B] [Module.Finite ℂ B]
    {β r : ℕ} (M M' : Matrix (Fin β) (Fin r) B) (hM' : M' = 0)
    (e : LinearMap.ker (Matrix.mulVecLin M) ≃ₗ[B] LinearMap.ker (Matrix.mulVecLin M')) :
    M = 0 := by
  subst hM'
  apply matrix_eq_zero_of_finrank_ker
  have h0 : Matrix.mulVecLin (0 : Matrix (Fin β) (Fin r) B) = 0 := LinearMap.ext fun w => by simp
  rw [h0, LinearMap.ker_zero] at e
  have e2 : (LinearMap.ker (Matrix.mulVecLin M)) ≃ₗ[B] (Fin r → B) := e.trans Submodule.topEquiv
  have h := (e2.restrictScalars ℂ).finrank_eq
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  exact h

/-- A function separating one `ℂ`-point from finitely many others. -/
theorem exists_sep {A : Type} [CommRing A] [Algebra ℂ A] (φ0 : A →ₐ[ℂ] ℂ)
    (S : Finset (A →ₐ[ℂ] ℂ)) (hS : φ0 ∉ S) : ∃ g : A, φ0 g ≠ 0 ∧ ∀ φ ∈ S, φ g = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert φ S hφ ih =>
    have h1 : φ0 ∉ S := fun h => hS (Finset.mem_insert_of_mem h)
    have h2 : φ ≠ φ0 := fun h => hS (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨g, hg, hgS⟩ := ih h1
    obtain ⟨a, ha⟩ : ∃ a, φ a ≠ φ0 a := by
      by_contra hc
      push Not at hc
      exact h2 (AlgHom.ext hc)
    refine ⟨g * (a - algebraMap ℂ A (φ a)), ?_, ?_⟩
    · rw [map_mul, map_sub, AlgHom.commutes]
      exact mul_ne_zero hg (sub_ne_zero.2 (Ne.symm ha))
    · intro ψ hψ
      rcases Finset.mem_insert.1 hψ with rfl | h
      · rw [map_mul, map_sub, AlgHom.commutes]
        simp
      · rw [map_mul, hgS ψ h, zero_mul]

/-- A finite type `ℂ`-algebra with at most one `ℂ`-point is finite over `ℂ`. -/
theorem finite_of_unique_point {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (h : ∀ φ ψ : R →ₐ[ℂ] ℂ, φ = ψ) : Module.Finite ℂ R := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℂ)
  have hmax : ∀ J1 J2 : Ideal R, J1.IsMaximal → J2.IsMaximal → J1 = J2 := by
    intro J1 J2 h1 h2
    have := h1
    have := h2
    obtain ⟨φ1, hφ1⟩ := KLSeesaw.exists_algHom_of_isMaximal J1
    obtain ⟨φ2, hφ2⟩ := KLSeesaw.exists_algHom_of_isMaximal J2
    have e1 : J1 = RingHom.ker (φ1 : R →+* ℂ) :=
      h1.eq_of_le (RingHom.ker_ne_top _) fun x hx => hφ1 x hx
    have e2 : J2 = RingHom.ker (φ2 : R →+* ℂ) :=
      h2.eq_of_le (RingHom.ker_ne_top _) fun x hx => hφ2 x hx
    rw [e1, e2, h φ1 φ2]
  have : Ring.KrullDimLE 0 R := Ring.KrullDimLE.mk₀ fun P hP => by
    obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
    have hj : P.jacobson = P := IsJacobsonRing.out inferInstance hP.isRadical
    have hMP : M ≤ P := by
      rw [← hj]
      exact le_sInf fun J hJ => (hmax M J hM hJ.2).le
    exact (le_antisymm hPM hMP) ▸ hM
  have : IsArtinianRing R := isArtinianRing_iff_krullDimLE_zero.2 inferInstance
  exact Module.finite_of_isArtinianRing ℂ R

/-! ### Squares -/

section Squares

variable (X : Over (Spec (.of ℂ)))

/-- **The fibre of `p₁ : T × X → T` over a `ℂ`-point `t` is `X`**, through `y ↦ (t, y)`. -/
theorem isPullback_fibre (T : Over (Spec (.of ℂ))) (t : 𝟙_ (Over (Spec (.of ℂ))) ⟶ T) :
    IsPullback (lift (toUnit X ≫ t) (𝟙 X)).left X.hom (fst T X).left t.left := by
  have hr : IsPullback (snd T X).left (fst T X).left X.hom T.hom :=
    (IsPullback.of_hasPullback T.hom X.hom).flip
  have h1 : (lift (toUnit X ≫ t) (𝟙 X)).left ≫ (fst T X).left = X.hom ≫ t.left := by
    rw [← Over.comp_left, lift_fst, Over.comp_left, KLBaseChange.toUnit_left]
  refine IsPullback.of_right ?_ h1 hr
  have h2 : (lift (toUnit X ≫ t) (𝟙 X)).left ≫ (snd T X).left = 𝟙 X.left := by
    rw [← Over.comp_left, lift_snd, Over.id_left]
  have h3 : t.left ≫ T.hom = 𝟙 _ := Over.w t
  rw [h2, h3]
  have : IsIso (𝟙 (𝟙_ (Over (Spec (.of ℂ)))).left) := IsIso.id _
  have : IsIso (𝟙 X.left) := IsIso.id _
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The `ℂ`-point `Spec φ ≫ Uv` of `X`, for a chart `Uv : Spec A₀ → X` over `ℂ`. -/
noncomputable def chartPt {A0 : Type} [CommRing A0] [Algebra ℂ A0] (Uv : Spec (.of A0) ⟶ X.left)
    (hU : Uv ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A0))) (φ : A0 →ₐ[ℂ] ℂ) :
    𝟙_ (Over (Spec (.of ℂ))) ⟶ X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : A0 →+* ℂ)) ≫ Uv) (by
    rw [Category.assoc, KLSeesaw.chart_cond X Uv hU φ]; rfl)

/-- **The fibre of the chart family** `pullback p₁ Uv → Spec A₀` over a `ℂ`-point is `X`. -/
theorem isPullback_chartPt {A0 : Type} [CommRing A0] (Uv : Spec (.of A0) ⟶ X.left) (φ : A0 →+* ℂ)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (ha : a.left = Spec.map (CommRingCat.ofHom φ) ≫ Uv) :
    IsPullback
      (pullback.lift (lift (toUnit X ≫ a) (𝟙 X)).left (X.hom ≫ Spec.map (CommRingCat.ofHom φ)) (by
        rw [Category.assoc, ← ha, ← Over.comp_left, lift_fst, Over.comp_left,
          KLBaseChange.toUnit_left]))
      X.hom (pullback.snd (fst X X).left Uv) (Spec.map (CommRingCat.ofHom φ)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_fst, ← ha]
  exact isPullback_fibre X X a

end Squares

/-! ### The kernel model, packaged -/

/-- The type of the comparison `Φ` of Stacks' `exists_away_kernelModel`. -/
abbrev ModelMap {S P : Scheme.{0}} (q : P ⟶ S) (F : P.Modules) {A : Type} [CommRing A]
    (U : Spec (.of A) ⟶ S) (g : A) {r β : ℕ} (D : Matrix (Fin β) (Fin r) A) : Type 1 :=
  ∀ {B : Type} [CommRing B] (φ : A →+* B) (_ : IsUnit (φ g)) {X' : Scheme.{0}}
    {f' : X' ⟶ Spec (.of B)} {g' : X' ⟶ pullback q U}
    (_ : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ))),
    letI := Stacks.Cech.sectionsModule f'
      ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F)) ⊤
    LinearMap.ker (Matrix.mulVecLin (D.map φ)) ≃ₗ[B]
      Γ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F), ⊤)

/-- The naturality of `Φ` under base change. -/
abbrev ModelNat {S P : Scheme.{0}} (q : P ⟶ S) (F : P.Modules) {A : Type} [CommRing A]
    (U : Spec (.of A) ⟶ S) (g : A) {r β : ℕ} (D : Matrix (Fin β) (Fin r) A)
    (Φ : ModelMap q F U g D) : Prop :=
  ∀ {B B' : Type} [CommRing B] [CommRing B'] (φ : A →+* B) (ψ : B →+* B')
    (hg : IsUnit (φ g)) {X' X'' : Scheme.{0}} {f' : X' ⟶ Spec (.of B)}
    {f'' : X'' ⟶ Spec (.of B')} {g' : X' ⟶ pullback q U} {g'' : X'' ⟶ X'}
    (hsq : IsPullback g' f' (pullback.snd q U) (Spec.map (CommRingCat.ofHom φ)))
    (hsq' : IsPullback g'' f'' f' (Spec.map (CommRingCat.ofHom ψ)))
    (v : LinearMap.ker (Matrix.mulVecLin (D.map φ))),
    ((Scheme.Modules.pullbackComp g'' g').hom.app
        ((Scheme.Modules.pullback (pullback.fst q U)).obj F)).app ⊤
        (AlgebraicGeometry.pullbackSectionHom g''
          ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback (pullback.fst q U)).obj F))
          ⊤ ⊤ (by simp) (Φ φ hg hsq v)) =
      Φ (ψ.comp φ) (hg.map ψ)
        (Stacks.Cech.isPullback_comp_specMap φ ψ (pullback.snd q U) f' f'' g' g'' hsq hsq')
        ⟨ψ ∘ (v : Fin r → B), by
          have hv := v.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
          funext i
          have h := RingHom.map_mulVec ψ (D.map φ) (v : Fin r → B) i
          rw [hv, Pi.zero_apply, map_zero, Matrix.map_map] at h
          exact h.symm⟩

/-- `kernelModelMin_at`, packaged. -/
theorem exists_modelMap {S P : Scheme.{0}} (q : P ⟶ S) [IsProper q] [Flat q] (F : P.Modules)
    [Stacks.Ample.IsInvertibleModule P F] {A : Type} [CommRing A] [IsNoetherianRing A]
    (U : Spec (.of A) ⟶ S) (y : Spec (.of A)) :
    ∃ (g : A) (_ : g ∉ y.asIdeal) (r β : ℕ) (D : Matrix (Fin β) (Fin r) A)
      (_ : ∀ i j, D i j ∈ y.asIdeal) (Φ : ModelMap q F U g D), ModelNat q F U g D @Φ := by
  obtain ⟨g, hg, r, β, D, hD, Φ, hnat⟩ := kernelModelMin_at q F U y
  exact ⟨g, hg, r, β, D, hD, @Φ, @hnat⟩

/-! ### The family `Q` -/

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [LocallyOfFiniteType X.hom]
variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

omit [LocallyOfFiniteType X.hom] in
theorem familyQ_rank_one : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (familyQ L) 1 := by
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have hL1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have := isFiniteLocallyFreeOfRank_pullback (snd X X * fst X X).left L 1
  have := dual_rank_one X L
  have := isFiniteLocallyFreeOfRank_pullback (snd X X).left (Stacks.Duality.dualModule L) 1
  exact SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf _ _ _ 1 1

omit [LocallyOfFiniteType X.hom] in
theorem familyQ_invertible : Stacks.Ample.IsInvertibleModule (X ⊗ X).left (familyQ L) := by
  have h1 := familyQ_rank_one L
  have hst : Stacks.SheafOfModules.IsInvertible (X ⊗ X).left.sheaf.obj
      (X ⊗ X).left.ringCatSheaf.property (familyQ L) :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ (familyQ L)).2 h1
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ (familyQ L)).1 hst

omit [LocallyOfFiniteType X.hom] in
/-- **A pullback of `Q` through a `K(L)`-point is trivial.** -/
theorem trivial_of_factor {T : Over (Spec (.of ℂ))} (x : T ⟶ X) (hx : KerPoint L x)
    {W : Scheme.{0}} (σ : W ⟶ (T ⊗ X).left) (k : W ⟶ (X ⊗ X).left)
    (h : σ ≫ (lift (fst T X ≫ x) (snd T X)).left = k) :
    Nonempty ((Scheme.Modules.pullback k).obj (familyQ L) ≅
        SheafOfModules.unit W.ringCatSheaf) := by
  obtain ⟨e⟩ := (kerPoint_iff_familyQ L x).1 hx
  exact ⟨(KLSeesaw.pbIso σ _ k h (familyQ L)).symm ≪≫ (Scheme.Modules.pullback σ).mapIso e ≪≫
    Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso σ⟩

omit [LocallyOfFiniteType X.hom] in
/-- **The fibre of `Q` over the origin is trivial.** -/
theorem trivial_originFibre :
    Nonempty ((Scheme.Modules.pullback (lift (toUnit X ≫ η[X]) (𝟙 X)).left).obj (familyQ L) ≅
      SheafOfModules.unit X.left.ringCatSheaf) :=
  trivial_of_factor L (1 : X ⟶ X) (kerPoint_one L) (lift (𝟙 X) (𝟙 X)).left _ (by
    rw [← Over.comp_left, comp_lift, lift_snd, ← Category.assoc, lift_fst, Category.id_comp,
      Hom.one_def])

end KL
end AbelianPetri



/-! # `OriginModel L`, Part B: the three uses of the kernel model of `Q` on a chart at `0` -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AbelianPetri
namespace KL

open InfBN

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

section Model

variable {A0 : Type} [CommRing A0] [Algebra ℂ A0] (Uv : Spec (.of A0) ⟶ X.left)
  (hU : Uv ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A0)))
  (g : A0) {r β : ℕ} (D : Matrix (Fin β) (Fin r) A0)
  (Φ : ModelMap (fst X X).left (familyQ L) Uv g D)

omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
include Φ in
/-- **The kernel model at a `ℂ`-point of the chart**: `ker φ(D) ≃ Γ(X, Q_a)`. -/
theorem fibre_model (φ : A0 →ₐ[ℂ] ℂ) (hφ : φ g ≠ 0) :
    letI := Stacks.Cech.sectionsModule X.hom
      ((Scheme.Modules.pullback (lift (toUnit X ≫ chartPt X Uv hU φ) (𝟙 X)).left).obj
        (familyQ L)) ⊤
    Nonempty (LinearMap.ker (Matrix.mulVecLin (D.map (φ : A0 →+* ℂ))) ≃ₗ[ℂ]
      Γ((Scheme.Modules.pullback (lift (toUnit X ≫ chartPt X Uv hU φ) (𝟙 X)).left).obj
        (familyQ L), ⊤)) := by
  have hsq := isPullback_chartPt X Uv (φ : A0 →+* ℂ) (chartPt X Uv hU φ) rfl
  exact ⟨(Φ (φ : A0 →+* ℂ) (isUnit_iff_ne_zero.2 hφ) hsq).trans
    (KLSeesaw.sectionsEquivOfIso X.hom
      (KLSeesaw.pbIso _ (pullback.fst (fst X X).left Uv) _ (pullback.lift_fst _ _ _) (familyQ L)))⟩

include Φ in
omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- A column killed at a `ℂ`-point of `D(g)` gives a nonzero section of the fibre of `Q`. -/
theorem exists_section_of_column (hr : r ≠ 0) (φ : A0 →ₐ[ℂ] ℂ) (hφ : φ g ≠ 0)
    (hD : ∀ i j, φ (D i j) = 0) :
    ∃ s : Γ((Scheme.Modules.pullback (lift (toUnit X ≫ chartPt X Uv hU φ) (𝟙 X)).left).obj
        (familyQ L), ⊤), s ≠ 0 := by
  let := Stacks.Cech.sectionsModule X.hom
      ((Scheme.Modules.pullback (lift (toUnit X ≫ chartPt X Uv hU φ) (𝟙 X)).left).obj
        (familyQ L)) ⊤
  obtain ⟨E⟩ := fibre_model L Uv hU g D @Φ φ hφ
  let v : LinearMap.ker (Matrix.mulVecLin (D.map (φ : A0 →+* ℂ))) := ⟨fun _ => 1, by
    rw [LinearMap.mem_ker]
    ext i
    simp [Matrix.mulVec, dotProduct, hD]⟩
  have hv : v ≠ 0 := by
    intro h
    have := congrFun (congrArg Subtype.val h) ⟨0, Nat.pos_of_ne_zero hr⟩
    simp [v] at this
  exact ⟨E v, (LinearEquiv.map_ne_zero_iff E).2 hv⟩

variable (φ0 : A0 →ₐ[ℂ] ℂ)
  (h0 : Spec.map (CommRingCat.ofHom (φ0 : A0 →+* ℂ)) ≫ Uv = η[X].left)

include h0 in
omit [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
theorem chartPt_origin : chartPt X Uv hU φ0 = η[X] := by
  ext1
  exact h0

include h0 hU Φ in
/-- **`r ≠ 0`**: the fibre of `Q` at the origin is `𝒪_X`, with `Γ ≠ 0`. -/
theorem rank_ne_zero (hg0 : φ0 g ≠ 0) : r ≠ 0 := by
  rintro rfl
  have hfield : IsField Γ(X.left, ⊤) := isField_of_universallyClosed ℂ X.hom
  let := Stacks.Cech.sectionsModule X.hom (SheafOfModules.unit X.left.ringCatSheaf) ⊤
  let := Stacks.Cech.sectionsModule X.hom
      ((Scheme.Modules.pullback (lift (toUnit X ≫ chartPt X Uv hU φ0) (𝟙 X)).left).obj
        (familyQ L)) ⊤
  obtain ⟨E⟩ := fibre_model L Uv hU g D @Φ φ0 hg0
  obtain ⟨tr⟩ := trivial_originFibre L
  rw [← chartPt_origin Uv hU φ0 h0] at tr
  let E0 := E.trans (KLSeesaw.sectionsEquivOfIso X.hom tr)
  have : Nontrivial Γ(SheafOfModules.unit X.left.ringCatSheaf, ⊤) := hfield.nontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne Γ(SheafOfModules.unit X.left.ringCatSheaf, ⊤)
  apply hab
  apply E0.symm.injective
  exact Subtype.ext (Subsingleton.elim _ _)

include h0 Φ in
/-- **(d)**: a `K(L)`-point `ψ` of `D(g)` kills the entries of `D` (compare with the trivial
point `ψ_t = (A₀ → ℂ → B)` over the origin, where `D` vanishes by minimality). -/
theorem column_zero_of_model (hg0 : φ0 g ≠ 0) (hD0 : ∀ i j, φ0 (D i j) = 0)
    {B : Type} [CommRing B] [Algebra ℂ B] [Module.Finite ℂ B] (ψ : A0 →ₐ[ℂ] B)
    (hg : IsUnit (ψ g)) (h : KerPoint L (chartPoint Uv hU ψ)) : ∀ i j, ψ (D i j) = 0 := by
  let ψt : A0 →ₐ[ℂ] B := (Algebra.ofId ℂ B).comp φ0
  have hgt : IsUnit (ψt g) := (isUnit_iff_ne_zero.2 hg0).map (algebraMap ℂ B)
  have ht : KerPoint L (chartPoint Uv hU ψt) := by
    have h1 : chartPoint Uv hU ψt = 1 := by
      rw [Hom.one_def]
      ext1
      change Spec.map (CommRingCat.ofHom (ψt : A0 →+* B)) ≫ Uv =
        (toUnit (specOver B)).left ≫ η[X].left
      rw [KLBaseChange.toUnit_left, ← h0, ← Category.assoc]
      change Spec.map _ ≫ Uv = (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) ≫ Spec.map _) ≫ Uv
      rw [← Spec.map_comp]
      rfl
    rw [h1]
    exact kerPoint_one L
  obtain ⟨e⟩ := (kerPoint_iff_familyQ L _).1 h
  obtain ⟨et⟩ := (kerPoint_iff_familyQ L _).1 ht
  let f1 : (specOver B ⊗ X).left ⟶ Spec (.of B) := (fst (specOver B) X).left
  obtain ⟨g1, hg1, hsq1⟩ : ∃ g1 : (specOver B ⊗ X).left ⟶ pullback (fst X X).left Uv,
      g1 ≫ pullback.fst (fst X X).left Uv =
        (lift (fst (specOver B) X ≫ chartPoint Uv hU ψ) (snd (specOver B) X)).left ∧
      IsPullback g1 f1 (pullback.snd (fst X X).left Uv)
        (Spec.map (CommRingCat.ofHom (ψ : A0 →+* B))) :=
    ⟨_, pullback.lift_fst _ _ _, isPullback_chartFamily Uv (ψ : A0 →+* B) _ rfl⟩
  obtain ⟨g2, hg2, hsq2⟩ : ∃ g2 : (specOver B ⊗ X).left ⟶ pullback (fst X X).left Uv,
      g2 ≫ pullback.fst (fst X X).left Uv =
        (lift (fst (specOver B) X ≫ chartPoint Uv hU ψt) (snd (specOver B) X)).left ∧
      IsPullback g2 f1 (pullback.snd (fst X X).left Uv)
        (Spec.map (CommRingCat.ofHom (ψt : A0 →+* B))) :=
    ⟨_, pullback.lift_fst _ _ _, isPullback_chartFamily Uv (ψt : A0 →+* B) _ rfl⟩
  have E := ((Φ (ψ : A0 →+* B) hg hsq1).trans
    (KLSeesaw.sectionsEquivOfIso f1
      (KLSeesaw.pbIso g1 (pullback.fst (fst X X).left Uv) _ hg1 (familyQ L) ≪≫ e ≪≫ et.symm ≪≫
        (KLSeesaw.pbIso g2 (pullback.fst (fst X X).left Uv) _ hg2 (familyQ L)).symm))).trans
    (Φ (ψt : A0 →+* B) hgt hsq2).symm
  have hM := matrix_eq_zero_of_ker_equiv (D.map (ψ : A0 →+* B)) (D.map (ψt : A0 →+* B))
    (by ext i j; simp [ψt, hD0]) E
  intro i j
  simpa using congrFun (congrFun hM i) j

end Model

end KL
end AbelianPetri



/-! # `OriginModel L`, Part C: (c) a killed column gives a `K(L)`-point; the chart at `0` -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AbelianPetri
namespace KL

open InfBN

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

set_option maxHeartbeats 800000 in
-- the elaboration of this proof is long
/-- **(c)**: for `B` finite over `ℂ` and `ψ : A₀ → B` concentrated at the origin with
`ψ(D) = 0`, the section of `Q_B` attached to `(1, …, 1) ∈ ker ψ(D)` vanishes nowhere (on the
fibre over each point of `Spec B`, a copy of `X`, it is a nonzero section of `𝒪_X`), so `Q_B` is
trivial and `ψ` is a `K(L)`-point. -/
theorem kerPoint_of_model {A0 : Type} [CommRing A0] [Algebra ℂ A0] (Uv : Spec (.of A0) ⟶ X.left)
    (hU : Uv ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A0)))
    (g : A0) {r β : ℕ} (D : Matrix (Fin β) (Fin r) A0)
    (Φ : ModelMap (fst X X).left (familyQ L) Uv g D)
    (hnat : ModelNat (fst X X).left (familyQ L) Uv g D @Φ)
    (φ0 : A0 →ₐ[ℂ] ℂ) (h0 : Spec.map (CommRingCat.ofHom (φ0 : A0 →+* ℂ)) ≫ Uv = η[X].left)
    (hr : r ≠ 0)
    {B : Type} [CommRing B] [Algebra ℂ B] [Module.Finite ℂ B] (ψ : A0 →ₐ[ℂ] B)
    (hg : IsUnit (ψ g)) (hc : ∀ p : B →ₐ[ℂ] ℂ, p.comp ψ = φ0) (hD : ∀ i j, ψ (D i j) = 0) :
    KerPoint L (chartPoint Uv hU ψ) := by
  classical
  have hfield : IsField Γ(X.left, ⊤) := isField_of_universallyClosed ℂ X.hom
  have hx0 : AtOrigin (chartPoint Uv hU ψ) := atOrigin_chartPoint Uv hU φ0 h0 ψ hc
  let f1 : (specOver B ⊗ X).left ⟶ Spec (.of B) := (fst (specOver B) X).left
  obtain ⟨g1, hg1, hsq1⟩ : ∃ g1 : (specOver B ⊗ X).left ⟶ pullback (fst X X).left Uv,
      g1 ≫ pullback.fst (fst X X).left Uv =
        (lift (fst (specOver B) X ≫ chartPoint Uv hU ψ) (snd (specOver B) X)).left ∧
      IsPullback g1 f1 (pullback.snd (fst X X).left Uv)
        (Spec.map (CommRingCat.ofHom (ψ : A0 →+* B))) :=
    ⟨_, pullback.lift_fst _ _ _, isPullback_chartFamily Uv (ψ : A0 →+* B) _ rfl⟩
  let f0 : pullback (fst X X).left Uv ⟶ Spec (.of A0) := pullback.snd (fst X X).left Uv
  let F0 := (Scheme.Modules.pullback (pullback.fst (fst X X).left Uv)).obj (familyQ L)
  let v : LinearMap.ker (Matrix.mulVecLin (D.map (ψ : A0 →+* B))) := ⟨fun _ => 1, by
    rw [LinearMap.mem_ker]
    ext i
    simp [Matrix.mulVec, dotProduct, hD]⟩
  let N := (Scheme.Modules.pullback g1).obj F0
  let s : Γ(N, ⊤) := Φ (ψ : A0 →+* B) hg hsq1 v
  have := familyQ_invertible L
  have hF0inv := Cube.isInvertible_pullback (pullback.fst (fst X X).left Uv) (familyQ L)
  have hNinv := Cube.isInvertible_pullback g1 F0
  have : Stacks.Ample.IsInvertibleModule (specOver B ⊗ X).left N := hNinv
  have : IsArtinianRing B := isArtinian_of_tower ℂ inferInstance
  let := Stacks.Cech.sectionsModule X.hom (SheafOfModules.unit X.left.ringCatSheaf) ⊤
  obtain ⟨tr⟩ := trivial_originFibre L
  have hall : ∀ y, y ∈ Stacks.Ample.nonvanishingLocus N s := by
    intro y
    have : (f1.base y).asIdeal.IsPrime := (f1.base y).isPrime
    have hmmax : (f1.base y).asIdeal.IsMaximal :=
      IsArtinianRing.isMaximal_of_isPrime (f1.base y).asIdeal
    obtain ⟨p, hp⟩ := KLSeesaw.exists_algHom_of_isMaximal (f1.base y).asIdeal
    have hkerp : RingHom.ker (p : B →+* ℂ) = (f1.base y).asIdeal :=
      (hmmax.eq_of_le (RingHom.ker_ne_top _) (fun x hx => hp x hx)).symm
    let gs : X.left ⟶ (specOver B ⊗ X).left := (lift (toUnit X ≫ pointOver p) (𝟙 X)).left
    have hsq : IsPullback gs X.hom f1 (Spec.map (CommRingCat.ofHom (p : B →+* ℂ))) :=
      isPullback_fibre X (specOver B) (pointOver p)
    have hpt : f1.base y = (Spec.map (CommRingCat.ofHom (p : B →+* ℂ))).base
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ) := by
      apply PrimeSpectrum.ext
      change (f1.base y).asIdeal = Ideal.comap (p : B →+* ℂ) ⊥
      rw [← RingHom.ker_eq_comap_bot, hkerp]
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback y _ hpt
    have hyw : gs.base (hsq.isoPullback.inv.base w) = y := by
      rw [← Scheme.Hom.comp_apply, hsq.isoPullback_inv_fst, hw]
    obtain ⟨y', hyw'⟩ : ∃ y', gs.base y' = y := ⟨_, hyw⟩
    rw [← hyw']
    have hle : (⊤ : X.left.Opens) ≤ gs ⁻¹ᵁ ⊤ := le_top
    have hpull := Cube.nonvanishingLocus_pullbackSectionHom_top gs N hle s
    suffices hy' : y' ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback gs).obj N)
        (pullbackSectionHom gs N ⊤ ⊤ hle s) by
      rw [hpull] at hy'; exact hy'
    have hcomp : (gs ≫ g1) ≫ pullback.fst (fst X X).left Uv =
        (lift (toUnit X ≫ η[X]) (𝟙 X)).left := by
      rw [Category.assoc, hg1, ← Over.comp_left]
      congr 1
      rw [comp_lift, lift_snd, ← Category.assoc, lift_fst, Category.assoc, hx0 (pointOver p),
        eta_eq_one]
    let e2 := KLSeesaw.pbIso (gs ≫ g1) (pullback.fst (fst X X).left Uv) _ hcomp (familyQ L) ≪≫ tr
    let w2 : LinearMap.ker (Matrix.mulVecLin (D.map ((p : B →+* ℂ).comp (ψ : A0 →+* B)))) :=
      ⟨(p : B →+* ℂ) ∘ (v : Fin r → B), by
        have hv := v.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        funext i
        have h := RingHom.map_mulVec (p : B →+* ℂ) (D.map (ψ : A0 →+* B)) (v : Fin r → B) i
        rw [hv, Pi.zero_apply, map_zero, Matrix.map_map] at h
        exact h.symm⟩
    have hw2 : w2 ≠ 0 := by
      intro h
      have := congrFun (congrArg Subtype.val h) ⟨0, Nat.pos_of_ne_zero hr⟩
      simp [w2, v] at this
    have key := hnat (ψ : A0 →+* B) (p : B →+* ℂ) hg hsq1 hsq v
    let s2 := Φ ((p : B →+* ℂ).comp (ψ : A0 →+* B)) (hg.map (p : B →+* ℂ))
      (Stacks.Cech.isPullback_comp_specMap (ψ : A0 →+* B) (p : B →+* ℂ) f0 f1 X.hom g1 gs
        hsq1 hsq) w2
    have hs2ne : s2 ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hw2
    have he2 : (KLSeesaw.sectionsEquivOfIso X.hom e2) s2 ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 hs2ne
    have hU2 := KLSeesaw.nonvanishingLocus_unit_eq_univ hfield _ he2
    have hU2' : Stacks.Ample.nonvanishingLocus
        ((Scheme.Modules.pullback (gs ≫ g1)).obj F0) s2 = Set.univ :=
      (Cube.nonvanishingLocus_hom_app_top_of_iso e2 s2).symm.trans hU2
    have hU1 := Cube.nonvanishingLocus_hom_app_top_of_iso
      ((Scheme.Modules.pullbackComp gs g1).app F0) (pullbackSectionHom gs N ⊤ ⊤ hle s)
    have hU1' : Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback gs).obj N)
        (pullbackSectionHom gs N ⊤ ⊤ hle s) = Set.univ := by
      refine hU1.symm.trans (Eq.trans ?_ hU2')
      congr 1
    rw [hU1']
    trivial
  have ht : Stacks.Ample.nonvanishingLocus N s = Set.univ := Set.eq_univ_of_forall hall
  have hiso := isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ N
    ((Stacks.NonvanishingSpelling.sectionsEquiv _ N).symm s)
    ((Stacks.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq _ N s).trans ht)
  have eN : N ≅ SheafOfModules.unit (specOver B ⊗ X).left.ringCatSheaf :=
    (asIso (N.unitHomEquiv.symm ((Stacks.NonvanishingSpelling.sectionsEquiv _ N).symm s))).symm
  exact (kerPoint_iff_familyQ L _).2
    ⟨(KLSeesaw.pbIso g1 (pullback.fst (fst X X).left Uv) _ hg1 (familyQ L)).symm ≪≫ eN⟩

set_option maxHeartbeats 800000 in
-- the elaboration of this proof is long
/-- **The chart at the origin with its kernel model**: an affine chart `Uv : Spec A₀ → X` at `0`,
`g` with `g(0) ≠ 0`, a matrix `D` over `A₀` vanishing at `0`, such that a `ℂ`-point of `D(g)`
killing `D` has a fibre of `Q` with a nonzero section, and a finite `B`-point of `D(g)`
concentrated at `0` is a `K(L)`-point iff it kills `D`. -/
theorem exists_originChart :
    ∃ (A0 : Type) (_ : CommRing A0) (_ : Algebra ℂ A0) (_ : Algebra.FiniteType ℂ A0)
      (Uv : Spec (.of A0) ⟶ X.left) (_ : IsOpenImmersion Uv)
      (hU : Uv ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A0)))
      (φ0 : A0 →ₐ[ℂ] ℂ) (g : A0) (r β : ℕ) (D : Matrix (Fin β) (Fin r) A0),
      Spec.map (CommRingCat.ofHom (φ0 : A0 →+* ℂ)) ≫ Uv = η[X].left ∧ φ0 g ≠ 0 ∧
      (∀ φ : A0 →ₐ[ℂ] ℂ, φ g ≠ 0 → (∀ i j, φ (D i j) = 0) →
        ∃ s : Γ((Scheme.Modules.pullback (lift (toUnit X ≫ chartPt X Uv hU φ) (𝟙 X)).left).obj
          (familyQ L), ⊤), s ≠ 0) ∧
      ∀ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Module.Finite ℂ B) (ψ : A0 →ₐ[ℂ] B),
        IsUnit (ψ g) → (∀ p : B →ₐ[ℂ] ℂ, p.comp ψ = φ0) →
          (KerPoint L (chartPoint Uv hU ψ) ↔ ∀ i j, ψ (D i j) = 0) := by
  classical
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let z0 : Spec (.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  let z : X.left := η[X].left.base z0
  obtain ⟨V, hV, hzV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : X.left.Opens) from trivial)
  have : IsNoetherianRing Γ(X.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let Uv : Spec (.of Γ(X.left, V)) ⟶ X.left := hV.fromSpec
  let ι0 : ℂ →+* Γ(X.left, V) := (Spec.preimage (Uv ≫ X.hom)).hom
  let : Algebra ℂ Γ(X.left, V) := ι0.toAlgebra
  have hUι : Uv ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, V))) :=
    (Spec.map_preimage _).symm
  have hft : Algebra.FiniteType ℂ Γ(X.left, V) := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, V)))) := by
      rw [← hUι]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  -- the origin as a `ℂ`-point of the chart
  have hrange : Set.range η[X].left.base ⊆ Set.range Uv.base := by
    rintro _ ⟨t, rfl⟩
    have ht : t = z0 := @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance t z0
    rw [show Uv.base = hV.fromSpec.base from rfl, hV.range_fromSpec, ht]
    exact hzV
  let f := IsOpenImmersion.lift Uv η[X].left hrange
  have hf : f ≫ Uv = η[X].left := IsOpenImmersion.lift_fac _ _ _
  have hfo : f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left, V))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
    rw [← hUι, ← Category.assoc, hf, InfBN.eta_comp, specMap_algebraMap_self]
    rfl
  obtain ⟨φ0, hφ0⟩ := exists_algHom_of_over f hfo
  have h0 : Spec.map (CommRingCat.ofHom (φ0 : Γ(X.left, V) →+* ℂ)) ≫ Uv = η[X].left := by
    rw [← hφ0, hf]
  let y0 : Spec (.of Γ(X.left, V)) :=
    (Spec.map (CommRingCat.ofHom (φ0 : Γ(X.left, V) →+* ℂ))).base z0
  have hy0 : y0.asIdeal = RingHom.ker (φ0 : Γ(X.left, V) →+* ℂ) := by
    change Ideal.comap (φ0 : Γ(X.left, V) →+* ℂ) ⊥ = _
    rw [RingHom.ker_eq_comap_bot]
  -- the kernel model of `Q` at `y₀`
  have := familyQ_invertible L
  obtain ⟨g, hg, r, β, D, hD, Φ, hnat⟩ := exists_modelMap (fst X X).left (familyQ L) Uv y0
  have hg0 : φ0 g ≠ 0 := fun h => hg (hy0 ▸ RingHom.mem_ker.2 h)
  have hD0 : ∀ i j, φ0 (D i j) = 0 := fun i j => by
    have := hD i j
    rw [hy0] at this
    exact RingHom.mem_ker.1 this
  have hr : r ≠ 0 := rank_ne_zero L Uv hUι g D @Φ φ0 h0 hg0
  refine ⟨Γ(X.left, V), inferInstance, inferInstance, hft, Uv, inferInstance, hUι, φ0, g, r, β, D,
    h0, hg0, fun φ hφ hDφ => exists_section_of_column L Uv hUι g D @Φ hr φ hφ hDφ,
    fun B _ _ _ ψ hgψ hc => ⟨fun h => column_zero_of_model L Uv hUι g D @Φ φ0 h0 hg0 hD0 ψ hgψ h,
      fun h => kerPoint_of_model L Uv hUι g D @Φ @hnat φ0 h0 hr ψ hgψ hc h⟩⟩

end KL
end AbelianPetri



/-! # `OriginModel L`, Part D: (b) finiteness, and the theorem -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AbelianPetri
namespace KL

open InfBN

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
variable (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
/-- `h⁰ = 0` on a proper `ℂ`-scheme means no global sections. -/
theorem subsingleton_sections_of_hi [IsProper X.hom] (F : X.left.Modules) (hF : F.IsCoherent)
    (h0 : hi X F 0 = 0) : Subsingleton Γ(F, ⊤) := by
  have hfd : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom F 0) :=
    @finiteDimensional_cohomologyOverField_of_isProper ℂ _ X.left X.hom _ F hF 0
  have hsub : Subsingleton (cohomologyOverField ℂ X.hom F 0) := Module.finrank_zero_iff.mp h0
  have hΓ : Subsingleton
      ((SheafOfModules.evaluation X.left.ringCatSheaf (op (⊤ : X.left.Opens))).obj F) :=
    (cohomologyOverFieldZeroIsoSections ℂ X.hom F).symm.toLinearEquiv.injective.subsingleton
  exact hΓ

omit [Stacks.Ample.IsInvertibleModule X.left L] in
/-- On an abelian variety `Q` is the Mumford bundle `μ^* L ⊗ p₂^* L^∨`. -/
theorem familyQ_eq_mumford : familyQ L = mumfordBundle X L := by
  have : IsCommMonObj X := isCommMonObj_of_isProper_of_geometricallyIntegral X
  unfold familyQ mumfordBundle
  rw [mu_eq, mul_comm]

/-- **(b), pointwise**: a `ℂ`-point `a` whose fibre `Q_a = t_a^* L ⊗ L⁻¹` has a nonzero section
lies in `K(L)` (`hi_fibreBundle_eq_zero`: off `K(L)` the fibre has no cohomology). -/
theorem mem_kernelSet_of_section
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (s : Γ((Scheme.Modules.pullback (lift (toUnit X ≫ a) (𝟙 X)).left).obj (familyQ L), ⊤))
    (hs : s ≠ 0) : a ∈ kernelSet X L := by
  by_contra hk
  have h0 := KLVanish.hi_fibreBundle_eq_zero hdim L hamp hNS a hk 0
  obtain ⟨e⟩ := KLVanish.mumfordFibreIso X L a
  rw [← familyQ_eq_mumford L] at e
  have := KLVanish.isInvertibleModule_fibreBundle L a
  have hcoh : (KLVanish.fibreBundle L a).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X.left _
  have hsub := subsingleton_sections_of_hi (KLVanish.fibreBundle L a) hcoh h0
  apply hs
  apply (KLSeesaw.sectionsEquivOfIso X.hom e).injective
  exact Subsingleton.elim _ _

set_option maxHeartbeats 800000 in
-- the elaboration of this proof is long
/-- **`OriginModel L`** for an ample `L` on an abelian surface with `NS = ℤ L`, given that `K(L)`
is finite: the chart is `D(g₁ g₃)` in an affine chart at `0`, `g₁` from the kernel model of `Q`,
`g₃` vanishing on the finitely many points of `K(L) ∖ {0}` of the chart, `I` the entries of `D`. -/
theorem originModel_of_finite
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X)
    (hfin : (kernelSet X L).Finite) : OriginModel L := by
  classical
  obtain ⟨A0, _, _, hft, Uv, hopen, hU, φ0, g1, r, β, D, h0, hg1, hsec, hmodel⟩ :=
    exists_originChart L
  -- the finitely many other points of `K(L)` on the chart
  have hinj : Function.Injective (fun φ : A0 →ₐ[ℂ] ℂ => chartPt X Uv hU φ) := by
    intro φ φ' h
    have h1 : Spec.map (CommRingCat.ofHom (φ : A0 →+* ℂ)) ≫ Uv =
        Spec.map (CommRingCat.ofHom (φ' : A0 →+* ℂ)) ≫ Uv := congrArg (fun k => k.left) h
    have h2 := Spec.map_injective ((cancel_mono Uv).1 h1)
    ext a
    exact congrArg (fun k => k.hom a) h2
  have hSfin : {φ : A0 →ₐ[ℂ] ℂ | chartPt X Uv hU φ ∈ kernelSet X L ∧ φ ≠ φ0}.Finite :=
    (hfin.preimage hinj.injOn).subset fun φ h => h.1
  obtain ⟨g3, hg3, hg3S⟩ := exists_sep φ0 hSfin.toFinset (by simp)
  let g := g1 * g3
  let A := Localization.Away g
  let α' : A0 →ₐ[ℂ] A := IsScalarTower.toAlgHom ℂ A0 A
  have hαg : IsUnit (algebraMap A0 A g) := IsLocalization.Away.algebraMap_isUnit g
  have hαg1 : IsUnit (algebraMap A0 A g1) := by
    have h : IsUnit (algebraMap A0 A g1 * algebraMap A0 A g3) := by rw [← map_mul]; exact hαg
    exact isUnit_of_mul_isUnit_left h
  have hαg3 : IsUnit (algebraMap A0 A g3) := by
    have h : IsUnit (algebraMap A0 A g1 * algebraMap A0 A g3) := by rw [← map_mul]; exact hαg
    exact isUnit_of_mul_isUnit_right h
  have hftA : Algebra.FiniteType ℂ A := by
    have : Algebra.FiniteType A0 A :=
      IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) A
    exact Algebra.FiniteType.trans hft this
  let j : Spec (.of A) ⟶ X.left := Spec.map (CommRingCat.ofHom (algebraMap A0 A)) ≫ Uv
  have hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    rw [Category.assoc, hU, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have hjopen : IsOpenImmersion j := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A0 A))) :=
      IsOpenImmersion.of_isLocalization g
    infer_instance
  let ψ0 : A →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := φ0) (by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.2 (by rw [map_mul]; exact mul_ne_zero hg1 hg3)).pow n)
  have hψ0 : ψ0.comp α' = φ0 := AlgHom.ext fun a => IsLocalization.lift_eq _ a
  let I : Ideal A := Ideal.span (Set.range fun ij : Fin β × Fin r => algebraMap A0 A (D ij.1 ij.2))
  have hI : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (ψ : A →ₐ[ℂ] B),
      (∀ a ∈ I, ψ a = 0) ↔ ∀ i j, (ψ.comp α') (D i j) = 0 := by
    intro B _ _ ψ
    constructor
    · intro h i j
      exact h _ (Ideal.subset_span ⟨(i, j), rfl⟩)
    · intro h a ha
      have hle : I ≤ RingHom.ker (ψ : A →+* B) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨ij, rfl⟩
        exact RingHom.mem_ker.2 (h ij.1 ij.2)
      exact RingHom.mem_ker.1 (hle ha)
  have hcp : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (ψ : A →ₐ[ℂ] B),
      chartPoint j hj ψ = chartPoint Uv hU (ψ.comp α') := by
    intro B _ _ ψ
    ext1
    change Spec.map _ ≫ Spec.map _ ≫ Uv = Spec.map _ ≫ Uv
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have huniq : ∀ φ : A →ₐ[ℂ] ℂ, (∀ a ∈ I, φ a = 0) → φ = ψ0 := by
    intro φ hφ
    have hφg1 : (φ.comp α') g1 ≠ 0 := (hαg1.map φ).ne_zero
    have hφg3 : (φ.comp α') g3 ≠ 0 := (hαg3.map φ).ne_zero
    obtain ⟨s, hs⟩ := hsec (φ.comp α') hφg1 ((hI φ).1 hφ)
    have hk : chartPt X Uv hU (φ.comp α') ∈ kernelSet X L :=
      mem_kernelSet_of_section L hdim hamp hNS _ s hs
    have hφ0 : φ.comp α' = φ0 := by
      by_contra hne
      exact hφg3 (hg3S (φ.comp α') (by simpa using ⟨hk, hne⟩))
    apply IsLocalization.algHom_ext (Submonoid.powers g)
    change φ.comp α' = ψ0.comp α'
    rw [hφ0, hψ0]
  refine ⟨A, inferInstance, inferInstance, j, hjopen, hj, I, ψ0, ?_, ?_, huniq, ?_⟩
  · rw [← h0, ← hψ0]
    change Spec.map _ ≫ Spec.map _ ≫ Uv = Spec.map _ ≫ Uv
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  · have : Algebra.FiniteType ℂ (A ⧸ I) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ_surjective ℂ I)
    refine finite_of_unique_point fun φ ψ => ?_
    have h1 := huniq (φ.comp (Ideal.Quotient.mkₐ ℂ I)) fun a ha => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    have h2 := huniq (ψ.comp (Ideal.Quotient.mkₐ ℂ I)) fun a ha => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact Ideal.Quotient.algHom_ext _ (h1.trans h2.symm)
  · intro B _ _ hB ψ hc
    rw [hcp, hI]
    exact hmodel B _ _ hB (ψ.comp α') (hαg1.map ψ) fun p => by
      rw [← AlgHom.comp_assoc, hc, hψ0]

/-- **`T₀K(L) = 0`**, given that `K(L)` is finite. -/
theorem tangentKernelZeroPic_of_finite
    (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X)
    (hfin : (kernelSet X L).Finite) : InfBN.TangentKernelZeroPic L :=
  tangentKernelZeroPic_of_originModel L (originModel_of_finite L hdim hamp hNS hfin)

end KL

/-- **`OriginModel L` on every setting of the main theorem.** -/
theorem openOriginModel : OnEverySetting fun _ _ _ L _ _ => KL.OriginModel L := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  exact KL.originModel_of_finite L hdim hamp hNS (openKLFinite X hdim L hamp n hn hh0 hNS)

/-- **`TangentKernelZeroPic L` on every setting of the main theorem: `T₀K(L) = 0`.** -/
theorem openTangentKernelZeroPic :
    OnEverySetting fun _ _ _ L _ _ => InfBN.TangentKernelZeroPic L := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  exact KL.tangentKernelZeroPic_of_finite L hdim hamp hNS
    (openKLFinite X hdim L hamp n hn hh0 hNS)

end AbelianPetri
