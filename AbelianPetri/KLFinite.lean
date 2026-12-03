/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLClosed
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.AmpleCurve.Basic
import StacksFrontier.AlgebraicGeometry.ClosedCoverGlue.Sections
import StacksFrontier.AlgebraicGeometry.NormAmple.Nonvanishing
import StacksFrontier.AlgebraicGeometry.NormInvertible.TensorPowerGenerator
import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.Degree
import StacksFrontier.AlgebraicGeometry.TensorPowerProduct.Basic
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.RingTheory.Fitting.KernelRankStratum
import StacksFrontier.AlgebraicGeometry.Cube.GlueTrivial
import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GoodLocus
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassSurjective
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.CanonicalSectionOrder
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeCanonicalSection
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.PointDivisor
import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.ReducedCover
import StacksFrontier.Topology.Dimension.SpecializingSurjection

/-!
# `K(L)` is finite for `L` ample (Mumford, *Abelian Varieties*, §6, Application 1)

An ample module on a positive-dimensional abelian variety is not homogeneous
(`ampleNotHomogeneous_of`: `𝒪` is not ample, `N ⊗ (−1)^*N` is, and the seesaw on `Y × Y` would
make it trivial). If `K(L)` were infinite: all of `X` makes `L` homogeneous; otherwise the closed
`K(L)` contains an irreducible curve `C`, the zero set of a section (regular stalks, prime
divisors are Cartier), disjoint from its translate by any `a ∉ K(L)`, so `C² = 0`, while the
Néron–Severi hypothesis gives `C² > 0` (`openKLCurveIsotropic`). What is left is the seesaw's
local half (`SeesawOpen`).
-/

noncomputable section KLAmpleSection
open CategoryTheory Opposite TopologicalSpace
open Stacks.SheafOfModules.TensorStalkRingedSpace (ringGerm)
open Stacks.SheafOfModules (nonvanishingLocus GeneratorSections
  generatorSectionsOfNonvanishing unitSections nonvanishingLocus_unitSections
  tensorPowerGenerator mem_nonvanishingLocus_iff_isUnit_ringGerm generator_restrict_self)
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace AbelianPetri.KLAmple
open AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The structure sheaf of a scheme as a module over itself, at the spelling that
`AlgebraicGeometry.Scheme.Modules.IsAmple` and the nonvanishing locus use. -/
abbrev unitModules (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit (structureSheafRing X.toRingedSpace)

/-- The unit section, as a generator of the structure sheaf over the whole space. It vanishes
nowhere (`Stacks.SheafOfModules.nonvanishingLocus_unitSections`), and a global section vanishing
nowhere generates over every open. -/
def unitGeneratorTop (X : Scheme.{u}) :
    GeneratorSections X.toRingedSpace (unitModules X) ⊤ :=
  generatorSectionsOfNonvanishing (unitModules X) (unitSections X.toRingedSpace)
    (fun x => (nonvanishingLocus_unitSections X.toRingedSpace).ge (Set.mem_univ x)) ⊤

/-- The frame of the `n`-th tensor power of the structure sheaf over the whole space, obtained
from `AlgebraicGeometry.unitGeneratorTop` by `Stacks.SheafOfModules.tensorPowerGenerator`. -/
def unitTensorPowerGeneratorTop (X : Scheme.{u}) (n : ℕ) :
    GeneratorSections X.toRingedSpace
      (tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property (unitModules X) (n : ℤ)) ⊤ :=
  tensorPowerGenerator (unitModules X) (unitGeneratorTop X) n

/-- **On a scheme integral and universally closed over a field, a global section of a tensor
power of the structure sheaf vanishes nowhere or everywhere.** The ring of global functions is a
field, so the coefficient of the section against the global frame
`AlgebraicGeometry.unitTensorPowerGeneratorTop` is zero or a unit; in the first case its germ is
zero at every point and in the second a unit at every point. -/
theorem nonvanishingLocus_tensorPower_unit_eq_empty_or_univ
    [IsIntegral X] [UniversallyClosed f] (n : ℕ)
    (s : (tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property (unitModules X) (n : ℤ)).sections) :
    nonvanishingLocus (X := X.toRingedSpace) _ s = ∅ ∨
      nonvanishingLocus (X := X.toRingedSpace) _ s = Set.univ := by
  classical
  have hF : IsField (Γ(X, ⊤)) := isField_of_universallyClosed k f
  obtain ⟨a, ha⟩ := ((unitTensorPowerGeneratorTop X n).property ⊤ le_rfl).2 (s.eval (op ⊤))
  rw [generator_restrict_self _ _ (unitTensorPowerGeneratorTop X n)] at ha
  have hiff := fun (x : X) => mem_nonvanishingLocus_iff_isUnit_ringGerm
    (X := X.toRingedSpace) _ s (unitTensorPowerGeneratorTop X n) a ha.symm x (Opens.mem_top x)
  by_cases hA : a = 0
  · left
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have hu := (hiff x).1 hx
    subst hA
    have hz : (ringGerm X.toRingedSpace x ⊤ (Opens.mem_top x))
        (0 : (structureSheafRing X.toRingedSpace).obj.obj (op (⊤ : X.Opens))) = 0 := map_zero _
    exact zero_ne_one (isUnit_zero_iff.1 (cast (congrArg IsUnit hz) hu))
  · right
    refine Set.eq_univ_of_forall fun x => (hiff x).2 ?_
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel (a := (show Γ(X, ⊤) from a)) (by exact hA)
    have hua : IsUnit a := IsUnit.of_mul_eq_one (M := Γ(X, ⊤)) b hb
    exact IsUnit.map (ringGerm X.toRingedSpace x ⊤ (Opens.mem_top x)) hua

/-- **The structure sheaf of a proper variety of positive dimension over a field is not ample**
(the proof of `AlgebraicGeometry.not_isAmple_unit_of_isCurve`, with "an affine proper variety has
dimension zero" in place of "a proper curve is not affine"). -/
theorem not_isAmple_unit [IsProper f] [IsVariety k f] (hdim : 0 < topologicalKrullDim X) :
    ¬ Scheme.Modules.IsAmple X (unitModules X) := by
  rintro ⟨-, hpt⟩
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨n, -, s, hxs, haff⟩ := hpt x
  rcases nonvanishingLocus_tensorPower_unit_eq_empty_or_univ k f n s with h | h
  · exact (Set.eq_empty_iff_forall_notMem.1 h x) hxs
  · have hne : ¬ IsAffine X := fun _ => by
      rw [topologicalKrullDim_eq_zero_of_isAffine k f] at hdim
      exact lt_irrefl _ hdim
    exact haff.ne_top_of_not_isAffine hne (Opens.ext (h.trans Opens.coe_top.symm))

end AbelianPetri.KLAmple

end KLAmpleSection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.KL

/-- **Mumford §6, Application 1, last step**: on an abelian variety of positive dimension, an ample
invertible module is not translation invariant. (Seesaw on `Y × Y` gives
`m^* N ≅ p₁^* N ⊗ p₂^* N`; pulled back along `(1, -1)`, `𝒪_Y ≅ N ⊗ (-1)^* N`, which is ample.)
Open. -/
def AmpleNotHomogeneous : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [GrpObj Y] [IsAbelianVariety ℂ Y], 0 < topologicalKrullDim Y.left →
    ∀ (N : Y.left.Modules) [Stacks.Ample.IsInvertibleModule Y.left N],
      Scheme.Modules.IsAmple Y.left N → ¬ IsHomogeneous Y N

variable (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules)

/-- **An infinite `K(L)` contains a positive-dimensional abelian subvariety** (Mumford §6 App. 1:
`K(L)` is the set of `ℂ`-points of a closed subgroup scheme by the seesaw, §5 Cor. 6, and the
reduced identity component of an infinite closed subgroup is a positive-dimensional abelian
subvariety). Open. -/
def KLSubAbelian : Prop :=
  (kernelSet X L).Infinite →
    ∃ (Y : Over (Spec (.of ℂ))) (_ : GrpObj Y) (_ : IsAbelianVariety ℂ Y) (i : Y ⟶ X)
      (_ : IsMonHom i) (_ : IsClosedImmersion i.left),
      0 < topologicalKrullDim Y.left ∧ ∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y, y ≫ i ∈ kernelSet X L

omit [GrpObj X] in
/-- A group homomorphism intertwines translations: `t_y ≫ i = i ≫ t_{y ≫ i}`. -/
theorem translate_comp_hom {Y : Over (Spec (.of ℂ))} [GrpObj Y] [GrpObj X] (i : Y ⟶ X) [IsMonHom i]
    (y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
    translate Y y ≫ i = i ≫ translate X (y ≫ i) := by
  rw [translate, translate, MonObj.mul_comp, MonObj.comp_mul, Category.id_comp, Category.comp_id,
    ← Category.assoc, ← Category.assoc, Subsingleton.elim (i ≫ toUnit X) (toUnit Y)]

/-- **`K(L)` is finite** for `L` ample, from `KLSubAbelian` and `AmpleNotHomogeneous`. -/
theorem kernelSet_finite [Stacks.Ample.IsInvertibleModule X.left L] (ha : KLSubAbelian X L)
    (hc : AmpleNotHomogeneous) (hamp : Scheme.Modules.IsAmple X.left L) :
    (kernelSet X L).Finite := by
  by_contra hinf
  obtain ⟨Y, _, _, i, _, _, hdim, hK⟩ := ha hinf
  have hN := isAmple_pullback_of_isFinite i.left L hamp
  refine hc Y hdim ((Scheme.Modules.pullback i.left).obj L) hN fun y => ?_
  obtain ⟨e⟩ := hK y
  have hw : (translate Y y).left ≫ i.left = i.left ≫ (translate X (y ≫ i)).left := by
    rw [← Over.comp_left, ← Over.comp_left, translate_comp_hom X i y]
  exact ⟨(Scheme.Modules.pullbackComp (translate Y y).left i.left).app L ≪≫
    (Scheme.Modules.pullbackCongr hw).app L ≪≫
    ((Scheme.Modules.pullbackComp i.left (translate X (y ≫ i)).left).app L).symm ≪≫
    (Scheme.Modules.pullback i.left).mapIso e⟩

/-! ### Piece (c) from the seesaw on `Y × Y` and `(c2)` -/

open Stacks.SheafOfModules (pullbackPicardClass pullbackPicardHom)

/-- **(c1) The seesaw on `Y × Y`** (Mumford §8 (iv), via §5 Cor. 6): a translation-invariant
invertible `N` satisfies `m^* N ≅ p₁^* N ⊗ p₂^* N`, in `Pic(Y × Y)`. Open. -/
def HomogeneousSquare : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [GrpObj Y] [IsAbelianVariety ℂ Y] (N : Y.left.Modules)
    [Stacks.Ample.IsInvertibleModule Y.left N], IsHomogeneous Y N →
    pullbackPicardClass (fst Y Y * snd Y Y).left N (hInv Y N) =
      pullbackPicardClass (fst Y Y).left N (hInv Y N) +
        pullbackPicardClass (snd Y Y).left N (hInv Y N)

/-- **(c2)** On an abelian variety of positive dimension, an ample `N` has `N ⊗ (-1)^* N`
nontrivial (it is ample, and `𝒪` is not). Open. -/
def NoAmpleNegInverse : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [GrpObj Y] [IsAbelianVariety ℂ Y], 0 < topologicalKrullDim Y.left →
    ∀ (N : Y.left.Modules) [Stacks.Ample.IsInvertibleModule Y.left N],
      Scheme.Modules.IsAmple Y.left N →
      pullbackPicardClass (𝟙 Y : Y ⟶ Y).left N (hInv Y N) +
        pullbackPicardClass ((𝟙 Y)⁻¹ : Y ⟶ Y).left N (hInv Y N) ≠ 0

/-- The pullback class along a composite is the pullback of the pullback class. -/
theorem pullbackPicardClass_comp_hom {B C D : Scheme.{0}} (φ : B ⟶ C) (ψ : C ⟶ D)
    (N : D.Modules) (hN : Stacks.SheafOfModules.IsInvertible D.presheaf D.ringCatIsSheaf N) :
    pullbackPicardClass (φ ≫ ψ) N hN = pullbackPicardHom φ (pullbackPicardClass ψ N hN) := by
  have := hN
  rw [Stacks.SheafOfModules.pullbackPicardClass_comp φ ψ N hN
    (Stacks.RingedSpace.modulePullback_isInvertible _ N)]
  exact (Stacks.SheafOfModules.pullbackPicardFun_picardClass φ _ _).symm

/-- **The seesaw on `Y × Y`, in families**: `(a b)^* N = a^* N + b^* N` in `Pic B`. -/
theorem square_of_homogeneousSquare (hs : HomogeneousSquare) (Y : Over (Spec (.of ℂ))) [GrpObj Y]
    [IsAbelianVariety ℂ Y] (N : Y.left.Modules) [Stacks.Ample.IsInvertibleModule Y.left N]
    (hN : IsHomogeneous Y N) {B : Over (Spec (.of ℂ))} (a b : B ⟶ Y) :
    pullbackPicardClass (a * b).left N (hInv Y N) =
      pullbackPicardClass a.left N (hInv Y N) + pullbackPicardClass b.left N (hInv Y N) := by
  have hab : lift a b ≫ (fst Y Y * snd Y Y) = a * b := by
    rw [MonObj.comp_mul, lift_fst, lift_snd]
  have ha : lift a b ≫ fst Y Y = a := lift_fst a b
  have hb : lift a b ≫ snd Y Y = b := lift_snd a b
  rw [← hab, Over.comp_left, pullbackPicardClass_comp_hom, hs Y N hN, map_add,
    ← pullbackPicardClass_comp_hom, ← pullbackPicardClass_comp_hom, ← Over.comp_left,
    ← Over.comp_left, ha, hb]

/-- **Piece (c) from (c1) and (c2).** -/
theorem ampleNotHomogeneous_of (hs : HomogeneousSquare) (hc : NoAmpleNegInverse) :
    AmpleNotHomogeneous := by
  intro Y _ _ hdim N _ hamp hN
  have h := square_of_homogeneousSquare hs Y N hN (𝟙 Y) (𝟙 Y)⁻¹
  rw [mul_inv_cancel, Hom.one_def, pullbackPicardClass_comp_point_eq_zero Y N] at h
  exact hc Y hdim N hamp h.symm


/-- **(c2) is proved**: `N` ample makes `(-1)^* N` ample (`-1` is an isomorphism, Stacks 0892), so
`N ⊗ (-1)^* N` is ample (Tag 0890); it is not trivial since `𝒪` is not ample in positive
dimension. -/
theorem noAmpleNegInverse : NoAmpleNegInverse := by
  intro Y _ _ hdim N _ hamp hsum
  set iv : Y ⟶ Y := (𝟙 Y)⁻¹ with hivdef
  have hiviv : iv ≫ iv = 𝟙 Y := by
    rw [hivdef, GrpObj.comp_inv, Category.comp_id, inv_inv]
  haveI : IsIso iv := ⟨iv, hiviv, hiviv⟩
  haveI : IsIso iv.left := (Over.forget _).map_isIso iv
  have hNi := hInv Y N
  let M := (Scheme.Modules.pullback iv.left).obj N
  have hM : Scheme.Modules.IsAmple Y.left M := isAmple_pullback_of_isFinite iv.left N hamp
  have hT := Scheme.Modules.isAmple_tensor_of_power_sections_cover Y.left N M hamp
    (fun x => let ⟨n, hn, s, hxs, _⟩ := hM.2 x; ⟨n, hn, s, hxs⟩)
  have hMinv : Stacks.SheafOfModules.IsInvertible Y.left.presheaf Y.left.ringCatIsSheaf M :=
    Stacks.RingedSpace.modulePullback_isInvertible _ N
  have h1 : pullbackPicardClass (𝟙 Y : Y ⟶ Y).left N (hInv Y N) =
      Stacks.SheafOfModules.picardClass Y.left.presheaf Y.left.ringCatIsSheaf N (hInv Y N) := by
    rw [Over.id_left]
    exact Stacks.SheafOfModules.pullbackPicardClass_id N _
  have h2 : pullbackPicardClass iv.left N (hInv Y N) =
      Stacks.SheafOfModules.picardClass Y.left.presheaf Y.left.ringCatIsSheaf M hMinv := rfl
  have hTinv := Stacks.SheafOfModules.isInvertible_schemeTensor Y.left N M (hInv Y N) hMinv
  have h3 := Y.left.picardClass_tensorSheaf N M (hInv Y N) hMinv hTinv
  rw [h1, h2] at hsum
  have h4 := (Y.left.picardClass_eq_zero_iff _ hTinv).1 (h3.symm.trans hsum)
  obtain ⟨e⟩ := h4
  have hT' : Stacks.Ample.IsAmple Y.left (Stacks.SheafOfModules.schemeTensor Y.left N M) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Y.left _).mp hT
  have hU := (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).1 hT'
  exact AbelianPetri.KLAmple.not_isAmple_unit ℂ Y.hom hdim
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Y.left _).mpr hU)


/-- **The seesaw on `Y × Y`** (Mumford §5 Cor. 6 with `X = T = Y`): a class in `Pic(Y × Y)` that
vanishes on every fibre `Y × {y}` (`x ↦ (x, y)`) and on `{0} × Y` (`x ↦ (0, x)`) is zero.
Open: the library has only the closedness half (`Cube.isClosed_setOf_isTrivial_fiber`). -/
def SeesawYY : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [GrpObj Y] [IsAbelianVariety ℂ Y] (c : (Y ⊗ Y).left.picardGroup),
    (∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y, pullbackPicardHom (lift (𝟙 Y) (toUnit Y ≫ y)).left c = 0) →
    pullbackPicardHom (lift (toUnit Y ≫ η[Y]) (𝟙 Y)).left c = 0 → c = 0

/-- **(c1) from the seesaw on `Y × Y`**, applied to `m^* N - p₁^* N - p₂^* N`: on `Y × {y}` it is
`t_y^* N - N = 0` (homogeneity), on `{0} × Y` it is `N - N = 0`. -/
theorem homogeneousSquare_of (hs : SeesawYY) : HomogeneousSquare := by
  intro Y _ _ N _ hN
  have key := hs Y (pullbackPicardClass (fst Y Y * snd Y Y).left N (hInv Y N) -
      pullbackPicardClass (fst Y Y).left N (hInv Y N) -
      pullbackPicardClass (snd Y Y).left N (hInv Y N)) ?_ ?_
  · rw [sub_sub, sub_eq_zero] at key
    exact key
  · intro y
    have hy := (mem_kernelSet_iff Y N y).1 (hN y)
    rw [phi, sub_eq_zero] at hy
    simp only [map_sub, ← pullbackPicardClass_comp_hom, ← Over.comp_left, MonObj.comp_mul, lift_fst,
      lift_snd]
    rw [pullbackPicardClass_comp_point_eq_zero Y N y (toUnit Y), sub_zero, sub_eq_zero]
    change pullbackPicardClass (translate Y y).left N (hInv Y N) = _
    rw [hy, Over.id_left]
  · simp only [map_sub, ← pullbackPicardClass_comp_hom, ← Over.comp_left, MonObj.comp_mul, lift_fst,
      lift_snd]
    rw [← Hom.one_def, _root_.one_mul, Hom.one_def, pullbackPicardClass_comp_point_eq_zero Y N η[Y]
      (toUnit Y), sub_zero, sub_self]

/-- **`KLFinite`** from (a)+(b) and the seesaw on `Y × Y`. -/
theorem kernelSet_finite_of_seesaw [Stacks.Ample.IsInvertibleModule X.left L]
    (ha : KLSubAbelian X L) (hs : SeesawYY) (hamp : Scheme.Modules.IsAmple X.left L) :
    (kernelSet X L).Finite :=
  kernelSet_finite X L ha (ampleNotHomogeneous_of (homogeneousSquare_of hs) noAmpleNegInverse) hamp


/-! ### The seesaw on `Y × Y` from its descent half -/

/-- `φ^* ∘ ψ^* = (φ ≫ ψ)^*` on Picard groups. -/
theorem pullbackPicardHom_comp_apply {A B C : Scheme.{0}} (φ : A ⟶ B) (ψ : B ⟶ C)
    (m : C.picardGroup) :
    pullbackPicardHom φ (pullbackPicardHom ψ m) = pullbackPicardHom (φ ≫ ψ) m := by
  obtain ⟨M, hM, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq C.presheaf C.ringCatIsSheaf m
  have h1 := Stacks.SheafOfModules.pullbackPicardFun_picardClass ψ M hM
  have h2 := Stacks.SheafOfModules.pullbackPicardFun_picardClass (φ ≫ ψ) M hM
  change pullbackPicardHom φ (Stacks.SheafOfModules.pullbackPicardFun ψ _) =
    Stacks.SheafOfModules.pullbackPicardFun (φ ≫ ψ) _
  exact (congrArg (pullbackPicardHom φ) h1).trans
    ((pullbackPicardClass_comp_hom φ ψ M hM).symm.trans h2.symm)

/-- `(𝟙)^* = id` on Picard groups. -/
theorem pullbackPicardHom_id_apply {C : Scheme.{0}} (m : C.picardGroup) :
    pullbackPicardHom (𝟙 C) m = m := by
  obtain ⟨M, hM, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq C.presheaf C.ringCatIsSheaf m
  have h1 := Stacks.SheafOfModules.pullbackPicardFun_picardClass (𝟙 C) M hM
  change Stacks.SheafOfModules.pullbackPicardFun (𝟙 C) _ = _
  exact h1.trans (Stacks.SheafOfModules.pullbackPicardClass_id M hM)

/-- **The descent half of the seesaw on `Y × Y`** (Mumford §5 Cor. 6: `p₂_* Q` is invertible and
`Q ≅ p₂^* p₂_* Q` when `Q` is trivial on every fibre `Y × {y}`; Grauert with `h⁰ = 1` over the
reduced base `Y`). A class in `Pic(Y × Y)` vanishing on every `Y × {y}` comes from the second
factor. Open. -/
def SeesawDescends : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [GrpObj Y] [IsAbelianVariety ℂ Y] (c : (Y ⊗ Y).left.picardGroup),
    (∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y, pullbackPicardHom (lift (𝟙 Y) (toUnit Y ≫ y)).left c = 0) →
    ∃ m : Y.left.picardGroup, c = pullbackPicardHom (snd Y Y).left m

/-- **`SeesawYY` from its descent half**: restrict along the section `x ↦ (0, x)` of `p₂`. -/
theorem seesawYY_of (hs : SeesawDescends) : SeesawYY := by
  intro Y _ _ c hfib hzero
  obtain ⟨m, rfl⟩ := hs Y c hfib
  rw [pullbackPicardHom_comp_apply, ← Over.comp_left, lift_snd, Over.id_left,
    pullbackPicardHom_id_apply] at hzero
  rw [hzero, map_zero]

/-- **`KLFinite` from (a)+(b) and the descent half of the seesaw.** -/
theorem kernelSet_finite_of_descends [Stacks.Ample.IsInvertibleModule X.left L]
    (ha : KLSubAbelian X L) (hs : SeesawDescends) (hamp : Scheme.Modules.IsAmple X.left L) :
    (kernelSet X L).Finite :=
  kernelSet_finite_of_seesaw X L ha (seesawYY_of hs) hamp

/-- **`(c)` at `Y = X`**: an ample `L` on the surface is not homogeneous. -/
theorem not_isHomogeneous_of_descends (hs : SeesawDescends) [IsAbelianVariety ℂ X]
    [Stacks.Ample.IsInvertibleModule X.left L] (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) : ¬ IsHomogeneous X L :=
  ampleNotHomogeneous_of (homogeneousSquare_of (seesawYY_of hs)) noAmpleNegInverse X
    (by rw [hdim]; exact_mod_cast (by norm_num : (0 : ℕ) < 2)) L hamp

end AbelianPetri.KL

/-- **`KLFinite`** from (a)+(b), (c1) and (c2). -/
theorem AbelianPetri.KLVanish.klFinite_of (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L) (ha : AbelianPetri.KL.KLSubAbelian X L)
    (hs : AbelianPetri.KL.SeesawYY) : AbelianPetri.KLVanish.KLFinite X L :=
  AbelianPetri.KL.kernelSet_finite_of_seesaw X L ha hs hamp


namespace AbelianPetri.KLVanish

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

/-- **The Néron–Severi step**: under `Pic X = ℤ[L] + Pic⁰ X`, a class `c` with `(L · c) ≠ 0` has
`c² > 0` (`c = m L + p`, `(L · p) = (p · p) = 0`, so `(L · c) = m L²` and `c² = m² L²`). -/
theorem selfIntersection_pos_of_ns {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (c : Stacks.Picard.ofScheme X.left) (hc : β X hdim.le (cls L) c ≠ 0) :
    0 < β X hdim.le c c := by
  obtain ⟨m, hm⟩ := hNS c
  have hc' : c = m • cls L + (c - m • cls L) := by abel
  have hLp := β_cls_picZero hdim L hamp hNS hm
  have hpp := β_picZero_picZero hdim.le (hasCube X) hdim hm hm
  have hLL := β_cls_pos hdim L L hamp hamp
  have hpL : β X hdim.le (c - m • cls L) (cls L) = 0 := by rw [β_comm]; exact hLp
  rw [hc', β_add_right, β_zsmul_right, hLp, add_zero] at hc
  have hm0 : m ≠ 0 := fun h => hc (by rw [h, zero_mul])
  rw [hc', β_add_left, β_add_right, β_add_right, β_zsmul_left, β_zsmul_left, β_zsmul_right,
    β_zsmul_right, hLp, hpL, hpp]
  have : 0 < m * m := mul_self_pos.2 hm0
  nlinarith

end AbelianPetri.KLVanish


/-! ### the component of `K(L)` and the rank stratum of a two-term complex -/

namespace AbelianPetri.KL

/-- **An infinite subset of a closed set of a Noetherian space meets one irreducible component of
it in infinitely many points**: the closed set is a finite union of irreducible closed sets. -/
theorem exists_isIrreducible_inter_infinite {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] {Z S : Set T} (hZ : IsClosed Z) (hS : S.Infinite)
    (hSZ : S ⊆ Z) : ∃ C ⊆ Z, IsClosed C ∧ IsIrreducible C ∧ (C ∩ S).Infinite := by
  obtain ⟨F, hF, hFc, hFi, rfl⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  by_contra hne
  apply hS
  have hsub : S ⊆ ⋃ t ∈ F, t ∩ S := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.1 (hSZ hx)
    exact Set.mem_biUnion ht ⟨hxt, hx⟩
  refine (hF.biUnion fun t ht => ?_).subset hsub
  by_contra hinf
  exact hne ⟨t, Set.subset_sUnion_of_mem ht, hFc t ht, hFi t ht, hinf⟩

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

omit [GrpObj X] in
/-- **A `ℂ`-point is determined by its closed point** (Mathlib's `ext_of_apply_closedPoint_eq`,
`X` locally of finite type over `ℂ`). -/
theorem pointOf_injective [LocallyOfFiniteType X.hom] :
    Function.Injective (KLVanish.pointOf X) := fun a b h =>
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq X.hom (Over.w a) (Over.w b) h)

/-- **`K(L)` is closed** (named, true; Mumford, *Abelian Varieties* §8 (iv)): the `ℂ`-points `a`
with `t_a^* L ≅ L` are the closed points of a closed subset of `X`. It is the seesaw locus of
`m^* L ⊗ p₁^* L⁻¹ ⊗ p₂^* L⁻¹` along `p₁`, closed by Stacks'
`Cube.isClosed_setOf_isTrivial_fiber` on each affine chart; open is the bookkeeping from charts
of `X` to `pr₁` (the same as in `KLVanish.MumfordBaseChange`) and the identification of the fibre
over `a` with `t_a^* L ⊗ L⁻¹`. -/
def KLClosed (L : X.left.Modules) : Prop :=
  ∃ Z : Set X.left, IsClosed Z ∧ ∀ a, a ∈ kernelSet X L ↔ KLVanish.pointOf X a ∈ Z

end AbelianPetri.KL


namespace AbelianPetri.KL

open Matrix

/-- **Constant `h⁰` on `ℂ`-points of a reduced base makes the kernel locally free, universally**
(the algebra under `SeesawDescends`; Stacks 0BDL/07ZD). For `A` reduced of finite type over `ℂ`
and a matrix `d` over `A` whose kernel has dimension `r` at every `ℂ`-point, `A` is covered by
basic opens `D(f i)` over each of which `d` has a free kernel splitting of rank `r`
(`V U = 1`, `d U = 0`, `W d + U V = 1`), and such a splitting survives every base change
(`HasFreeKernelSplittingKernelRankStratum.map`). Proof: `Fit_{r-1}(coker dᵀ)` is the ideal of
`(a - r + 1)`-minors, zero by `KerDim.minorIdeal_eq_bot`; `Fit_r` is the ideal of
`(a - r)`-minors, which lies in no maximal ideal since each maximal ideal is a `ℂ`-point
(Nullstellensatz) at which the rank is `a - r`; then Stacks'
`exists_span_hasFreeKernelSplitting_kernelRankStratum`. -/
theorem exists_span_kernelSplitting_of_constant {A : Type} [CommRing A] [Algebra ℂ A]
    [IsReduced A] [Algebra.FiniteType ℂ A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A) (r : ℕ)
    (hφ : ∀ φ : A →ₐ[ℂ] ℂ, Module.finrank ℂ (LinearMap.ker (d.map φ).mulVecLin) = r) :
    ∃ (iv : Type) (f : iv → A), Ideal.span (Set.range f) = ⊤ ∧
      ∀ i, (d.map (algebraMap A (Localization.Away (f i)))).HasFreeKernelSplittingKernelRankStratum
        r := by
  classical
  have hpt : ∀ J : Ideal A, J.IsMaximal → ∃ φ : A →ₐ[ℂ] ℂ, ∀ x ∈ J, φ x = 0 := by
    intro J hJ
    haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
    letI := Ideal.Quotient.field J
    haveI : Module.Finite ℂ (A ⧸ J) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ J)
    have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ J)
    let e : ℂ ≃ₐ[ℂ] A ⧸ J := AlgEquiv.ofBijective (Algebra.ofId ℂ _) bij
    refine ⟨(e.symm : A ⧸ J →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ J), fun x hx => ?_⟩
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have h₂ : fittingIdeal (R := A) (M := d.cokerTransposeKernelRankStratum) (r : ℤ) = ⊤ := by
    by_contra hne
    obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨φ, hφJ⟩ := hpt J hJ
    have hr := Sard.KerDim.rank_add_finrank_ker (d.map φ)
    rw [hφ φ] at hr
    have htop : _root_.minorIdeal (d.map (φ : A →+* ℂ)) (a - r) = ⊤ := by
      rw [StacksDraft.MinorRank.minorIdeal_eq_top_iff_le_rank]
      change a - r ≤ (d.map φ).rank
      omega
    rw [StacksDraft.MinorRank.minorIdeal_map] at htop
    rw [fittingIdeal_cokerTranspose_kernelRankStratum, Sard.KerDim.minorIdeal_transpose] at hle
    have hbot : Ideal.map (φ : A →+* ℂ) (_root_.minorIdeal d (a - r)) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker]
      intro x hx
      exact hφJ x (hle hx)
    rw [hbot] at htop
    exact bot_ne_top htop
  have h₁ : fittingIdeal (R := A) (M := d.cokerTransposeKernelRankStratum) ((r : ℤ) - 1) = ⊥ := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact fittingIdeal_eq_bot_of_lt_zero (by norm_num)
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    refine Sard.KerDim.eq_zero_of_forall_algHom x fun φ => ?_
    have hra : r ≤ a := by
      have := Submodule.finrank_le (LinearMap.ker (d.map φ).mulVecLin)
      rwa [hφ φ, Module.finrank_fin_fun] at this
    have hk : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
    rw [hk, fittingIdeal_cokerTranspose_kernelRankStratum, Sard.KerDim.minorIdeal_transpose,
      show a - (r - 1) = a - r + 1 by omega, Sard.KerDim.minorIdeal_eq_bot d r hφ] at hx
    rw [Ideal.mem_bot.1 hx, map_zero]
  exact exists_span_hasFreeKernelSplitting_kernelRankStratum d r h₁ h₂

end AbelianPetri.KL

/-! ### an irreducible curve of `K(L)` is isotropic -/

namespace AbelianPetri.KL

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

/-- **The divisor of a curve** (named, true): on an abelian surface an irreducible closed `C ⊊ X`
with infinitely many points is the zero locus of a nonzero section of an invertible module. `C` has
codimension one, so it is a prime divisor; the local rings of `X` are regular
(`isRegularLocalRing_stalk_of_smooth_over_field`, `smooth_hom`), hence factorial
(`IsRegularLocalRing.uniqueFactorizationMonoid`), so `Pic X ≅ Cl X`
(`picardEquivWeilDivisorClassGroupOfForallUniqueFactorizationMonoid`) and `[C]` is `𝒪(C)` with its
canonical section. Open: from the Weil class `[C]` back to a module with a section cutting out
exactly `C` (the canonical section of `𝒪(D)` for an effective `D`). -/
def CurveSection : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
    topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ C : Set X.left, IsClosed C → IsIrreducible C → C ≠ Set.univ → C.Infinite →
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P) (s : Γ(P, ⊤)),
      s ≠ 0 ∧ ((zeroScheme X.left P s).support : Set X.left) = C

/-- **Translating a divisor** (named, true): `t_a^* P` with the section `t_a^* s` cuts out
`t_a⁻¹(Z(s))`, and its class is `t_a^* [P]`. Pullback of a section along an isomorphism. -/
def TranslateSection : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] (s : Γ(P, ⊤)), s ≠ 0 →
    ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X,
    ∃ (P' : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P') (s' : Γ(P', ⊤)),
      s' ≠ 0 ∧ cls P' = Stacks.Picard.schemePullbackClassHom (translate X a).left (cls P) ∧
      ((zeroScheme X.left P' s').support : Set X.left) =
        (translate X a).left.base ⁻¹' ((zeroScheme X.left P s).support : Set X.left)

/-- **Theorem of the square, on classes** (named, true; Mumford §6 Cor. 4): `t_a^* c - c ∈ Pic⁰`
for every class `c`. From the cube relation (as `KL.phi_mul`) at `(x, y, a)` with `a^* c = 0`. -/
def TranslateSubPicZero : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (c : Stacks.Picard.ofScheme X.left) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X),
    Stacks.Picard.schemePullbackClassHom (translate X a).left c - c ∈ Faltings.picZero ℂ X

/-- **Disjoint divisors meet in degree zero** (named, true): if the zero loci of `s` and `s'` are
disjoint then `β([P], [P']) = 0`. Stacks 0BEU gives `β(P', P) = (P · Z(s'))`, and `P` restricted
to `Z(s')` has the nowhere-vanishing section `s|`, so it is trivial there and its degree is `0`. -/
def DisjointSectionsZero : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (P P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    [Stacks.Ample.IsInvertibleModule X.left P'] (s : Γ(P, ⊤)) (s' : Γ(P', ⊤)), s ≠ 0 → s' ≠ 0 →
    Disjoint ((zeroScheme X.left P s).support : Set X.left)
      ((zeroScheme X.left P' s').support : Set X.left) →
    β X hdim.le (cls P) (cls P') = 0

/-- **`(L · D) > 0`** for `L` ample and `D` the nonempty zero locus of a nonzero section of `P`
(Stacks 0BEU then 0BEV, as in `KLVanish.section_eq_zero`). -/
theorem β_cls_pos_of_section {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
    (hamp : Scheme.Modules.IsAmple X.left L)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P] (s : Γ(P, ⊤)) (hs : s ≠ 0)
    (hne : ((zeroScheme X.left P s).support : Set X.left).Nonempty) :
    0 < β X hdim.le (cls L) (cls P) := by
  haveI : Nonempty (zeroScheme X.left P s).subscheme := by
    obtain ⟨x, hx⟩ := hne
    rw [← Scheme.IdealSheafData.range_subschemeι] at hx
    obtain ⟨y, -⟩ := hx
    exact ⟨y⟩
  haveI := Koszul.isEffectiveCartierDivisor_zeroScheme P s hs
  have h1 := dim_zeroScheme hdim P s hs
  have hpos := intersectionNumber_pos ℂ X.hom (zeroScheme X.left P s).subschemeι 1 h1
    (fun t : Fin 1 => ![P, L] t.succ) (fun j => by fin_cases j; exact hamp)
  rw [β_comm, β_cls,
    intersectionNumber_eq_of_isEffectiveCartierDivisor' ℂ X.hom (𝟙 X.left) 1 hdim.le ![P, L]
      (zeroScheme X.left P s) (Koszul.nonempty_iso_zeroScheme P s hs).some,
    intersectionNumber_congr_immersion ℂ X.hom (Category.comp_id _)]
  omega

/-- `t_a (b) = b a` on points. -/
theorem translate_pointOf {X : Over (Spec (.of ℂ))} [GrpObj X]
    (a b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (translate X a).left.base (KLVanish.pointOf X b) = KLVanish.pointOf X (b * a) := by
  rw [← comp_translate]
  show _ = ((b ≫ translate X a).left).base _
  rw [Over.comp_left]
  exact (Scheme.Hom.comp_apply b.left (translate X a).left (IsLocalRing.closedPoint ℂ)).symm

/-- **A curve of `K(L)` misses its translate by a point outside `K(L)`**: a common point would
give a closed one `b` (the intersection is closed in the quasi-compact `X`), with `b` and `b a` in
`K(L)`, so `a ∈ K(L)`. -/
theorem disjoint_translate {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (C : Set X.left)
    (hCc : IsClosed C) (hCK : ∀ b, KLVanish.pointOf X b ∈ C → b ∈ kernelSet X L)
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (ha : a ∉ kernelSet X L) :
    Disjoint C ((translate X a).left.base ⁻¹' C) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx1, hx2⟩
  have hcl : IsClosed (C ∩ (translate X a).left.base ⁻¹' C) :=
    hCc.inter (hCc.preimage (translate X a).left.continuous)
  obtain ⟨y, ⟨hy1, hy2⟩, hyc⟩ := hcl.exists_closed_singleton ⟨x, hx1, hx2⟩
  obtain ⟨b, rfl⟩ := KLVanish.exists_pointOf X y hyc
  have hb := hCK b hy1
  have hba : b * a ∈ kernelSet X L := by
    apply hCK
    rw [← translate_pointOf]
    exact hy2
  rw [mem_kernelSet_iff] at hb hba
  apply ha
  rw [mem_kernelSet_iff]
  rw [phi_mul, hb, zero_add] at hba
  exact hba

end AbelianPetri.KL


/-! ### the seesaw from local triviality, and base-change complex -/

namespace AbelianPetri.KL

open Stacks.SheafOfModules (pullbackPicardClass pullbackPicardHom)

/-- `φ^* [Q] = [φ^* Q]`. -/
theorem pullbackPicardHom_picardClass {A C : Scheme.{0}} (φ : A ⟶ C) (Q : C.Modules)
    (hQ : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatIsSheaf Q) :
    pullbackPicardHom φ (Stacks.SheafOfModules.picardClass C.presheaf C.ringCatIsSheaf Q hQ) =
      pullbackPicardClass φ Q hQ := by
  change Stacks.SheafOfModules.pullbackPicardFun φ _ = _
  exact Stacks.SheafOfModules.pullbackPicardFun_picardClass φ Q hQ

/-- **The seesaw, local half** (named, true; Mumford §5 Cor. 6, Hartshorne III.12.9): an invertible
`Q` on `Y × Y` trivial on every fibre `Y × {y}` of `p₂` is trivial over `p₂⁻¹ U` for an open
neighbourhood `U` of every point of `Y`. Route: the points with trivial fibre form a closed set
(`Cube.isClosed_setOf_isTrivial_fiber`) containing every closed point, hence all of `Y`; at each
point `H0BaseChangeComplex` gives a chart `Spec A` and `d` with `H⁰(Q_B) = ker(d ⊗ B)`;
`h⁰ = 1` at every `ℂ`-point, so `KL.exists_span_kernelSplitting_of_constant` makes the kernel free
of rank one over basic opens `D(f)`, universally; its generator is a section of `Q` over
`p₂⁻¹ D(f)` which restricts to a generator on every fibre, hence generates `Q` there (Nakayama on
the stalks). Open: that last step, and `A` reduced of finite type (an open of the variety `Y`). -/
def SeesawOpen : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [GrpObj Y] [IsAbelianVariety ℂ Y] (Q : (Y ⊗ Y).left.Modules)
    (hQ : Stacks.SheafOfModules.IsInvertible (Y ⊗ Y).left.presheaf (Y ⊗ Y).left.ringCatIsSheaf Q),
    (∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y,
      pullbackPicardClass (lift (𝟙 Y) (toUnit Y ≫ y)).left Q hQ = 0) →
    ∀ z : Y.left, ∃ U : Y.left.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.pullback ((snd Y Y).left ⁻¹ᵁ U).ι).obj Q ≅ SheafOfModules.unit _)

/-- **`SeesawYY` from the local half**, by Stacks' gluing `Cube.nonempty_iso_unit_of_locally`
along the section `x ↦ (0, x)` of `p₂` (`Y × Y = Y ×_ℂ Y`, `p₂ = pullback.snd`). -/
theorem seesawYY_of_open (h : SeesawOpen) : SeesawYY := by
  intro Y _ _ c hfib hzero
  obtain ⟨Q, hQ, rfl⟩ :=
    Stacks.SheafOfModules.exists_picardClass_eq (Y ⊗ Y).left.presheaf (Y ⊗ Y).left.ringCatIsSheaf c
  have hfib' : ∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y,
      pullbackPicardClass (lift (𝟙 Y) (toUnit Y ≫ y)).left Q hQ = 0 := fun y =>
    (pullbackPicardHom_picardClass _ Q hQ).symm.trans (hfib y)
  let δ := (lift (toUnit Y ≫ η[Y]) (𝟙 Y)).left
  have hδ : δ ≫ pullback.snd Y.hom Y.hom = 𝟙 Y.left := by
    change δ ≫ (snd Y Y).left = 𝟙 Y.left
    rw [← Over.comp_left, lift_snd, Over.id_left]
  have h0 : pullbackPicardClass δ Q hQ = 0 :=
    (pullbackPicardHom_picardClass _ Q hQ).symm.trans hzero
  have h0' := (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff δ Q hQ).1 h0
  have hδL : Nonempty ((Scheme.Modules.pullback δ).obj Q ≅ SheafOfModules.unit _) :=
    ⟨(Stacks.ProjectiveBundleQuotients.pullbackIso δ).app Q ≪≫ h0'.some⟩
  obtain ⟨e⟩ := AlgebraicGeometry.Cube.nonempty_iso_unit_of_locally Y.hom Y.hom Q δ hδ hδL
    (h Y Q hQ hfib')
  exact (Stacks.SheafOfModules.picardClass_eq_zero_iff _ _ _ _).2 ⟨e⟩

/-- **`SeesawDescends` from `SeesawYY`** (so the two are equivalent, with `seesawYY_of`): for `c`
vanishing on every `Y × {y}`, put `m = s^* c` with `s : x ↦ (0, x)`; `c - p₂^* m` vanishes on every
`Y × {y}` (`p₂^* m` restricts to the pullback of `m` through a point) and on `{0} × Y`. -/
theorem seesawDescends_of_yy (h : SeesawYY) : SeesawDescends := by
  intro Y _ _ c hfib
  refine ⟨pullbackPicardHom (lift (toUnit Y ≫ η[Y]) (𝟙 Y)).left c, ?_⟩
  refine sub_eq_zero.1 (h Y _ (fun y => ?_) ?_)
  · rw [map_sub, hfib y, zero_sub, neg_eq_zero, pullbackPicardHom_comp_apply, ← Over.comp_left,
      lift_snd]
    obtain ⟨M, hM, hMc⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.left.presheaf
      Y.left.ringCatIsSheaf (pullbackPicardHom (lift (toUnit Y ≫ η[Y]) (𝟙 Y)).left c)
    rw [← hMc]
    haveI : Stacks.Ample.IsInvertibleModule Y.left M := hM
    exact (pullbackPicardHom_picardClass _ M hM).trans
      (pullbackPicardClass_comp_point_eq_zero Y M y (toUnit Y))
  · rw [map_sub, pullbackPicardHom_comp_apply, ← Over.comp_left, lift_snd, Over.id_left,
      pullbackPicardHom_id_apply, sub_self]

end AbelianPetri.KL



/-! ### the curve pieces -/

namespace AbelianPetri.KL

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

/-- `g ≫ t_b = g · b`. -/
theorem comp_translate_gen {B X : Over (Spec (.of ℂ))} [GrpObj X] (g : B ⟶ X)
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : g ≫ translate X b = g * (toUnit B ≫ b) := by
  rw [translate, MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (g ≫ toUnit X)]

/-- `t_b ≫ t_c = t_{b c}`. -/
theorem translate_comp_translate {X : Over (Spec (.of ℂ))} [GrpObj X]
    (b c : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : translate X b ≫ translate X c = translate X (b * c) := by
  rw [comp_translate_gen, translate, translate, mul_assoc, ← MonObj.comp_mul]

/-- `t_1 = 𝟙`. -/
theorem translate_one {X : Over (Spec (.of ℂ))} [GrpObj X] : translate X 1 = 𝟙 X := by
  rw [translate, MonObj.comp_one, mul_one]

/-- Translations are isomorphisms. -/
instance isIso_translate_left {X : Over (Spec (.of ℂ))} [GrpObj X]
    (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : IsIso (translate X a).left := by
  have : IsIso (translate X a) := ⟨⟨translate X a⁻¹, by
    rw [translate_comp_translate, mul_inv_cancel, translate_one], by
    rw [translate_comp_translate, inv_mul_cancel, translate_one]⟩⟩
  exact inferInstanceAs (IsIso ((Over.forget _).map (translate X a)))

/-- **`TranslateSubPicZero`**: `KLVanish.phi_mem_picZero` on a representative. -/
theorem translateSubPicZero : TranslateSubPicZero := by
  intro X _ _ c a
  have hM := KLVanish.phi_mem_picZero (picardRep c) a
  have hc : cls (picardRep c) = c := picardClass_picardRep c
  rw [KLVanish.phi_eq, hc] at hM
  exact hM

/-- **`TranslateSection`**: pull `(P, s)` back along the isomorphism `t_a` (Stacks 0B6Y for the
zero scheme, `pullbackGlobalSections_ne_zero_of_isIso` for `s' ≠ 0`). -/
theorem translateSection : TranslateSection := by
  intro X _ _ P _ s hs a
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property P :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (translate X a).left).obj P) :=
    isInvertible_pullbackObj (translate X a).left P
  refine ⟨(Scheme.Modules.pullback (translate X a).left).obj P, inferInstance,
    pullbackGlobalSections (translate X a).left P s,
    Stacks.ChernCap42.pullbackGlobalSections_ne_zero_of_isIso P s hs (translate X a).left, ?_, ?_⟩
  · rw [← schemePullbackClass_cls (translate X a).left P]
    rfl
  · rw [GoodNeighbourhood.zeroScheme_pullback_eq_comap, Scheme.IdealSheafData.support_comap]
    rfl

/-- **`DisjointSectionsZero`**: by 0BEU `β(P', P) = deg (P|_{Z(s')})`, and `s|_{Z(s')}` vanishes
nowhere (its zero scheme is `Z(s) ∩ Z(s') = ∅`, Stacks 0B6Y), so `P|_{Z(s')}` is trivial. -/
theorem disjointSectionsZero : DisjointSectionsZero := by
  intro X _ _ hdim P P' _ _ s s' hs hs' hdisj
  haveI := Koszul.isEffectiveCartierDivisor_zeroScheme P' s' hs'
  rw [β_comm, β_cls,
    intersectionNumber_eq_of_isEffectiveCartierDivisor' ℂ X.hom (𝟙 X.left) 1 hdim.le ![P', P]
      (zeroScheme X.left P' s') (Koszul.nonempty_iso_zeroScheme P' s' hs').some,
    intersectionNumber_congr_immersion ℂ X.hom (Category.comp_id _)]
  set D := zeroScheme X.left P' s'
  have hfam : (fun t : Fin 1 => ![P', P] t.succ) = fun _ => P :=
    funext fun t => by fin_cases t; rfl
  rw [intersectionNumber_congr_family ℂ X.hom D.subschemeι 1 _ hfam]
  erw [intersectionNumber_one_eq_invertibleCurveDegree]
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.sheaf.obj
      X.left.ringCatSheaf.property P :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ inferInstance
  haveI : Stacks.Ample.IsInvertibleModule D.subscheme
      ((Scheme.Modules.pullback D.subschemeι).obj P) :=
    isInvertible_pullbackObj D.subschemeι P
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible D.subscheme.sheaf.obj
      D.subscheme.ringCatSheaf.property ((Scheme.Modules.pullback D.subschemeι).obj P) :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ inferInstance
  set s0 := pullbackGlobalSections D.subschemeι P s
  have hnv : ∀ x, x ∈ Stacks.Ample.nonvanishingLocus
      ((Scheme.Modules.pullback D.subschemeι).obj P) s0 := by
    intro x
    rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme,
      GoodNeighbourhood.zeroScheme_pullback_eq_comap]
    intro hx
    have h2 : x ∈ ((zeroScheme X.left P s).comap D.subschemeι).support := hx
    rw [Scheme.IdealSheafData.support_comap] at h2
    have h3 : D.subschemeι x ∈ (D.support : Set X.left) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.1 hdisj h2 h3
  have hiso := isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ
    ((Scheme.Modules.pullback D.subschemeι).obj P) (Stacks.SheafOfModules.sectionsOfTop _ s0)
    ((nonvanishingLocus_sectionsOfTop_eq _ s0).trans (Set.eq_univ_of_forall hnv))
  exact invertibleCurveDegree_eq_zero_of_iso_unit ℂ _ _ _
    (asIso (((Scheme.Modules.pullback D.subschemeι).obj P).unitHomEquiv.symm
      (Stacks.SheafOfModules.sectionsOfTop _ s0))).symm

/-- **A curve is a prime divisor** (named, true): an infinite irreducible closed `C ⊊ X` on an
abelian surface is the support of a prime divisor (its reduced structure is integral; `C` has
codimension one because `dim C = 1` and `X` is a surface: Stacks `codimension_closureSingleton_eq_one_iff`
plus the dimension formula for varieties). -/
def CurvePrimeDivisor : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
    topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ C : Set X.left, IsClosed C → IsIrreducible C → C ≠ Set.univ → C.Infinite →
    ∃ Z : PrimeDivisor X.left, Z.support = C

/-- **`CurveSection` from `CurvePrimeDivisor`**: the local rings of `X` are regular
(`isRegularLocalRing_stalk_of_smooth_over_field`), hence factorial, so the ideal sheaf of a prime
divisor is an effective Cartier divisor (`PrimeDivisor.isEffectiveCartierDivisor_idealSheaf`), and
`𝒪(D)` with its canonical section cuts out `D` (`zeroScheme_canonicalSections`), the section being
nonzero (`canonicalSections_eval_top_ne_zero`). -/
theorem curveSection_of (h : CurvePrimeDivisor) : CurveSection := by
  intro X _ _ hdim C hCc hCi hCne hCinf
  obtain ⟨Z, hZ⟩ := h X hdim C hCc hCi hCne hCinf
  have hufd : ∀ x : X.left, UniqueFactorizationMonoid (X.left.presheaf.stalk x) := fun x => by
    haveI := smooth_hom X
    haveI := isRegularLocalRing_stalk_of_smooth_over_field X.hom x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  have hD := PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hufd Z
  haveI := hD
  refine ⟨Stacks.Divisors.modulesInvertibleSheaf Z.idealSheaf, inferInstance,
    (Stacks.Divisors.canonicalSections Z.idealSheaf).eval (Opposite.op ⊤),
    canonicalSections_eval_top_ne_zero _ hD, ?_⟩
  rw [Stacks.Divisors.zeroScheme_canonicalSections]
  exact hZ

end AbelianPetri.KL


namespace AbelianPetri.KL

open TopologicalSpace in
/-- **`CurvePrimeDivisor`**: the reduced structure on `C` is integral; its generic point `ξ` has
`closure {ξ} = C`, and in the poset of irreducible closed subsets `{x} < C < X` (`x` a closed point
of `C`, `C` infinite, `C ≠ X`), so `height C ≥ 1`, `coheight C ≥ 1` and
`height + coheight ≤ dim X = 2` give codimension `1`. -/
theorem curvePrimeDivisor : CurvePrimeDivisor := by
  intro X _ _ hdim C hCc hCi hCne hCinf
  let Zc : Closeds X.left := ⟨C, hCc⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Zc
  have hsupp : (I.support : Set X.left) = C := by
    rw [Stacks.AffineClosedUnion.support_vanishingIdeal Zc]
    rfl
  have hrange : Set.range I.subschemeι = C := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
  haveI : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme X.left _ (hrange.symm ▸ hCi)
  haveI hint : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hξ : closure ({I.subschemeι (genericPoint I.subscheme)} : Set X.left) = C := by
    have h1 := (genericPoint_spec I.subscheme).image I.subschemeι.continuous
    rw [Set.image_univ, hrange, hCc.closure_eq] at h1
    exact h1.def
  refine ⟨⟨I, hint, ?_⟩, hsupp⟩
  let B := IrreducibleCloseds.closureSingleton (I.subschemeι (genericPoint I.subscheme))
  show codimension B = 1
  have hBC : (B : Set X.left) = C := hξ
  obtain ⟨x, hxC, hxc⟩ := hCc.exists_closed_singleton hCi.nonempty
  have hB'B : IrreducibleCloseds.closureSingleton x < B := by
    rw [← SetLike.coe_ssubset_coe, IrreducibleCloseds.coe_closureSingleton, hBC, hxc.closure_eq]
    exact ⟨Set.singleton_subset_iff.2 hxC, fun h => hCinf ((Set.finite_singleton x).subset h)⟩
  have hBBt : B < IrreducibleCloseds.closureSingleton (genericPoint X.left) := by
    rw [← SetLike.coe_ssubset_coe, hBC, IrreducibleCloseds.coe_closureSingleton,
      (genericPoint_spec X.left).def]
    exact Set.ssubset_univ_iff.2 hCne
  have hh : Order.height B ≠ 0 := fun h => (Order.height_eq_zero.1 h).not_lt hB'B
  have hc : Order.coheight B ≠ 0 := fun h => (Order.coheight_eq_zero.1 h).not_lt hBBt
  have hk : ((Order.height B + Order.coheight B : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) := by
    have hK : Order.krullDim (IrreducibleCloseds X.left) = ((2 : ℕ) : WithBot ℕ∞) := hdim
    rw [← hK, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) B)
  have hk' : Order.height B + Order.coheight B ≤ 2 := WithBot.coe_le_coe.1 hk
  rw [codimension_eq_coheight]
  generalize Order.height B = h at hh hk'
  generalize Order.coheight B = c at hc hk' ⊢
  induction h using ENat.recTopCoe with
  | top => simp at hk'
  | coe h =>
    induction c using ENat.recTopCoe with
    | top => simp at hk'
    | coe c =>
      norm_cast at hh hc hk' ⊢
      omega

end AbelianPetri.KL
