/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.FlatInTrivialProof
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImageOverOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyPrincipal
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ContractExceptionalCurveAmple
import Mordell.AbelianVariety.PicZero
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.Cube.Main
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.SurfaceEulerCharacteristic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CodimensionOne
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IntegralGenericWitness
import StacksFrontier.AlgebraicGeometry.F6Rank89.CoheightOfSurface
import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
import StacksFrontier.AlgebraicGeometry.CodimensionOneDivisor.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionNonvanishing
import Mordell.AlgebraicGeometry.Surface.IntersectionCartierDivisor

/-!
# `DegreeDivisible` is proved

On the abelian surface with `Pic X = ℤ[L] + Pic⁰ X`, `2χ(L)` divides `c₁(G)·H` for every coherent
`G` (`degreeDivisible`). The intersection form `β` on `Pic X` (Stacks `picardIntersection`):
`β(ℓ, p) = 0` for `p ∈ Pic⁰` (`β_picZero_right`: theorem of the cube, `deg [2] = 16`,
`[2]^*p = 2p`, `[-1]^*p = -p`), `β(ℓ, ℓ) = 2χ(L)` (`β_cls_self`), so `2χ(L) ∣ β(ℓ, c)` for every
class `c` (`dvd_β`). An integral curve is an effective Cartier divisor (regular, hence factorial,
stalks), so `2χ(L) ∣ (L·E)` (`dvd_curve`); a sheaf of rank 0 has `c₁·H = Σ m_Z (L·Z)` (Stacks
0BEN), and dévissage (01YG) concludes (`degreeDivisible_of`). `SurfaceBackground45`,
`mainTheorem_of_45`: the theorem from 7 named statements.

Three lemmas are copied from library modules not built here (`DominantPullback`,
`IsomorphismInvariance`, `ExceptionalCurveOntoMap`) and re-proved.
-/


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace AbelianPetri.DegDiv

/-! Copied from `StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DominantPullback`
and `.IsomorphismInvariance` (modules not built in this checkout; their imports are). -/

theorem selfIntersectionNumber_pullback_of_isDominant' (k : Type) [Field k] {Y X : Scheme.{0}}
    (pY : Y ⟶ Spec (.of k)) (pX : X ⟶ Spec (.of k)) [IsProper pY] [IsProper pX] [IsIntegral Y]
    [IsIntegral X] (f : Y ⟶ X) (hf : f ≫ pX = pY) (d : ℕ) [IsDominant f] [LocallyOfFiniteType f]
    (hY : topologicalKrullDim Y = (d : WithBot ℕ∞)) (hX : topologicalKrullDim X = (d : WithBot ℕ∞))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    selfIntersectionNumber k pY (𝟙 Y) d hY.le ((Scheme.Modules.pullback f).obj L) =
      (degreeOver f : ℤ) * selfIntersectionNumber k pX (𝟙 X) d hX.le L := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian pX
  have hP : IsProper (𝟙 Y ≫ f) := isProper_comp_of_structureMap k pY pX f hf (𝟙 Y)
  have : IsProper f := by
    have : IsProper (f ≫ pX) := by rw [hf]; infer_instance
    exact IsProper.of_comp f pX
  have : Surjective (𝟙 Y ≫ f) := by
    rw [Category.id_comp]
    refine ⟨fun x => ?_⟩
    have hx := (isDominant_iff f).mp ‹IsDominant f› x
    rwa [f.isClosedMap.isClosed_range.closure_eq] at hx
  have : Surjective (𝟙 Y ≫ f).imageι := surjective_imageι (𝟙 Y ≫ f)
  have : IsIso (𝟙 Y ≫ f).imageι :=
    isIso_of_isClosedImmersion_of_surjective (𝟙 Y ≫ f).imageι
  have : IsIntegral (𝟙 Y ≫ f).image := Stacks.Chow.isIntegral_image (𝟙 Y ≫ f)
  have : IsProper (𝟙 Y ≫ f).toImage := Stacks.Chow.isProper_toImage (𝟙 Y ≫ f)
  have hIm : topologicalKrullDim (𝟙 Y ≫ f).image = (d : WithBot ℕ∞) :=
    (IsHomeomorph.topologicalKrullDim_eq (𝟙 Y ≫ f).imageι
      (isHomeomorph_iff_isEmbedding_surjective.mpr
        ⟨(𝟙 Y ≫ f).imageι.isEmbedding, (𝟙 Y ≫ f).imageι.surjective⟩)).trans hX
  have hpull := intersectionNumber_pullback_eq_degreeOver_mul k pY pX f hf (𝟙 Y) d hY
    (fun _ : Fin d => L) hIm
  have : IsDominant (𝟙 Y ≫ f).toImage := by
    refine (isDominant_iff _).mpr (Function.Surjective.denseRange fun y => ?_)
    obtain ⟨a, ha⟩ := (𝟙 Y ≫ f).surjective ((𝟙 Y ≫ f).imageι y)
    refine ⟨a, imageι_injective (𝟙 Y ≫ f) ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι, ha]
  have hdeg : degreeOver f = degreeOver (𝟙 Y ≫ f).toImage :=
    degreeOver_eq_degreeOver_of_isIso f (𝟙 Y ≫ f).toImage (𝟙 Y ≫ f).imageι
      ((𝟙 Y ≫ f).toImage_imageι.trans (Category.id_comp f))
  have hint : intersectionNumber k pX (𝟙 Y ≫ f).imageι d hIm.le (fun _ : Fin d => L) =
      intersectionNumber k pX (𝟙 X) d hX.le (fun _ : Fin d => L) :=
    intersectionNumber_eq_intersectionNumber_id k pX (𝟙 Y ≫ f).imageι d hIm.le hX.le _
  rw [selfIntersectionNumber_eq_intersectionNumber, selfIntersectionNumber_eq_intersectionNumber,
    hpull, hdeg, hint]

theorem degreeOver_eq_one_of_isIso' {Y X : Scheme.{0}} (g : Y ⟶ X) [IsIntegral Y]
    [IsIntegral X] [IsIso g] [LocallyOfFiniteType g] [IsDominant g] :
    degreeOver g = 1 := by
  let : Algebra X.functionField Y.functionField := (dominantFunctionFieldMap g).toAlgebra
  rw [degreeOver_eq_finrank g rfl]
  have hb : Function.Bijective (algebraMap X.functionField Y.functionField) :=
    bijective_dominantFunctionFieldMap_of_isIso g
  exact (AlgEquiv.ofBijective (Algebra.ofId X.functionField Y.functionField)
    hb).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)

/-- The two members of a pair of invertible modules are invertible (copied from
`AutomorphismIntersectionGrowth`). -/
instance isInvertible_vecCons_two' {X : Scheme.{0}} (A B : X.Modules)
    [hA : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    [hB : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B] (j : Fin 2) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![A, B] j) :=
  Fin.cases hA (fun j => Fin.cases hB (fun j => j.elim0) j) j

/-! ### The intersection form on `Pic(X)` -/

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- The intersection form on `Pic(X)` of a surface. -/
noncomputable def β (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞))
    (c d : Stacks.Picard.ofScheme X.left) : ℤ :=
  picardIntersection ℂ X.hom (𝟙 X.left) 2 hd ![c, d]

variable {X} (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞))

theorem β_add_left (a b c : Stacks.Picard.ofScheme X.left) :
    β X hd (a + b) c = β X hd a c + β X hd b c := by
  have h := (picardIntersection ℂ X.hom (𝟙 X.left) 2 hd).map_update_add ![a, c] 0 a b
  have e : ∀ x, Function.update ![a, c] 0 x = ![x, c] := fun x => by
    funext j; fin_cases j <;> rfl
  simp only [e] at h
  exact h

theorem β_comm (a b : Stacks.Picard.ofScheme X.left) : β X hd a b = β X hd b a := by
  unfold β
  rw [picardIntersection_apply, picardIntersection_apply,
    ← intersectionNumber_comp_perm ℂ X.hom (𝟙 X.left) 2 hd _ (Equiv.swap 0 1)]
  exact intersectionNumber_congr_family ℂ X.hom (𝟙 X.left) 2 hd
    (funext fun j => by fin_cases j <;> rfl)

theorem β_add_right (a b c : Stacks.Picard.ofScheme X.left) :
    β X hd c (a + b) = β X hd c a + β X hd c b := by
  rw [β_comm, β_add_left, β_comm hd a, β_comm hd b]

/-- `β` as a biadditive map. -/
noncomputable def βHom : Stacks.Picard.ofScheme X.left →+ Stacks.Picard.ofScheme X.left →+ ℤ :=
  AddMonoidHom.mk' (fun c => AddMonoidHom.mk' (β X hd c) (β_add_right hd · · c))
    (fun a b => by ext c; exact β_add_left hd a b c)

theorem βHom_apply (a b : Stacks.Picard.ofScheme X.left) : βHom hd a b = β X hd a b := rfl

theorem β_neg_left (a c : Stacks.Picard.ofScheme X.left) : β X hd (-a) c = -β X hd a c := by
  rw [← βHom_apply, map_neg]; rfl

theorem β_neg_right (a c : Stacks.Picard.ofScheme X.left) : β X hd c (-a) = -β X hd c a := by
  rw [β_comm, β_neg_left, β_comm]

theorem β_sub_left (a b c : Stacks.Picard.ofScheme X.left) :
    β X hd (a - b) c = β X hd a c - β X hd b c := by
  rw [sub_eq_add_neg, β_add_left, β_neg_left, ← sub_eq_add_neg]

theorem β_sub_right (a b c : Stacks.Picard.ofScheme X.left) :
    β X hd c (a - b) = β X hd c a - β X hd c b := by
  rw [β_comm, β_sub_left, β_comm hd a, β_comm hd b]

theorem β_zsmul_left (n : ℤ) (a c : Stacks.Picard.ofScheme X.left) :
    β X hd (n • a) c = n * β X hd a c := by
  rw [← βHom_apply, map_zsmul]; rfl

theorem β_zsmul_right (n : ℤ) (a c : Stacks.Picard.ofScheme X.left) :
    β X hd c (n • a) = n * β X hd c a := by
  rw [β_comm, β_zsmul_left, β_comm]

open ExceptionalCurveContraction in
/-- On classes of modules, `β` is the intersection number. -/
theorem β_cls (A B : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left A]
    [Stacks.Ample.IsInvertibleModule X.left B] :
    β X hd (cls A) (cls B) = intersectionNumber ℂ X.hom (𝟙 X.left) 2 hd ![A, B] := by
  rw [← picardIntersection_picardClass ℂ X.hom (𝟙 X.left) 2 hd ![A, B]]
  unfold β
  congr 1
  funext j; fin_cases j <;> rfl

theorem intersectionNumber_const_two (A : X.left.Modules)
    [SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 A] :
    intersectionNumber ℂ X.hom (𝟙 X.left) 2 hd (fun _ => A) =
      intersectionNumber ℂ X.hom (𝟙 X.left) 2 hd ![A, A] :=
  intersectionNumber_congr_family ℂ X.hom (𝟙 X.left) 2 hd (funext fun j => by fin_cases j <;> rfl)

open ExceptionalCurveContraction in
/-- **[Stacks 0BET] on classes**: `β(f^* c, f^* c) = deg f · β(c, c)`. -/
theorem β_pullback_self (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (f : X.left ⟶ X.left) (hf : f ≫ X.hom = X.hom) [IsDominant f] [LocallyOfFiniteType f]
    (c : Stacks.Picard.ofScheme X.left) :
    β X hd (Stacks.Picard.schemePullbackClassHom f c) (Stacks.Picard.schemePullbackClassHom f c) =
      (degreeOver f : ℤ) * β X hd c c := by
  let N : X.left.Modules := picardRep c
  have hNc : cls N = c := picardClass_picardRep c
  have : Stacks.Ample.IsInvertibleModule X.left ((Scheme.Modules.pullback f).obj N) :=
    isInvertible_pullbackObj f N
  have hpc : Stacks.Picard.schemePullbackClassHom f c =
      cls ((Scheme.Modules.pullback f).obj N) := by
    rw [← schemePullbackClass_cls f N, hNc]
    rfl
  have h1 : β X hd (cls ((Scheme.Modules.pullback f).obj N))
      (cls ((Scheme.Modules.pullback f).obj N)) = (degreeOver f : ℤ) * β X hd (cls N) (cls N) := by
    rw [β_cls, β_cls]
    have key := selfIntersectionNumber_pullback_of_isDominant' ℂ X.hom X.hom f hf 2 hdim hdim N
    rw [selfIntersectionNumber_eq_intersectionNumber,
      selfIntersectionNumber_eq_intersectionNumber] at key
    rw [← intersectionNumber_const_two, ← intersectionNumber_const_two]
    exact key
  rw [hpc]
  rw [hNc] at h1
  exact h1

/-- `β` is invariant under an automorphism of `X` over `ℂ`. -/
theorem β_pullback_iso (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (f : X.left ⟶ X.left) (hf : f ≫ X.hom = X.hom) [IsIso f] (a b : Stacks.Picard.ofScheme X.left) :
    β X hd (Stacks.Picard.schemePullbackClassHom f a) (Stacks.Picard.schemePullbackClassHom f b) =
      β X hd a b := by
  have : IsDominant f := (isDominant_iff f).mpr
    (Function.Surjective.denseRange f.homeomorph.surjective)
  have h1 : degreeOver f = 1 := degreeOver_eq_one_of_isIso' f
  have hs : ∀ c, β X hd (Stacks.Picard.schemePullbackClassHom f c)
      (Stacks.Picard.schemePullbackClassHom f c) = β X hd c c := fun c => by
    rw [β_pullback_self hd hdim f hf, h1]; simp
  have hab := hs (a + b)
  rw [map_add, β_add_left, β_add_right, β_add_right, β_add_left, β_add_right, β_add_right,
    hs a, hs b] at hab
  have := β_comm hd b a
  have := β_comm hd (Stacks.Picard.schemePullbackClassHom f b)
      (Stacks.Picard.schemePullbackClassHom f a)
  linarith

/-- The inversion `[-1]` of `X`. -/
noncomputable abbrev invX : X ⟶ X := GrpObj.inv

omit [IsAbelianVariety ℂ X] in
theorem invX_comp_invX : (invX (X := X)).left ≫ (invX (X := X)).left = 𝟙 X.left := by
  rw [← Over.comp_left]
  change ((GrpObj.inv : X ⟶ X) ≫ GrpObj.inv).left = _
  rw [← CategoryTheory.GrpObj.zpow_id_neg_one, GrpObj.comp_zpow,
    Category.comp_id, ← zpow_mul]
  norm_num

instance isIso_invX_left : IsIso (invX (X := X)).left :=
  ⟨⟨(invX (X := X)).left, invX_comp_invX, invX_comp_invX⟩⟩

omit [IsAbelianVariety ℂ X] in
theorem pb_inv_inv (c : Stacks.Picard.ofScheme X.left) :
    Stacks.Picard.schemePullbackClassHom (invX (X := X)).left
      (Stacks.Picard.schemePullbackClassHom (invX (X := X)).left c) = c := by
  change Stacks.Picard.schemePullbackClass _ (Stacks.Picard.schemePullbackClass _ c) = c
  rw [Stacks.Picard.schemePullbackClass_comp, invX_comp_invX, Stacks.Picard.schemePullbackClass_id]

/-- `[-1]^* p = -p` on `Pic⁰`. -/
theorem pb_inv_picZero {p : Stacks.Picard.ofScheme X.left} (hp : p ∈ Faltings.picZero ℂ X) :
    Stacks.Picard.schemePullbackClassHom (invX (X := X)).left p = -p :=
  Faltings.schemePullbackClassHom_inv_of_mem_picZero ℂ X hp

/-- `[2]^* p = 2 p` on `Pic⁰`. -/
theorem pb_two_picZero {p : Stacks.Picard.ofScheme X.left} (hp : p ∈ Faltings.picZero ℂ X) :
    Stacks.Picard.schemePullbackClassHom ((𝟙 X : X ⟶ X) ^ (2 : ℤ)).left p = p + p := by
  have h := Faltings.picZero_pullback_lift_mul ℂ X hp X (𝟙 X) (𝟙 X)
  have e : (𝟙 X : X ⟶ X) ^ (2 : ℤ) = CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) ≫ MonObj.mul := by
    rw [zpow_two, Hom.mul_def]
  rw [e, h, Over.id_left]
  change Stacks.Picard.schemePullbackClass _ p + Stacks.Picard.schemePullbackClass _ p = p + p
  rw [Stacks.Picard.schemePullbackClass_id]

/-- **Classes in `Pic⁰` are isotropic**, granted the theorem of the cube: `β(p, p) = 0`
(`deg [2] = 16` and `[2]^* p = 2p`). -/
theorem β_self_picZero (hcube : Stacks.Groupoids.HasTheoremOfTheCube X)
    (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    {p : Stacks.Picard.ofScheme X.left} (hp : p ∈ Faltings.picZero ℂ X) : β X hd p p = 0 := by
  have hfin := Stacks.Groupoids.isFinite_zpow_id_left X hcube 2 (by norm_num)
  have : Surjective ((𝟙 X : X ⟶ X) ^ (2 : ℤ)).left :=
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    have := Stacks.Groupoids.isLocallyNoetherian_left X
    have : IsNoetherian X.left := {}
    surjective_of_isFinite_of_topologicalKrullDim_le _
      (topologicalKrullDim_ne_top_of_isProper ℂ X.hom) le_rfl
  have : IsDominant ((𝟙 X : X ⟶ X) ^ (2 : ℤ)).left := inferInstance
  have hdeg := Stacks.Groupoids.degreeOver_zpow_id_left X hcube 2 (by norm_num)
  have hg : Stacks.Groupoids.abelianVarietyDimension X = 2 := by
    have h := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension X
    rw [hdim] at h
    exact_mod_cast h.symm
  rw [hg] at hdeg
  have key := β_pullback_self hd hdim ((𝟙 X : X ⟶ X) ^ (2 : ℤ)).left (Over.w _) p
  rw [pb_two_picZero hp, hdeg, β_add_left, β_add_right] at key
  norm_num at key
  linarith

/-- Two `Pic⁰` classes are orthogonal. -/
theorem β_picZero_picZero (hcube : Stacks.Groupoids.HasTheoremOfTheCube X)
    (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    {p q : Stacks.Picard.ofScheme X.left} (hp : p ∈ Faltings.picZero ℂ X)
    (hq : q ∈ Faltings.picZero ℂ X) : β X hd p q = 0 := by
  have h1 := β_self_picZero hd hcube hdim (add_mem hp hq)
  rw [β_add_left, β_add_right, β_add_right, β_self_picZero hd hcube hdim hp,
    β_self_picZero hd hcube hdim hq, β_comm hd q p] at h1
  linarith

/-- **`Pic⁰` is orthogonal to `ℓ`**, for a class `ℓ` with `β(ℓ, ℓ) > 0`, `β([-1]^* ℓ, ℓ) > 0`
and `[-1]^* ℓ ∈ ℤ ℓ + Pic⁰`. -/
theorem β_picZero_right (hcube : Stacks.Groupoids.HasTheoremOfTheCube X)
    (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
    (ℓ : Stacks.Picard.ofScheme X.left) (hlam : 0 < β X hd ℓ ℓ)
    (hpos : 0 < β X hd (Stacks.Picard.schemePullbackClassHom (invX (X := X)).left ℓ) ℓ)
    (m : ℤ) (hm : Stacks.Picard.schemePullbackClassHom (invX (X := X)).left ℓ - m • ℓ ∈
      Faltings.picZero ℂ X)
    {p : Stacks.Picard.ofScheme X.left} (hp : p ∈ Faltings.picZero ℂ X) : β X hd ℓ p = 0 := by
  set q := Stacks.Picard.schemePullbackClassHom (invX (X := X)).left ℓ - m • ℓ with hqdef
  have hιℓ : Stacks.Picard.schemePullbackClassHom (invX (X := X)).left ℓ = m • ℓ + q := by
    rw [hqdef]; abel
  have hιq := pb_inv_picZero hm
  have h1 : ℓ = m • (m • ℓ + q) - q := by
    have h := pb_inv_inv ℓ
    rw [hιℓ, map_add, map_zsmul, hιq, hιℓ] at h
    rw [sub_eq_add_neg]; exact h.symm
  have hqq : β X hd q q = 0 := β_self_picZero hd hcube hdim hm
  have hqp : β X hd q p = 0 := β_picZero_picZero hd hcube hdim hm hp
  have e1 : β X hd ℓ ℓ = β X hd ℓ (m • (m • ℓ + q) - q) := by rw [← h1]
  have e2 := β_pullback_iso hd hdim (invX (X := X)).left (Over.w _) ℓ ℓ
  have e4 := β_pullback_iso hd hdim (invX (X := X)).left (Over.w _) ℓ p
  rw [hιℓ, pb_inv_picZero hp] at e4
  rw [hιℓ] at e2 hpos
  simp only [β_add_left, β_add_right, β_sub_right, β_zsmul_left, β_zsmul_right,
    β_neg_right] at e1 e2 e4 hpos
  rw [β_comm hd q ℓ] at hpos e2
  rw [hqq] at e2
  rw [hqp] at e4
  set e0 := β X hd ℓ q
  set lam := β X hd ℓ ℓ
  set x := β X hd ℓ p
  have hm1 : (m + 1) * e0 = 0 := by linear_combination e1 + e2
  rcases mul_eq_zero.mp hm1 with h | h
  · have hm : m = -1 := by linarith
    subst hm
    have : e0 = 0 := by linarith
    linarith
  · rw [h] at e2 hpos
    have hmpos : 0 < m := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    have h2 : (m - 1) * (m + 1) * lam = 0 := by linear_combination e2
    have : m = 1 := by
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4 <;> linarith
      · linarith
    subst this
    linarith

end AbelianPetri.DegDiv

namespace AbelianPetri.DegDiv

open ExceptionalCurveContraction

section Setting

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]

/-- The theorem of the cube for `X` (Stacks, `Cube/Main.lean`). -/
theorem hasCube : Stacks.Groupoids.HasTheoremOfTheCube X := Stacks.Cube.hasTheoremOfTheCube

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- A nonzero global section, from `h⁰(L) ≥ 2`. -/
theorem exists_section_ne_zero (L : X.left.Modules) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n) : ∃ t : Γ(L, ⊤), t ≠ 0 := by
  have : Module.Finite ℂ (cohomologyOverField ℂ X.hom L 0) :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨h, hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := cohomologyOverField ℂ X.hom L 0)).1 (by omega)
  let e := cohomologyOverFieldZeroIsoSections ℂ X.hom L
  refine ⟨e.hom.hom h, fun h0 => hne ?_⟩
  have := congrArg e.inv.hom h0
  rw [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply] at this
  exact this.trans (LinearMap.map_zero _)

variable {X} (hd : topologicalKrullDim X.left ≤ ((2 : ℕ) : WithBot ℕ∞))
  (hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞))
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (hamp : Scheme.Modules.IsAmple X.left L)

include hdim hamp in
/-- `χ(L ⊗ L) = 4 χ(L)`. -/
theorem chi_tens_self (t : Γ(L, ⊤)) (ht : t ≠ 0) :
    chi X (tens X.left L L) = 4 * chi X L := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have hχ := chiStructureZero X hdim2 L hamp
  have hLag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L := inferInstance
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hLag
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left L).1 hLst
  have h := chi_secondDiff X hdim2 L hamp hχ t ht L 1
  have h0 : chi X (tens X.left L (invL X L)) = 0 := by
    have e : tens X.left L (invL X L) ≅ tens X.left (invL X L) L :=
      Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace L (invL X L)
    rw [chi_congr X (e ≪≫ invLTensorIso X L)]
    exact hχ
  push_cast at h
  linarith

include hdim hamp in
/-- `(L · L) = 2 χ(L)`. -/
theorem β_cls_self (t : Γ(L, ⊤)) (ht : t ≠ 0) : β X hd (cls L) (cls L) = 2 * chi X L := by
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  rw [β_cls, intersectionNumber_two_eq_eulerCharacteristic ℂ X.hom hd]
  change chi X (tens X.left L L) - chi X L - chi X L +
    chi X (SheafOfModules.unit X.left.ringCatSheaf) = _
  rw [chi_tens_self hdim L hamp t ht, show chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 from
    chiStructureZero X hdim2 L hamp]
  ring

/-- Two ample classes have positive intersection. -/
theorem β_cls_pos (A B : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left A]
    [Stacks.Ample.IsInvertibleModule X.left B] (hA : Scheme.Modules.IsAmple X.left A)
    (hB : Scheme.Modules.IsAmple X.left B) : 0 < β X hdim.le (cls A) (cls B) := by
  rw [β_cls]
  exact intersectionNumber_pos ℂ X.hom (𝟙 X.left) 2 hdim ![A, B]
    (fun j => by fin_cases j; exacts [hA, hB])

include hamp in
/-- `([-1]^* L · L) > 0`. -/
theorem β_inv_pos : 0 < β X hdim.le
    (Stacks.Picard.schemePullbackClassHom (invX (X := X)).left (cls L)) (cls L) := by
  let N' := (RingedSpaceModuleAdjunction.modulePullback
    (invX (X := X)).left.toLRSHom.toShHom).obj L
  have : Stacks.Ample.IsInvertibleModule X.left N' :=
    RingedSpaceModuleAdjunction.modulePullback_isInvertible_scheme _ L
  have hN : Scheme.Modules.IsAmple X.left N' :=
    Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X.left _
      (Stacks.Groupoids.isAmple_modulePullback_of_isIso _ L
        (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X.left L hamp))
  have : Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (invX (X := X)).left).obj L) := isInvertible_pullbackObj _ L
  have hc : Stacks.Picard.schemePullbackClassHom (invX (X := X)).left (cls L) = cls N' := by
    change Stacks.Picard.schemePullbackClass _ (cls L) = _
    rw [schemePullbackClass_cls]
    exact cls_eq_of_iso ((Stacks.ProjectiveBundleQuotients.pullbackIso _).app L)
  rw [hc]
  exact β_cls_pos hdim N' L hN hamp

include hamp in
/-- **Every class pairs with `ℓ` in `2χ(L) ℤ`**, given `NS = ℤ ℓ + Pic⁰`. -/
theorem dvd_β (t : Γ(L, ⊤)) (ht : t ≠ 0)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (c : Stacks.Picard.ofScheme X.left) : 2 * chi X L ∣ β X hdim.le (cls L) c := by
  obtain ⟨m0, hm0⟩ := hNS (Stacks.Picard.schemePullbackClassHom (invX (X := X)).left (cls L))
  obtain ⟨m, hm⟩ := hNS c
  have hp := β_picZero_right hdim.le (hasCube X) hdim (cls L) (β_cls_pos hdim L L hamp hamp)
    (β_inv_pos hdim L hamp) m0 hm0 hm
  refine ⟨m, ?_⟩
  have hc : c = m • cls L + (c - m • cls L) := by abel
  rw [hc, β_add_right, β_zsmul_right, hp, β_cls_self hdim.le hdim L hamp t ht]
  ring

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- The generic point of a curve in a surface has codimension one (copied from
`ExceptionalCurveOntoMap.coheight_subschemeι_genericPoint_eq_one`, module not built). -/
theorem coheight_genericPt_eq_one {Y' : Scheme.{0}} {D' : Y'.IdealSheafData}
    [AlgebraicGeometry.IsIntegral Y'] [AlgebraicGeometry.IsIntegral D'.subscheme]
    (hdim2 : topologicalKrullDim Y' ≤ 2) (hdim1 : topologicalKrullDim D'.subscheme = 1)
    (hz : D'.subschemeι.base (genericPoint D'.subscheme) ≠ genericPoint Y') :
    Order.coheight (D'.subschemeι.base (genericPoint D'.subscheme)) = 1 := by
  set z := D'.subschemeι.base (genericPoint D'.subscheme) with hzdef
  have hrange : IsGenericPoint z (Set.range D'.subschemeι.base) := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [Scheme.IdealSheafData.range_subschemeι]
      exact (closure_minimal (by
        rw [Set.singleton_subset_iff, hzdef, ← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨genericPoint D'.subscheme, rfl⟩) D'.support.isClosed)
    · rintro - ⟨p, rfl⟩
      exact ((genericPoint_specializes p).map D'.subschemeι.continuous).mem_closure
  have hne0 : Order.coheight z ≠ 0 := by
    intro h0
    have h1 : z ≤ genericPoint Y' := Scheme.le_iff_specializes.mpr (genericPoint_specializes z)
    have h2 : genericPoint Y' ≤ z := Order.coheight_eq_zero.mp h0 h1
    exact hz (inseparable_iff_specializes_and.mpr
      ⟨Scheme.le_iff_specializes.mp h2, Scheme.le_iff_specializes.mp h1⟩).eq
  have hne2 : Order.coheight z ≠ 2 := by
    intro h2
    have : Subsingleton (D'.subscheme : Type) := by
      refine ⟨fun p q => D'.subschemeι.isEmbedding.injective ?_⟩
      exact (eq_genericPoint_of_coheight_two hdim2 hrange h2 ⟨p, rfl⟩).trans
        (eq_genericPoint_of_coheight_two hdim2 hrange h2 ⟨q, rfl⟩).symm
    have hle := Order.krullDim_nonpos_of_subsingleton (α := (D'.subscheme : Type))
    rw [Stacks.AlgebraicGeometry.AmpleDimensionOne.krullDim_eq_topologicalKrullDim,
      hdim1] at hle
    norm_num at hle
  have hco : Order.coheight z ≤ 2 :=
    WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim z).trans hdim2)
  have hfin : Order.coheight z ≠ ⊤ := fun h => by simp [h] at hco
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn] at hco hne0 hne2 ⊢
  have h1 : n ≤ 2 := by exact_mod_cast hco
  have h2 : n ≠ 0 := fun h => hne0 (by rw [h]; rfl)
  have h3 : n ≠ 2 := fun h => hne2 (by rw [h]; rfl)
  have h4 : n = 1 := by omega
  rw [h4]
  rfl

include hdim in
/-- **`(L · E)` for an integral curve `E`** lies in `2χ(L) ℤ`: `E` is an effective Cartier
divisor (UFD stalks, codimension one), and `(L · E) = (L · 𝒪(E))`. -/
theorem dvd_curve (hdiv : ∀ c, 2 * chi X L ∣ β X hdim.le (cls L) c)
    (E : X.left.IdealSheafData) [IsIntegral E.subscheme]
    (hE1 : topologicalKrullDim E.subscheme = ((1 : ℕ) : WithBot ℕ∞))
    (hz : E.subschemeι.base (genericPoint E.subscheme) ≠ genericPoint X.left) :
    2 * chi X L ∣ intersectionNumber ℂ X.hom E.subschemeι 1 hE1.le (fun _ => L) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  have hco := coheight_genericPt_eq_one hdim2.le hE1 hz
  have hcodim : codimension (TopologicalSpace.IrreducibleCloseds.closureSingleton
      (E.subschemeι (genericPoint E.subscheme))) = 1 := by
    rw [Stacks.AlgebraicGeometry.CodimensionOneDivisor.codimension_closureSingleton_eq_coheight]
    exact hco
  have hCart : Stacks.Divisors.IsEffectiveCartierDivisor E :=
    isEffectiveCartierDivisor_of_codimension_one_of_uniqueFactorizationMonoid E hcodim
      (fun x _ => by
        have := isRegularLocalRing_stalk_of_smooth_over_field X.hom x
        exact IsRegularLocalRing.uniqueFactorizationMonoid _)
  let M := Stacks.Divisors.invertibleSheaf E
  have hMst := Stacks.Divisors.stacksIsInvertible_invertibleSheaf E
  have : Stacks.Ample.IsInvertibleModule X.left M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 hMst
  have h1 := intersectionNumber_one_eq_invertibleCurveDegree ℂ X.hom E.subschemeι hE1.le L
  have h2 := Faltings.intersectionNumber_eq_invertibleCurveDegree_of_isEffectiveCartierDivisor
    ℂ X.hom hdim2 L M E (Iso.refl _)
  have h3 := β_cls hdim.le L M
  have key : intersectionNumber ℂ X.hom E.subschemeι 1 hE1.le (fun _ => L) =
      β X hdim.le (cls L) (cls M) := h1.trans (h2.symm.trans h3.symm)
  rw [key]
  exact hdiv _

include hdim in
/-- **Rank-zero sheaves**: `degH(Q) = Σ_Z m_Z (L · Z)` over the curves `Z` of `Supp Q`
(Stacks 0BEN), each term in `2χ(L) ℤ`. -/
theorem dvd_degH_of_rank_zero (hdiv : ∀ c, 2 * chi X L ∣ β X hdim.le (cls L) c)
    {Q : X.left.Modules} (hQ : Q.IsCoherent) (hr : rk X Q = 0) : 2 * chi X L ∣ degH X L Q := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hdimX : topologicalKrullDim X.left = 2 := hdim
  have hlt := rank_lt_aleph0_of_isCoherent Q hQ
  have hr0 : Scheme.Modules.rank Q = 0 := by
    unfold rk at hr
    rcases Cardinal.toNat_eq_zero.1 hr with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  have hgen : genericPoint X.left ∉ SheafOfModules.supp Q := by
    intro hm
    obtain ⟨a, ha⟩ := hm
    have hs : Subsingleton (Q.presheaf.stalk (genericPoint X.left)) :=
      (@rank_zero_iff _ _ _ _ _ _ DivisionSemiring.to_moduleIsTorsionFree).1 hr0
    exact ha (@Subsingleton.elim _ hs _ _)
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent Q hQ
  have hne : SheafOfModules.supp Q ≠ Set.univ := fun h => hgen (h ▸ Set.mem_univ _)
  have hdlt := topologicalKrullDim_lt_of_isClosed_ne_univ hcl hne (by rw [hdimX]; decide)
  rw [hdimX] at hdlt
  by_cases hd1 : topologicalKrullDim (SheafOfModules.supp Q) = 1
  swap
  · rw [degH_eq_zero_of_supp L hQ hr (le_zero_of_lt_two_of_ne_one _ hdlt hd1)]
    exact dvd_zero _
  have := hQ
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  let Lf : Fin 1 → X.left.Modules := fun _ => L
  have : ∀ j, AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 (Lf j) := fun _ => hA
  obtain ⟨P, hP, hev⟩ :=
    exists_eulerPolynomial_sub_topDimComponents_totalDegree_lt ℂ X.hom Lf Q
  have hconst : ∀ x y : Fin 1 → ℚ, MvPolynomial.eval x P = MvPolynomial.eval y P := by
    rcases hP with h | h
    · simp [h]
    · rw [hd1] at h
      have h0 : P.totalDegree = 0 := by
        have h' : (P.totalDegree : WithBot ℕ∞) < ((1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
        have := WithBot.coe_lt_coe.1 h'
        exact Nat.lt_one_iff.1 (by exact_mod_cast this)
      intro x y
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0]
      simp
  let n1 : Fin 1 → ℤ := Function.update 0 0 ((0 : Fin 1 → ℤ) 0 + 1)
  have e1 := hev n1
  have e0 := hev 0
  rw [hconst (fun j => (n1 j : ℚ)) (fun j => ((0 : Fin 1 → ℤ) j : ℚ)), e0] at e1
  have : IsNoetherian X.left :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field ℂ X.hom
  have hfin := finite_topDimIntegralSubscheme ℂ X.hom Q
  let := Fintype.ofFinite (TopDimIntegralSubscheme Q)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at e1
  have hcomp : ∀ Z : TopDimIntegralSubscheme Q,
      2 * chi X L ∣ componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 -
        componentTwistEulerCharacteristic ℂ X.hom Lf Z 0 := by
    intro Z
    have := Z.2.1
    have hdimZ : topologicalKrullDim Z.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
      rw [Z.2.2.2, hd1]; rfl
    have hsum : intersectionNumber ℂ X.hom Z.1.subschemeι 1 hdimZ.le Lf =
        ∑ T : Finset (Fin 1), (-1 : ℤ) ^ (1 - T.card) *
          componentTwistEulerCharacteristic ℂ X.hom Lf Z (fun j => if j ∈ T then 1 else 0) := by
      rw [intersectionNumber_eq_sum_eulerCharacteristic]
      exact Finset.sum_congr rfl fun T _ => rfl
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    have hmem : (∅ : Finset (Fin 1)) ∉ ({{0}} : Finset (Finset (Fin 1))) := by decide
    have hz : (fun j : Fin 1 => if j ∈ (∅ : Finset (Fin 1)) then (1 : ℤ) else 0) = 0 := by
      funext j; simp
    have ho : (fun j : Fin 1 => if j ∈ ({0} : Finset (Fin 1)) then (1 : ℤ) else 0) = n1 := by
      funext j; fin_cases j; simp [n1]
    rw [huniv, Finset.sum_insert hmem, Finset.sum_singleton, hz, ho] at hsum
    simp only [Finset.card_empty, Finset.card_singleton] at hsum
    have hzpt : Z.1.subschemeι.base (genericPoint Z.1.subscheme) ≠ genericPoint X.left := by
      intro h
      apply hgen
      apply Z.2.2.1
      rw [← h, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨_, rfl⟩
    have hI := dvd_curve hdim L hdiv Z.1 hdimZ hzpt
    have hI' : intersectionNumber ℂ X.hom Z.1.subschemeι 1 hdimZ.le Lf =
        componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 -
          componentTwistEulerCharacteristic ℂ X.hom Lf Z 0 := by
      rw [hsum]; norm_num; ring
    rw [← hI']
    exact hI
  have iso1 : twistedSheaf Q Lf n1 ≅ Scheme.Modules.tensorProductModule X.left L Q :=
    twistedSheafUpdateIso Q Lf 0 0 ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso (twistedSheafZeroIso Q Lf)).app L ≪≫
      Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace Q L
  have h1 : chi X (twistedSheaf Q Lf n1) = chi X (Scheme.Modules.tensorProductModule X.left L Q) :=
    chi_congr X iso1
  have h0 : chi X (twistedSheaf Q Lf 0) = chi X Q := chi_congr X (twistedSheafZeroIso Q Lf)
  have q : ∀ (G : X.left.Modules) [G.IsCoherent],
      (eulerCharacteristic ℂ X.hom G : ℤ) = chi X G := fun _ _ => rfl
  rw [q, q, h1, h0] at e1
  have hQq : ((chi X (Scheme.Modules.tensorProductModule X.left L Q) - chi X Q : ℤ) : ℚ) =
      ((∑ Z : TopDimIntegralSubscheme Q, (Stacks.Chow.sheafMultiplicity Q Z.genericPt : ℤ) *
        (componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 -
          componentTwistEulerCharacteristic ℂ X.hom Lf Z 0) : ℤ) : ℚ) := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hQ' := Int.cast_injective (α := ℚ) hQq
  unfold degH
  rw [hr, hQ']
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  exact Finset.dvd_sum fun Z _ => Dvd.dvd.mul_left (hcomp Z) _

include hdim hamp in
/-- **`DegreeDivisible` from `2χ(L) ∣ (L · c)`**, by dévissage (Stacks 01YG on the integral
surface): extensions, sheaves supported on a proper closed subset (rank `0`), and `𝒪_X`. -/
theorem degreeDivisible_of (hdiv : ∀ c, 2 * chi X L ∣ β X hdim.le (cls L) c) :
    DegreeDivisible X L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field ℂ X.hom
  have hdim2 : topologicalKrullDim X.left = 2 := hdim
  intro G hG
  refine Stacks.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent_of_isIntegral X.left
    (fun F => F.IsCoherent → 2 * chi X L ∣ degH X L F) ?_ ?_ ?_ G hG hG
  · intro S hS h1 h2 h3
    have hdeg := degH_add_of_shortExact L hS h1 h2 h3 (rankAdditive X S hS h1 h2 h3)
    refine ⟨fun ⟨a, b⟩ _ => ?_, fun ⟨a, c⟩ _ => ?_, fun ⟨b, c⟩ _ => ?_⟩
    · have e : degH X L S.X₃ = degH X L S.X₂ - degH X L S.X₁ := by linarith
      rw [e]; exact dvd_sub (b h2) (a h1)
    · rw [hdeg]; exact dvd_add (a h1) (c h3)
    · have e : degH X L S.X₁ = degH X L S.X₂ - degH X L S.X₃ := by linarith
      rw [e]; exact dvd_sub (b h2) (c h3)
  · intro F Z hZ hne hsub hFc
    have hgen : genericPoint X.left ∉ SheafOfModules.supp F := fun hm => hne
      (Set.eq_univ_of_univ_subset (by
        rw [← (genericPoint_spec X.left).def]
        exact closure_minimal (Set.singleton_subset_iff.2 (hsub hm)) hZ))
    have hs : Subsingleton (F.presheaf.stalk (genericPoint X.left)) := by
      refine ⟨fun a b => ?_⟩
      have ha : a = 0 := by by_contra h; exact hgen ⟨a, h⟩
      have hb : b = 0 := by by_contra h; exact hgen ⟨b, h⟩
      rw [ha, hb]
    have hr0 : Scheme.Modules.rank F = 0 := rank_subsingleton' _ _
    have hrk : rk X F = 0 := by unfold rk; rw [hr0]; simp
    exact dvd_degH_of_rank_zero hdim L hdiv hFc hrk
  · intro _
    rw [degH_unit L, show chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 from
      chiStructureZero X hdim2 L hamp, neg_zero]
    exact dvd_zero _

end Setting

end AbelianPetri.DegDiv

namespace AbelianPetri

/-- **`DegreeDivisible` on the abelian surface** with `Pic X = ℤ[L] + Pic⁰ X`. -/
theorem degreeDivisible (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X]
    (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L)
    (n : ℕ) (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) :
    DegreeDivisible X L := by
  obtain ⟨t, ht⟩ := DegDiv.exists_section_ne_zero X L n hn hh0
  have hdim' : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := hdim
  exact DegDiv.degreeDivisible_of hdim' L hamp (DegDiv.dvd_β hdim' L hamp t ht hNS)

/-- The 7 named statements left: `SurfaceBackground44` without `DegreeDivisible`. -/
def SurfaceBackground45 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  BogomolovSemistable X L ∧ MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧
    ExtensionStable X L ∧ Prop315 X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from 7 named statements.** -/
theorem mainTheorem_of_45
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground45 X L n) :
    MainTheorem :=
  mainTheorem_of_44 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hBog, hM, hcan, h314, hext, h315, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨degreeDivisible X hdim L hamp n hn hh0 hNS, hBog, hM, hcan, h314, hext, h315, h1⟩

end AbelianPetri
