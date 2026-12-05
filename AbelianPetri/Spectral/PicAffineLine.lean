/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilFamily
import AbelianPetri.AbelianSurface
import StacksFrontier.AlgebraicGeometry.PicardGroup.RationalEquivalenceNormalVariety
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible

/-!
# Invertible sheaves on `X × 𝔸¹` come from `X`

Let `X` be a normal variety over `ℂ` (an abelian variety, for instance) and
`fam X = X ×_ℂ 𝔸¹` with its projection `famX X : fam X ⟶ X` and the sections
`fibreSection X l : x ↦ (x, l)`, `l : ℂ`.

* `exists_pullback_iso`: every invertible module `𝒩` on `fam X` is isomorphic to the pull-back
  along `famX X` of an invertible module on `X`.
* `nonempty_iso_pullback_fibreSection`: `𝒩 ≅ pr^* (s_l^* 𝒩)` for every `l : ℂ`; this is the
  statement **S1′** of the plan (`l = 0` is the zero section).
* `nonempty_iso_fibreSection`: the restrictions of `𝒩` to `X × {l}` and `X × {l'}` are
  isomorphic, for all `l l' : ℂ`.
* `isInvertible_pullback_fibreSection`: `s_l^* 𝒩` is invertible.
* `Abelian.*`: the same four statements for an abelian variety `X` over `ℂ` (which is smooth by
  Cartier's theorem, hence normal).

The proof is an application of Stacks' Tag 0BD7
(`Stacks.InvertiblePullback.exists_isInvertible_pullback_iso_of_isTrivial_genericFiber_of_flat`)
to the projection `X ×_ℂ 𝔸¹ ⟶ X`, as in Stacks' proof of Tag 0BEH
(`Stacks.PicardGroup.nonempty_iso_pullback_sectionOfPoint_of_finite`): the projection is flat
and locally of finite type with integral fibres, `X` is integral, normal and locally Noetherian,
and the generic fibre, the affine line over the function field of `X`, has trivial Picard group
(Tag 0BDA). The only work done here is the transport from Stacks' model of the line (the open
subscheme `⊤` of `𝔸(PUnit; Spec ℂ)`) to the project's `aff1 = Spec ℂ[T]`.

## Not proved here

* Nothing is said for `X` not normal (the statement is then false in general: a cuspidal curve)
  nor for a base other than the affine line.
* The isomorphism is not canonical and no compatibility with a trivialisation along a section is
  stated; in particular the statement is not formulated as an isomorphism of Picard groups
  `Pic X ≅ Pic (X × 𝔸¹)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Spectral
namespace PicAffineLine

open PencilFamily
open Stacks.PicardGroup (openAffineSpaceOver)

/-! ### The two models of the affine line -/

/-- Stacks' model of the affine line over `ℂ`: the open subscheme `⊤` of `𝔸(PUnit; Spec ℂ)`. -/
noncomputable abbrev lineTop : (𝔸(PUnit.{1}; Spec (.of ℂ))).Opens := ⊤

/-- `Spec ℂ[T] ⟶ 𝔸(PUnit; Spec ℂ)`. -/
noncomputable def toAffineSpace : aff1 ⟶ 𝔸(PUnit.{1}; Spec (.of ℂ)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv ℂ PUnit.{1}).toRingEquiv.toRingHom) ≫
    (AffineSpace.SpecIso PUnit.{1} (.of ℂ)).inv

instance : IsIso toAffineSpace := by
  have : IsIso (Spec.map (CommRingCat.ofHom
      (MvPolynomial.uniqueAlgEquiv ℂ PUnit.{1}).toRingEquiv.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map
      (MvPolynomial.uniqueAlgEquiv ℂ PUnit.{1}).toRingEquiv.toCommRingCatIso.hom))
  unfold toAffineSpace
  infer_instance

theorem toAffineSpace_over :
    toAffineSpace ≫ (𝔸(PUnit.{1}; Spec (.of ℂ)) ↘ Spec (.of ℂ)) = aff1Str := by
  simp only [toAffineSpace, Category.assoc, AffineSpace.SpecIso_inv_over]
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp

/-- `Spec ℂ[T] ≅ (⊤ : Opens 𝔸(PUnit; Spec ℂ))`. -/
noncomputable def lineIso : aff1 ≅ (lineTop).toScheme :=
  asIso toAffineSpace ≪≫ (Scheme.topIso _).symm

theorem lineIso_hom_over : lineIso.hom ≫ openAffineSpaceOver ℂ lineTop = aff1Str := by
  have h : (Scheme.topIso 𝔸(PUnit.{1}; Spec (.of ℂ))).inv ≫ lineTop.ι = 𝟙 _ :=
    (Scheme.topIso _).inv_hom_id
  simp only [lineIso, openAffineSpaceOver, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% h, toAffineSpace_over]

variable (X : Over (Spec (.of ℂ)))

/-- `X ×_ℂ Spec ℂ[T] ⟶ X ×_ℂ (⊤ : Opens 𝔸(PUnit; Spec ℂ))`. -/
noncomputable def famMap : fam X ⟶ pullback X.hom (openAffineSpaceOver ℂ lineTop) :=
  pullback.map X.hom aff1Str X.hom (openAffineSpaceOver ℂ lineTop) (𝟙 _) lineIso.hom (𝟙 _)
    (by simp) (by rw [Category.comp_id, lineIso_hom_over])

instance : IsIso (famMap X) := by
  unfold famMap
  infer_instance

@[reassoc (attr := simp)]
theorem famMap_fst :
    famMap X ≫ pullback.fst X.hom (openAffineSpaceOver ℂ lineTop) = famX X := by
  simp [famMap]

/-! ### Pull-backs along a composite -/

/-- `g^* f^* N ≅ N` when `g ≫ f = 𝟙`. -/
noncomputable def pullbackRetractIso {W Z : Scheme.{0}} (g : Z ⟶ W) (f : W ⟶ Z)
    (h : g ≫ f = 𝟙 Z) (N : Z.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj N) ≅ N :=
  (Scheme.Modules.pullbackComp g f).app N ≪≫ (Scheme.Modules.pullbackCongr h).app N ≪≫
    (Scheme.Modules.pullbackId Z).app N

/-- `g^* f^* N ≅ k^* N` when `g ≫ f = k`. -/
noncomputable def pullbackCompIso {W Z V : Scheme.{0}} (g : V ⟶ W) (f : W ⟶ Z) (k : V ⟶ Z)
    (h : g ≫ f = k) (N : Z.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj N) ≅
      (Scheme.Modules.pullback k).obj N :=
  (Scheme.Modules.pullbackComp g f).app N ≪≫ (Scheme.Modules.pullbackCongr h).app N

/-! ### The statements -/

section Normal

variable [IsVariety ℂ X.hom] [IsNormal X.left]

/-- **Invertible modules on `X × 𝔸¹` come from `X`** (`X` a normal variety over `ℂ`): every
invertible module on `fam X` is the pull-back of an invertible module on `X`. -/
theorem exists_pullback_iso (N : (fam X).Modules)
    (hN : Stacks.SheafOfModules.IsInvertible (fam X).presheaf (fam X).ringCatIsSheaf N) :
    ∃ M : X.left.Modules,
      Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatIsSheaf M ∧
        Nonempty ((Scheme.Modules.pullback (famX X)).obj M ≅ N) := by
  let g := openAffineSpaceOver ℂ lineTop
  let p : Spec (.of ℂ) ⟶ lineTop.toScheme := aff1Pt 0 ≫ lineIso.hom
  have hp : p ≫ g = 𝟙 _ := by
    simp only [p, g, Category.assoc, lineIso_hom_over, aff1Pt_aff1Str]
  have : LocallyOfFiniteType g := by
    unfold g openAffineSpaceOver; infer_instance
  have : Flat g := by
    unfold g openAffineSpaceOver
    have := AlgebraicGeometry.flat_affineSpace PUnit.{1} (Spec (.of ℂ))
    infer_instance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let L := (Scheme.Modules.pullback (inv (famMap X))).obj N
  have hL : Stacks.SheafOfModules.IsInvertible (pullback X.hom g).presheaf
      (structureSheafRing (pullback X.hom g).toRingedSpace).property L :=
    haveI : Stacks.SheafOfModules.IsInvertible (fam X).presheaf
      (structureSheafRing (fam X).toRingedSpace).property N := hN
    Stacks.Modules.isInvertible_pullback _ N
  have hgen : Stacks.SheafOfModules.IsTrivial
      ((pullback.fst X.hom g).fiber (genericPoint X.left)).presheaf
      ((pullback.fst X.hom g).fiber (genericPoint X.left)).ringCatSheaf.2
      ((Scheme.Modules.pullback ((pullback.fst X.hom g).fiberι (genericPoint X.left))).obj L) :=
    Stacks.PicardGroup.isTrivial_of_subsingleton
      (Stacks.PicardGroup.subsingleton_picardGroup_fiber_fst ℂ X.hom lineTop
        (genericPoint X.left)) _ (Stacks.Modules.isInvertible_pullback _ L)
  obtain ⟨M, hM, ⟨e⟩⟩ :=
    Stacks.InvertiblePullback.exists_isInvertible_pullback_iso_of_isTrivial_genericFiber_of_flat
      (pullback.fst X.hom g) L hL
      (Stacks.PicardGroup.isIntegral_fiber_fst ℂ X.hom lineTop p hp) (Or.inr inferInstance) hgen
  refine ⟨M, hM, ⟨?_⟩⟩
  exact (pullbackCompIso (famMap X) (pullback.fst X.hom g) (famX X) (famMap_fst X) M).symm ≪≫
    (Scheme.Modules.pullback (famMap X)).mapIso e ≪≫
    pullbackRetractIso (famMap X) (inv (famMap X)) (IsIso.hom_inv_id _) N

/-- **S1′.** For `X` a normal variety over `ℂ` and `𝒩` invertible on `X × 𝔸¹`:
`𝒩 ≅ pr^* (s_l^* 𝒩)`, where `s_l : x ↦ (x, l)`; for `l = 0` this is the zero section. -/
theorem nonempty_iso_pullback_fibreSection (N : (fam X).Modules)
    (hN : Stacks.SheafOfModules.IsInvertible (fam X).presheaf (fam X).ringCatIsSheaf N)
    (l : ℂ) :
    Nonempty (N ≅ (Scheme.Modules.pullback (famX X)).obj
      ((Scheme.Modules.pullback (fibreSection X l)).obj N)) := by
  obtain ⟨M, -, ⟨e⟩⟩ := exists_pullback_iso X N hN
  exact ⟨e.symm ≪≫ (Scheme.Modules.pullback (famX X)).mapIso
    ((pullbackRetractIso (fibreSection X l) (famX X) (fibreSection_famX l) M).symm ≪≫
      (Scheme.Modules.pullback (fibreSection X l)).mapIso e)⟩

/-- **The restriction of an invertible module on `X × 𝔸¹` to `X × {l}` does not depend on
`l`**, up to isomorphism. -/
theorem nonempty_iso_fibreSection (N : (fam X).Modules)
    (hN : Stacks.SheafOfModules.IsInvertible (fam X).presheaf (fam X).ringCatIsSheaf N)
    (l l' : ℂ) :
    Nonempty ((Scheme.Modules.pullback (fibreSection X l)).obj N ≅
      (Scheme.Modules.pullback (fibreSection X l')).obj N) := by
  obtain ⟨M, -, ⟨e⟩⟩ := exists_pullback_iso X N hN
  exact Stacks.PicardGroup.nonempty_iso_pullback_of_sections e (fibreSection_famX l)
    (fibreSection_famX l')

end Normal

/-- The restriction of an invertible module on `X × 𝔸¹` to `X × {l}` is invertible. -/
theorem isInvertible_pullback_fibreSection (N : (fam X).Modules)
    (hN : Stacks.SheafOfModules.IsInvertible (fam X).presheaf (fam X).ringCatIsSheaf N)
    (l : ℂ) :
    Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatIsSheaf
      ((Scheme.Modules.pullback (fibreSection X l)).obj N) :=
  haveI : Stacks.SheafOfModules.IsInvertible (fam X).presheaf
    (structureSheafRing (fam X).toRingedSpace).property N := hN
  Stacks.Modules.isInvertible_pullback _ N

/-! ### Abelian varieties -/

namespace Abelian

variable [GrpObj X] [IsAbelianVariety ℂ X]

/-- An abelian variety over `ℂ` is normal. -/
theorem isNormal : IsNormal X.left :=
  haveI : Smooth X.hom := smooth_hom X
  isNormal_of_smooth_over_field X.hom

/-- Invertible modules on `X × 𝔸¹` come from `X`, for `X` an abelian variety over `ℂ`. -/
theorem exists_pullback_iso (N : (fam X).Modules)
    (hN : Stacks.SheafOfModules.IsInvertible (fam X).presheaf (fam X).ringCatIsSheaf N) :
    ∃ M : X.left.Modules,
      Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatIsSheaf M ∧
        Nonempty ((Scheme.Modules.pullback (famX X)).obj M ≅ N) :=
  haveI := isNormal X
  PicAffineLine.exists_pullback_iso X N hN

/-- **S1′ for an abelian variety `X` over `ℂ`.** An invertible module `𝒩` on `X × 𝔸¹` is
isomorphic to `pr^* (s_l^* 𝒩)`, where `s_l : x ↦ (x, l)`. -/
theorem nonempty_iso_pullback_fibreSection (N : (fam X).Modules)
    (hN : Stacks.SheafOfModules.IsInvertible (fam X).presheaf (fam X).ringCatIsSheaf N)
    (l : ℂ) :
    Nonempty (N ≅ (Scheme.Modules.pullback (famX X)).obj
      ((Scheme.Modules.pullback (fibreSection X l)).obj N)) :=
  haveI := isNormal X
  PicAffineLine.nonempty_iso_pullback_fibreSection X N hN l

/-- For an abelian variety `X` over `ℂ`, the restrictions of an invertible module on `X × 𝔸¹`
to `X × {l}` and to `X × {l'}` are isomorphic. -/
theorem nonempty_iso_fibreSection (N : (fam X).Modules)
    (hN : Stacks.SheafOfModules.IsInvertible (fam X).presheaf (fam X).ringCatIsSheaf N)
    (l l' : ℂ) :
    Nonempty ((Scheme.Modules.pullback (fibreSection X l)).obj N ≅
      (Scheme.Modules.pullback (fibreSection X l')).obj N) :=
  haveI := isNormal X
  PicAffineLine.nonempty_iso_fibreSection X N hN l l'

end Abelian

end PicAffineLine
end Spectral
end AbelianPetri
