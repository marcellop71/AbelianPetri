/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.TwistFamilyProof
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DegreeAdditivityUnconditional
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.Modules.AffineSections
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection

/-! # Zero schemes, sections over `ℂ[ε]`, and the universal curve over `𝔸ⁿ`

`sameZeroSchemeUnit`, `zeroSchemeClosedFibre` (proved); `H0EpsUpperBound` from `EpsSequence`;
`ExistsPiecesWithTangentBounds` from the universal curve's base change and the strata over it. -/

/-!
# `SameZeroSchemeUnit`

On an integral scheme, two global sections of an invertible module with the same zero scheme
differ by a unit: on a trivializing affine `V` the ideals `(e a|_V)` and `(e t|_V)` agree, so
`a|_V = u_V t|_V`; the `u_V` agree on overlaps (cancellation of a nonzero section on an integral
scheme, `eq_of_smul_map_le_top_eq_of_isIntegral`) and glue to `r` with `a = r t`; symmetrically
`t = r' a`, and `r r' = 1`.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace AbelianPetri
namespace Sard
namespace ZS

variable {Y : Scheme.{0}} (M : Y.Modules)
  [Stacks.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]

/-- Local ratio on trivializing affine opens. -/
theorem exists_local_ratio {a t : Γ(M, ⊤)}
    (h : Stacks.RegularSectionSequence.zeroScheme Y M a =
      Stacks.RegularSectionSequence.zeroScheme Y M t) (y : Y) :
    ∃ V : Y.affineOpens, y ∈ V.1 ∧ ∃ u : Γ(Y, V.1),
      M.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op a =
        u • M.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op t := by
  obtain ⟨V, hyV, -, ⟨e⟩⟩ := exists_affineOpens_linearEquiv_le Y M y ⊤ trivial
  have ha := AlgebraicGeometry.zeroScheme_ideal_of_trivialization Y M a V e _ rfl
  have ht := AlgebraicGeometry.zeroScheme_ideal_of_trivialization Y M t V e _ rfl
  have hEq : (AlgebraicGeometry.zeroScheme Y M a).ideal V =
      (AlgebraicGeometry.zeroScheme Y M t).ideal V :=
    congrArg (fun I : Y.IdealSheafData => I.ideal V) h
  rw [ha, ht] at hEq
  have hf : e (M.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op a) ∈
      Ideal.span ({e (M.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op t)} : Set Γ(Y, V.1)) :=
    hEq ▸ Ideal.subset_span rfl
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hf
  exact ⟨V, hyV, u, e.injective (by rw [map_smul, smul_eq_mul, hu])⟩

/-- On an integral scheme, same zero scheme ⇒ `a = r • t`. -/
theorem exists_eq_smul_of_zeroScheme_eq [IsIntegral Y] {a t : Γ(M, ⊤)}
    (h : Stacks.RegularSectionSequence.zeroScheme Y M a =
      Stacks.RegularSectionSequence.zeroScheme Y M t) : ∃ r : Γ(Y, ⊤), a = r • t := by
  classical
  choose V hyV u hu using exists_local_ratio M h
  have hcov : (⊤ : Y.Opens) ≤ ⨆ y, (V y).1 := fun y _ => Opens.mem_iSup.2 ⟨y, hyV y⟩
  by_cases ht0 : t = 0
  · refine ⟨1, ?_⟩
    rw [one_smul]
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun y => (V y).1) ⊤
      (fun y => homOfLE le_top) hcov a t fun y => ?_
    change M.presheaf.map (homOfLE le_top).op a = M.presheaf.map (homOfLE le_top).op t
    rw [hu y, ht0, map_zero, smul_zero]
  · have key : ∀ y (W : Y.Opens) (hW : W ≤ (V y).1),
        Y.presheaf.map (homOfLE hW).op (u y) • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t =
          M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a := by
      intro y W hW
      rw [← Scheme.Modules.map_map_le_top M t hW, ← Scheme.Modules.map_smul, ← hu y,
        Scheme.Modules.map_map_le_top]
    obtain ⟨r, hr, -⟩ := Y.sheaf.existsUnique_gluing' (fun y => (V y).1) ⊤
      (fun y => homOfLE le_top) hcov u fun i j =>
        eq_of_smul_map_le_top_eq_of_isIntegral M t ht0 _
          ((key i _ inf_le_left).trans (key j _ inf_le_right).symm)
    let r0 : Γ(Y, ⊤) := r
    refine ⟨r0, TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun y => (V y).1) ⊤
      (fun y => homOfLE le_top) hcov a (r0 • t) fun y => ?_⟩
    change M.presheaf.map (homOfLE le_top).op a = M.presheaf.map (homOfLE le_top).op (r0 • t)
    rw [Scheme.Modules.map_smul, hu y]
    congr 1
    exact (hr y).symm

end ZS

/-- **`SameZeroSchemeUnit`**. -/
theorem sameZeroSchemeUnit : SameZeroSchemeUnit := by
  intro Y _ M _ a t h
  have : Stacks.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible Y.presheaf _ M)
  obtain ⟨r, hr⟩ := ZS.exists_eq_smul_of_zeroScheme_eq M h
  obtain ⟨r', hr'⟩ := ZS.exists_eq_smul_of_zeroScheme_eq M h.symm
  by_cases ha : a = 0
  · exact ⟨1, isUnit_one, by rw [one_smul, hr', ha, smul_zero]⟩
  refine ⟨r, ?_, hr⟩
  have h1 : (r * r') • M.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op a =
      (1 : Γ(Y, ⊤)) • M.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op a := by
    have hid : (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
    rw [hid, CategoryTheory.Functor.map_id]
    change (r * r') • a = (1 : Γ(Y, ⊤)) • a
    rw [one_smul, mul_smul, ← hr', ← hr]
  have h2 := eq_of_smul_map_le_top_eq_of_isIntegral M a ha ⊤ h1
  exact ⟨⟨r, r', h2, by rw [mul_comm]; exact h2⟩, rfl⟩

end Sard
end AbelianPetri

/-!
# `ZeroSchemeClosedFibre`

The closed fibre of `V(p^* a + ε p^* w) ⊂ X[ε]` is `V(a)` (`InfBN.comap_sigma_linearZero`,
zero schemes commute with base change). If `Z ≅ V(p^* a + ε p^* w)` over `X[ε]` is an embedded
first-order deformation of `C_t`, then `C_t = Z ×_{X[ε]} X` over `X` (`v.isPullback` pasted with
`InfBN.isPullback_sigma`), so `V(t)` and `V(a)` are the kernels of isomorphic closed immersions
into `X`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

open InfBN

/-- The section of the hypothesis is `InfBN.epsSection`. -/
theorem pullbackGlobal_eq_pullSec (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (a : Γ(L, ⊤)) :
    pullbackGlobal (pullback.fst X.hom dualStructure) L a = pullSec X L a := by
  rw [pullSec, SectionsEqualizer.pullbackGlobalSections_unit]
  rfl

/-- **`ZeroSchemeClosedFibre`**. -/
theorem zeroSchemeClosedFibre : ZeroSchemeClosedFibre := by
  intro X L _ t v a w h
  have : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    inferInstanceAs (Stacks.SheafOfModules.IsInvertible X.left.presheaf _ L)
  have hs : pullbackGlobal (pullback.fst X.hom dualStructure) L a +
      epsFn X • pullbackGlobal (pullback.fst X.hom dualStructure) L w = epsSection X L a w := by
    rw [pullbackGlobal_eq_pullSec, pullbackGlobal_eq_pullSec]
    rfl
  -- the zero scheme of the hypothesis is `linearZero X L a w`
  rw [hs] at h
  obtain ⟨e, hι⟩ := h
  set Zs := linearZero X L a w with hZs
  set m := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι
  -- `C_t` is the pullback of `ι` along `σ`
  have hD : IsPullback v.j m v.ι (sigma X) := by
    refine IsPullback.of_bot (h₃₁ := dualClosedPoint) (v₂₁ := X.hom)
      (v₂₂ := pullback.snd X.hom dualStructure) ?_ ?_ (isPullback_sigma X)
    · exact v.isPullback
    · apply pullback.hom_ext
      · rw [Category.assoc, v.compat, Category.assoc, sigma_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, sigma_snd, v.isPullback.w]
        rfl
  have hD' : IsPullback m (v.j ≫ e.hom) (sigma X) Zs.subschemeι :=
    IsPullback.of_iso hD.flip (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp)
      (by simp) (by rw [Iso.refl_hom, Category.comp_id]; exact hι.symm)
  have hE := GoodNeighbourhood.isPullback_comap_subschemeι Zs (sigma X)
  have hφ := IsPullback.isoIsPullback_hom_fst _ _ hD' hE
  have hker : Stacks.RegularSectionSequence.zeroScheme X.left L t = Zs.comap (sigma X) := by
    rw [← Scheme.IdealSheafData.ker_subschemeι
        (Stacks.RegularSectionSequence.zeroScheme X.left L t),
      ← Scheme.IdealSheafData.ker_subschemeι (Zs.comap (sigma X))]
    change m.ker = _
    rw [← hφ, Scheme.Hom.ker_comp_of_isIso]
  rw [hker, hZs, comap_sigma_linearZero]

end Sard
end AbelianPetri

/-!
# `H0EpsUpperBound`

`h⁰(Z, A_ε) ≤ 2 h⁰(C, D)` from left exactness of `H⁰` on the ε-sequence
`0 → j_* j^* A_ε → A_ε → j_* j^* A_ε → 0` (`EpsSequence`, named: the first map is `ε ·`, injective
because `Z` is flat over `ℂ[ε]`; the cokernel is `A_ε / ε A_ε = j_* j^* A_ε` because `C ⊂ Z` is cut
out by `ε`), `H⁰(Z, j_* G) = H⁰(C, G)` for the closed immersion `j`, and `H⁰(C, 𝒪_C(D)) = L(D)`
(`lineBundleH0`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

/-- **The ε-sequence of an invertible module on a first-order deformation** (named, true):
`0 → j_* j^* A_ε →(ε·) A_ε → j_* j^* A_ε → 0`. `Z` is flat over `ℂ[ε]`, so is `A_ε`; tensoring
`0 → (ε) → ℂ[ε] → ℂ → 0` with `A_ε` gives `0 → ε A_ε → A_ε → A_ε/ε A_ε → 0`, with
`(ε) ≅ ℂ` as `ℂ[ε]`-modules, and `A_ε / ε A_ε = j_* j^* A_ε` since `j` is the closed immersion cut
out
by `ε` (`v.isPullback`). -/
def EpsSequence : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (t : Γ(L, ⊤)) (v : EmbeddedFirstOrder X L t)
    (Aε : v.Z.Modules), Stacks.Ample.IsInvertibleModule v.Z Aε →
    ∃ S : ShortComplex v.Z.Modules, S.ShortExact ∧ Nonempty (S.X₂ ≅ Aε) ∧
      Nonempty (S.X₁ ≅ (Scheme.Modules.pushforward v.j).obj
          ((Scheme.Modules.pullback v.j).obj Aε)) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward v.j).obj ((Scheme.Modules.pullback v.j).obj Aε))

instance isClosedImmersion_dualClosedPoint : IsClosedImmersion dualClosedPoint :=
  IsClosedImmersion.spec_of_surjective _ fun x => ⟨(TrivSqZeroExt.inl x : DualNumber ℂ), rfl⟩

theorem isClosedImmersion_j {X : Over (Spec (.of ℂ))} {L : X.left.Modules}
    {t : Γ(L, ⊤)} (v : EmbeddedFirstOrder X L t) : IsClosedImmersion v.j :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) v.isPullback.flip inferInstance

/-- Left exactness of `H⁰` as a dimension bound. -/
theorem finrank_le_add_of_exact {K V₁ V₂ V₃ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    (f : V₁ →ₗ[K] V₂) (g : V₂ →ₗ[K] V₃) (hf : Function.Injective f) (hfg : Function.Exact f g) :
    Module.finrank K V₂ ≤ Module.finrank K V₁ + Module.finrank K V₃ := by
  by_cases h2 : FiniteDimensional K V₂
  · have hrn := LinearMap.finrank_range_add_finrank_ker g
    have hker : LinearMap.ker g = LinearMap.range f := hfg.linearMap_ker_eq
    have h1 : Module.finrank K (LinearMap.range f) = Module.finrank K V₁ :=
      LinearMap.finrank_range_of_inj hf
    have h3 : Module.finrank K (LinearMap.range g) ≤ Module.finrank K V₃ :=
      Submodule.finrank_le _
    rw [hker, h1] at hrn
    omega
  · rw [Module.finrank_of_not_finite h2]
    exact Nat.zero_le _

/-- **`H0EpsUpperBound` from `EpsSequence`.** -/
theorem h0EpsUpperBound_of (hE : EpsSequence) : H0EpsUpperBound := by
  intro X L t _ _ _ _ v D Aε hA ⟨hj⟩
  obtain ⟨S, hS, ⟨e2⟩, ⟨e1⟩, ⟨e3⟩⟩ := hE X L t v Aε hA
  set g := v.ι ≫ pullback.fst X.hom dualStructure ≫ X.hom
  have := isClosedImmersion_j v
  have hcurve : v.j ≫ g = curveOf X L t := by
    simp only [g, curveOf]
    rw [← v.compat]
    simp only [Category.assoc]
  -- `H⁰(Z, j_* j^* A_ε) ≅ H⁰(C, 𝒪_C(D))`
  have eC : ∀ M : v.Z.Modules,
      (M ≅ (Scheme.Modules.pushforward v.j).obj ((Scheme.Modules.pullback v.j).obj Aε)) →
      Nonempty (cohomologyOverField ℂ g M 0 ≅
        cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) := by
    intro M eM
    have i1 := cohomologyOverFieldIso ℂ g (eM ≪≫ (Scheme.Modules.pushforward v.j).mapIso hj) 0
    have i2 := cohomologyOverFieldPushforwardIsoOfIsClosedImmersion ℂ v.j g (lineBundle L t D) 0
    rw [hcurve] at i2
    exact ⟨i1 ≪≫ i2.symm⟩
  obtain ⟨c1⟩ := eC _ e1
  obtain ⟨c3⟩ := eC _ e3
  -- finite dimensionality and dimension of `H⁰(C, 𝒪_C(D))`
  have : Stacks.SheafOfModules.IsInvertible
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.sheaf.obj
      (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.ringCatSheaf.property
      (lineBundle L t D) :=
    (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) D)).property
  have hcoh : (lineBundle L t D).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ _
  have hfin : FiniteDimensional ℂ
      (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) :=
    cohomologyFiniteDimensionalOverFieldOn ℂ (curveOf X L t) _ hcoh 0
  have hh0 := lineBundleH0 X L t D
  have : FiniteDimensional ℂ (cohomologyOverField ℂ g S.X₃ 0) :=
    Module.Finite.equiv c3.toLinearEquiv.symm
  obtain ⟨-, hinj, hex, -, -⟩ := exists_cohomologyOverField_longExactSequence ℂ g hS
  have key := finrank_le_add_of_exact
    (cohomologyOverFieldMap ℂ g S.f 0).hom (cohomologyOverFieldMap ℂ g S.g 0).hom hinj (hex 0)
  rw [c1.toLinearEquiv.finrank_eq, c3.toLinearEquiv.finrank_eq, hh0,
    finrank_cohomologyOverField_eq_of_iso ℂ g e2 0] at key
  omega

end Sard
end AbelianPetri

/-!
# `ExistsPiecesWithTangentBounds` split

`PieceWithTangentBounds` asks, at each tangent `ξ'` of the stratum over `dualPt c u`, for an
extension `A_ε` of `𝒪(D)` with `h⁰(A_ε) ≥ 2 h⁰(D)` on every embedded first-order deformation `v`
that is the linear direction `V(t + ε u)`. Two different ingredients:

* the stratum itself (`PieceWithFamily`, named): the extension lives on the one scheme
  `Z_u = V(t + ε u) ⊂ X[ε]` (the base change of the universal curve over `𝔸ⁿ` along `dualPt c u`;
  the reduced Brill–Noether stratum has `π_* 𝒜` locally free of rank `r + 1` by Grauert, so its
  restriction to `ξ'` has `h⁰ = 2 (r + 1)`);
* transport along the isomorphism `v.Z ≅ Z_u` of `LinearDirection` (`extendsAtLeast_of_linearZero`,
  proved here).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

/-- `C_t → Z → X[ε]` is `C_t → X → X[ε]` (closed fibre). -/
theorem j_ι_sigma {t : Γ(L, ⊤)} (v : EmbeddedFirstOrder X L t) :
    v.j ≫ v.ι = (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι ≫ sigma X := by
  apply pullback.hom_ext
  · rw [Category.assoc, v.compat, Category.assoc, sigma_fst, Category.comp_id]
  · rw [Category.assoc, v.isPullback.w, Category.assoc, sigma_snd]
    rfl

section At

variable {t : Γ(L, ⊤)}
  [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

variable (L t) in
/-- **`𝒪(D)` extends with `h⁰ ≥ 2 h⁰(D)` over `ι' : Z' → X[ε]`**: an invertible `A_ε` on `Z'`
restricting to `𝒪(D)` along every lift `C_t → Z'` of the closed fibre `C_t → X → X[ε]`, with
`h⁰(Z', A_ε) ≥ 2 h⁰(D)`. -/
def ExtendsAtLeastAt (Z' : Scheme.{0}) (ι' : Z' ⟶ pullback X.hom dualStructure)
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ) :
    Prop :=
  ∃ Aε : Z'.Modules, Stacks.Ample.IsInvertibleModule Z' Aε ∧
    (∀ jC : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme ⟶ Z',
      jC ≫ ι' = (Stacks.RegularSectionSequence.zeroScheme X.left L t).subschemeι ≫ sigma X →
      Nonempty ((Scheme.Modules.pullback jC).obj Aε ≅ lineBundle L t D)) ∧
    2 * h0 (curveOf X L t) D ≤
      Module.finrank ℂ (cohomologyOverField ℂ (ι' ≫ pullback.fst X.hom dualStructure ≫ X.hom) Aε 0)

omit [IsProper (curveOf X L t)] in
/-- **Transport along an isomorphism over `X[ε]`.** -/
theorem extendsAtLeastAt_of_iso {Z' Z'' : Scheme.{0}} {ι' : Z' ⟶ pullback X.hom dualStructure}
    {ι'' : Z'' ⟶ pullback X.hom dualStructure} (e : Z'' ≅ Z') (he : e.hom ≫ ι' = ι'')
    {D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    (h : ExtendsAtLeastAt L t Z' ι' D) : ExtendsAtLeastAt L t Z'' ι'' D := by
  obtain ⟨Aε, hA, hj, hh⟩ := h
  refine ⟨(Scheme.Modules.pullback e.hom).obj Aε, ?_, ?_, ?_⟩
  · exact isInvertible_pullbackObj e.hom Aε
  · intro jC hjC
    obtain ⟨i⟩ := hj (jC ≫ e.hom) (by rw [Category.assoc, he, hjC])
    exact ⟨(Scheme.Modules.pullbackComp jC e.hom).app Aε ≪≫ i⟩
  · set g := ι'' ≫ pullback.fst X.hom dualStructure ≫ X.hom
    have hg : e.inv ≫ g = ι' ≫ pullback.fst X.hom dualStructure ≫ X.hom := by
      simp only [g]
      rw [← he, Category.assoc, Iso.inv_hom_id_assoc]
    have i1 : (Scheme.Modules.pullback e.hom).obj Aε ≅
        (Scheme.Modules.pushforward e.inv).obj Aε :=
      (Scheme.Modules.pullbackIsoPushforward e.symm).app Aε
    have i2 := cohomologyOverFieldPushforwardIsoOfIsClosedImmersion ℂ e.inv g Aε 0
    rw [hg] at i2
    rw [finrank_cohomologyOverField_eq_of_iso ℂ g i1 0, ← i2.toLinearEquiv.finrank_eq]
    exact hh

/-- On an embedded first-order deformation, `ExtendsAtLeastAt` is `ExtendsAtLeast`. -/
theorem extendsAtLeast_of_at (v : EmbeddedFirstOrder X L t)
    {D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ}
    (h : ExtendsAtLeastAt L t v.Z v.ι D) : ExtendsAtLeast v D := by
  obtain ⟨Aε, hA, hj, hh⟩ := h
  exact ⟨Aε, hA, hj v.j (j_ι_sigma v), hh⟩

end At

/-- `Z_u = V(t + ε u) ⊂ X[ε]`. -/
noncomputable abbrev linZ (b : Fin n → Γ(L, ⊤)) (c u : Fin n → ℂ) :
    (pullback X.hom dualStructure).IdealSheafData :=
  Stacks.RegularSectionSequence.zeroScheme (pullback X.hom dualStructure) (epsBundle X L)
    (sectionEps X L b c u)

/-- **`A_ε` on `Z_u` with the required sections.** -/
abbrev ExtendsAtLeastOn (b : Fin n → Γ(L, ⊤)) (c u : Fin n → ℂ)
    [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
    [IsCurve ℂ (curveOf X L (comb X L b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
    (D : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ) :
    Prop :=
  ExtendsAtLeastAt L (comb X L b c) (linZ b c u).subscheme (linZ b c u).subschemeι D

/-- **Transport along `LinearDirection`**. -/
theorem extendsAtLeast_of_linearZero {b : Fin n → Γ(L, ⊤)} {c u : Fin n → ℂ}
    [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
    [IsCurve ℂ (curveOf X L (comb X L b c))]
    [IsLocallyNoetherian
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
    {D : ClosedPoint
      (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ}
    (h : ExtendsAtLeastOn b c u D) (v : EmbeddedFirstOrder X L (comb X L b c))
    (hv : LinearDirection b c u v) : ExtendsAtLeast v D := by
  obtain ⟨e, he⟩ := hv
  exact extendsAtLeast_of_at v (extendsAtLeastAt_of_iso e he h)

variable (X L n) in
/-- **A Brill–Noether stratum with its family** (named, true): `PieceWithTangentBounds` with the
tangent clause on `Z_u = V(t + ε u)` itself. On the reduced stratum of `W^r_d` over the smooth
locus of `|L|` (`h⁰ = r + 1` constant), the pushforward of the Poincaré bundle is locally free of
rank `r + 1` and commutes with base change (Grauert); its restriction along a tangent
`ξ' : Spec ℂ[ε] → W` over `dualPt c u` is an invertible `A_ε` on `Z_u` (the base change of the
universal curve `V(Σ xᵢ bᵢ) ⊂ X × 𝔸ⁿ` along `dualPt c u`) with `H⁰ = ℂ[ε]^{r+1}`. -/
structure PieceWithFamily (b : Fin n → Γ(L, ⊤)) (r d : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  cover : ∀ c, FailsWith X L n r d (comb X L b c) →
    ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c
  realize : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (_ : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
      (D K : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L (comb X L b c)) K ∧
      IsBasePointFree (curveOf X L (comb X L b c)) D ∧
      2 ≤ h0 (curveOf X L (comb X L b c)) D ∧
      (divDeg D = d ∧ h0 (curveOf X L (comb X L b c)) D = r + 1) ∧
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) ∧
      ∀ (u : Fin n → ℂ), (∃ ξ' : Spec (.of (DualNumber ℂ)) ⟶ W,
          dualClosedPoint ≫ ξ' = w ∧ ξ' ≫ p = dualPt c u) →
        ExtendsAtLeastOn b c u D

variable (X L n) in
/-- Every stratum has a piece with its family (named, true). -/
def ExistsPiecesWithFamily : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r →
    Nonempty (PieceWithFamily X L n b r d)

/-- A piece with its family is a piece with tangent bounds. -/
noncomputable def pieceWithTangentBounds_of {b : Fin n → Γ(L, ⊤)} {r d : ℕ}
    (F : PieceWithFamily X L n b r d) : PieceWithTangentBounds X L n b r d where
  W := F.W
  s := F.s
  ft := F.ft
  qc := F.qc
  p := F.p
  hover := F.hover
  cover := F.cover
  realize c w hws hwp := by
    obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, hext⟩ := F.realize c w hws hwp
    exact ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni,
      fun u hl v hv => extendsAtLeast_of_linearZero (hext u hl) v hv⟩

/-- **`ExistsPiecesWithTangentBounds` from `ExistsPiecesWithFamily`.** -/
theorem existsPiecesWithTangentBounds_of (hF : ExistsPiecesWithFamily X L n) :
    ExistsPiecesWithTangentBounds X L n :=
  fun b hb r d hr =>
    let ⟨F⟩ := hF b hb r d hr
    ⟨pieceWithTangentBounds_of F⟩

/-! ### The universal curve over `𝔸ⁿ` -/

variable (X) in
/-- The coordinate `xᵢ` on `X × 𝔸ⁿ`. -/
noncomputable def coordA (i : Fin n) : Γ(pullback X.hom (affStr n), ⊤) :=
  (pullback.snd X.hom (affStr n)).appTop.hom
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv.hom (MvPolynomial.X i))

/-- The universal section `Σ xᵢ pr^* bᵢ` of `pr^* L` on `X × 𝔸ⁿ`. -/
noncomputable def univSection (b : Fin n → Γ(L, ⊤)) :
    Γ((Scheme.Modules.pullback (pullback.fst X.hom (affStr n))).obj L, ⊤) :=
  ∑ i, coordA X i • pullbackGlobal (pullback.fst X.hom (affStr n)) L (b i)

/-- The universal curve `𝒞 = V(Σ xᵢ bᵢ) ⊂ X × 𝔸ⁿ`. -/
noncomputable abbrev univCurve (b : Fin n → Γ(L, ⊤)) :
    (pullback X.hom (affStr n)).IdealSheafData :=
  Stacks.RegularSectionSequence.zeroScheme _ _ (univSection b)

/-- `𝒞 → 𝔸ⁿ`. -/
noncomputable abbrev univQ (b : Fin n → Γ(L, ⊤)) : (univCurve b).subscheme ⟶ affSp n :=
  (univCurve b).subschemeι ≫ pullback.snd X.hom (affStr n)

theorem dualPt_affStr (c u : Fin n → ℂ) : dualPt c u ≫ affStr n = dualStructure := by
  rw [dualPt, affStr, dualStructure, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change MvPolynomial.eval₂ (algebraMap ℂ (DualNumber ℂ)) _
      (algebraMap ℂ (MvPolynomial (Fin n) ℂ) x) = algebraMap ℂ (DualNumber ℂ) x
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C]

/-- The base change `𝒞 ×_{𝔸ⁿ} Spec ℂ[ε] → X[ε]` along `ξ : Spec ℂ[ε] → 𝔸ⁿ`. -/
noncomputable def univToXeps (b : Fin n → Γ(L, ⊤)) (ξ : Spec (.of (DualNumber ℂ)) ⟶ affSp n)
    (hξ : ξ ≫ affStr n = dualStructure) :
    pullback (univQ b) ξ ⟶ pullback X.hom dualStructure :=
  pullback.lift
    (pullback.fst _ _ ≫ (univCurve b).subschemeι ≫ pullback.fst X.hom (affStr n))
    (pullback.snd _ _) (by
      have h1 := pullback.condition (f := X.hom) (g := affStr n)
      have h2 := pullback.condition (f := univQ b) (g := ξ)
      rw [← hξ, ← Category.assoc (pullback.snd _ _) ξ, ← h2]
      simp only [univQ, Category.assoc, h1])

variable (X L n) in
/-- **The universal curve commutes with the base change `dualPt c u`** (named, true): the base
change of `𝒞 = V(Σ xᵢ bᵢ)` along `dualPt c u : Spec ℂ[ε] → 𝔸ⁿ` is `Z_u = V(t + ε u)`, over
`X[ε]`. `X[ε] = (X × 𝔸ⁿ) ×_{𝔸ⁿ} Spec ℂ[ε]`, so the base change is the pullback of `𝒞` along
`h = id × dualPt c u : X[ε] → X × 𝔸ⁿ`; zero schemes of an invertible module commute with
pullback (`Stacks.Divisors.zeroScheme_pullback`), and `h^* xᵢ = cᵢ + uᵢ ε`, so
`h^* Σ xᵢ bᵢ = Σ cᵢ bᵢ + ε Σ uᵢ bᵢ` through `h^* pr^* L ≅ pr^* L`. -/
def UniversalCurveBaseChange [Stacks.Ample.IsInvertibleModule X.left L] : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (c u : Fin n → ℂ),
    ∃ e : pullback (univQ b) (dualPt c u) ≅ (linZ b c u).subscheme,
      e.hom ≫ (linZ b c u).subschemeι = univToXeps b (dualPt c u) (dualPt_affStr c u)

variable (X L n) in
/-- **A Brill–Noether stratum over the universal curve** (named, true): `PieceWithFamily` with
the tangent clause on the base change `𝒞 ×_{𝔸ⁿ, dualPt c u} Spec ℂ[ε]` of the universal curve:
the Poincaré bundle `𝒜` on `𝒞 ×_{𝔸ⁿ} W` restricted along `ξ'`, whose `H⁰` is `ℂ[ε]^{r+1}` by
Grauert (`π_* 𝒜` locally free of rank `r + 1` on the reduced stratum, `h⁰ = r + 1` constant). -/
structure PieceUniversal (b : Fin n → Γ(L, ⊤)) (r d : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  cover : ∀ c, FailsWith X L n r d (comb X L b c) →
    ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c
  realize : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L (comb X L b c))) (_ : Smooth (curveOf X L (comb X L b c)))
      (_ : IsCurve ℂ (curveOf X L (comb X L b c)))
      (_ : IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme)
      (D K : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L (comb X L b c)) K ∧
      IsBasePointFree (curveOf X L (comb X L b c)) D ∧
      2 ≤ h0 (curveOf X L (comb X L b c)) D ∧
      (divDeg D = d ∧ h0 (curveOf X L (comb X L b c)) D = r + 1) ∧
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) ∧
      ∀ (u : Fin n → ℂ), (∃ ξ' : Spec (.of (DualNumber ℂ)) ⟶ W,
          dualClosedPoint ≫ ξ' = w ∧ ξ' ≫ p = dualPt c u) →
        ExtendsAtLeastAt L (comb X L b c) (pullback (univQ b) (dualPt c u))
          (univToXeps b (dualPt c u) (dualPt_affStr c u)) D

variable (X L n) in
/-- Every stratum has a piece over the universal curve (named, true). -/
def ExistsPiecesUniversal : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r →
    Nonempty (PieceUniversal X L n b r d)

/-- A piece over the universal curve is a piece with its family. -/
noncomputable def pieceWithFamily_of [Stacks.Ample.IsInvertibleModule X.left L]
    (hU : UniversalCurveBaseChange X L n) {b : Fin n → Γ(L, ⊤)} {r d : ℕ}
    (F : PieceUniversal X L n b r d) : PieceWithFamily X L n b r d where
  W := F.W
  s := F.s
  ft := F.ft
  qc := F.qc
  p := F.p
  hover := F.hover
  cover := F.cover
  realize c w hws hwp := by
    obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, hext⟩ := F.realize c w hws hwp
    refine ⟨hs, i1, i2, i3, i4, D, K, hK, hD, h2, hdeg, hni, fun u hl => ?_⟩
    obtain ⟨e, he⟩ := hU b c u
    exact extendsAtLeastAt_of_iso e.symm (by rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc])
      (hext u hl)

/-- **`ExistsPiecesWithTangentBounds` from the universal curve's base change and the strata over
it.** -/
theorem existsPiecesWithTangentBounds_of_universal [Stacks.Ample.IsInvertibleModule X.left L]
    (hU : UniversalCurveBaseChange X L n) (hP : ExistsPiecesUniversal X L n) :
    ExistsPiecesWithTangentBounds X L n :=
  existsPiecesWithTangentBounds_of fun b hb r d hr =>
    let ⟨F⟩ := hP b hb r d hr
    ⟨pieceWithFamily_of hU F⟩

end Sard
end AbelianPetri
