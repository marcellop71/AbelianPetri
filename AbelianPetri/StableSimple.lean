/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.CurveQuotient

/-!
# Stable sheaves are simple

`StableIsSimple` (a nonzero endomorphism of a μ_H-stable sheaf is an isomorphism) derived
(`stableIsSimple_of`) from one standard statement:

* `MonoEndIsIso`: an injective endomorphism of a coherent sheaf on `X` is an isomorphism (on a
  proper scheme the cokernel has zero Hilbert polynomial; equivalently `End(F)` is a
  finite-dimensional `ℂ`-algebra in which left composition with `e` is injective).

Proved here: a nonzero endomorphism `e` of a μ_H-stable `F` is injective (`mono_of_isMuStable`).
With `K = ker e` and `I = coim e ⊆ F`: if `rk K = 0`, then `K = 0` because `F` is torsion free
(`isZero_of_mono_torsionFree`); if `rk I = 0`, then `I = 0` and `e = 0`; otherwise both are
proper subsheaves, so `μ(K) < μ(F)` and `μ(I) < μ(F)`, against `c₁(F)·H = c₁(K)·H + c₁(I)·H`
and `rk F = rk K + rk I`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace AbelianPetri

/-- **A coherent subsheaf of rank `0` of a torsion-free sheaf is zero.** -/
theorem isZero_of_mono_torsionFree (X : Over (Spec (.of ℂ))) [IsIntegral X.left]
    {F I : X.left.Modules} (hF : Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree F)
    (j : I ⟶ F) [Mono j] (hI : I.IsCoherent) (h0 : rk X I = 0) : IsZero I := by
  refine IsZero.of_mono_eq_zero j ?_
  have hq := (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    _ I hI).1
  have hlt := rank_lt_aleph0_of_isCoherent I hI
  have hr : Scheme.Modules.rank I = 0 := by
    unfold rk at h0
    rcases Cardinal.toNat_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  have happ : ∀ U : X.left.affineOpens, j.app U.1 = (0 : I ⟶ F).app U.1 := by
    intro U
    ext x
    change j.app U.1 x = 0
    by_cases hne : Nonempty U.1
    · have hrU := Scheme.Modules.rank_eq_rank_sections I U.2 (hne := hne)
      rw [hr] at hrU
      have : IsDomain Γ(X.left, U.1) := IsIntegral.component_integral U.1
      obtain ⟨a, ha, hax⟩ := rank_eq_zero_iff.1 hrU.symm x
      have h1 : a • j.app U.1 x = 0 := by
        rw [← Scheme.Modules.Hom.app_smul, hax, map_zero]
      refine hF U.1 _ fun y hy => ⟨X.left.presheaf.germ U.1 y hy a, ?_, ?_⟩
      · intro h
        exact ha (germ_injective_of_isIntegral X.left y hy (by rw [h, map_zero]))
      · exact (F.val.germ_smul y U.1 hy a (j.app U.1 x)).symm.trans (by erw [h1, map_zero]; rfl)
    · have hbot : U.1 = ⊥ := by
        ext y
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hy => hne ⟨⟨y, hy⟩⟩
      exact eq_zero_of_eq_bot F hbot _
  apply (Scheme.Modules.toPresheaf X.left).map_injective
  let N' : TopCat.Sheaf AddCommGrpCat X.left := ⟨F.presheaf, F.isSheaf⟩
  exact TopCat.Sheaf.hom_ext I.presheaf N' (B := fun U : X.left.affineOpens => U.1)
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using X.left.isBasis_affineOpens)
    happ

/-- An injective endomorphism of a coherent sheaf is an isomorphism. -/
def MonoEndIsIso (X : Over (Spec (.of ℂ))) : Prop :=
  ∀ F : X.left.Modules, F.IsCoherent → ∀ e : F ⟶ F, Mono e → IsIso e

/-- Two parts of smaller slope cannot add up to the whole. -/
theorem slope_add_contra {a b r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (ha : a / r < (a + b) / (r + s)) (hb : b / s < (a + b) / (r + s)) : False := by
  have hrs : 0 < r + s := by linarith
  rw [div_lt_div_iff₀ hr hrs] at ha
  rw [div_lt_div_iff₀ hs hrs] at hb
  nlinarith

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A nonzero endomorphism of a μ_H-stable sheaf is injective.** -/
theorem mono_of_isMuStable [IsProper X.hom] [IsLocallyNoetherian X.left] {F : X.left.Modules}
    (hF : IsMuStable X L F) (e : F ⟶ F) (he : e ≠ 0) : Mono e := by
  obtain ⟨hFc, hTF, hpos, hst⟩ := hF
  have hK : (kernel e).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hFc hFc e
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι e) (Abelian.coimage.π e) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι e) }
  have hIc : (Abelian.coimage e).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hFc (kernel.ι e)
  let ι : Abelian.coimage e ⟶ F := Abelian.coimageImageComparison e ≫ Abelian.image.ι e
  have hfac : Abelian.coimage.π e ≫ ι = e := Abelian.coimage_image_factorisation e
  have hrk := rankAdditive X S hS hK hFc hIc
  have hdeg := degH_add_of_shortExact L hS hK hFc hIc hrk
  change rk X F = rk X (kernel e) + rk X (Abelian.coimage e) at hrk
  change degH X L F = degH X L (kernel e) + degH X L (Abelian.coimage e) at hdeg
  by_cases hK0 : rk X (kernel e) = 0
  · have hz := isZero_of_mono_torsionFree X hTF (kernel.ι e) hK hK0
    exact Preadditive.mono_of_kernel_zero (hz.eq_of_src _ _)
  by_cases hI0 : rk X (Abelian.coimage e) = 0
  · have hz := isZero_of_mono_torsionFree X hTF ι hIc hI0
    exact absurd (by rw [← hfac, hz.eq_of_src ι 0, comp_zero]) he
  exfalso
  have h1 := hst (kernel e) (kernel.ι e) ⟨inferInstance, hK, by omega, by omega⟩
  have h2 := hst (Abelian.coimage e) ι ⟨inferInstance, hIc, by omega, by omega⟩
  unfold slope at h1 h2
  rw [hdeg, hrk] at h1 h2
  push_cast at h1 h2
  exact slope_add_contra (by exact_mod_cast Nat.pos_of_ne_zero hK0)
    (by exact_mod_cast Nat.pos_of_ne_zero hI0) h1 h2

/-- **`StableIsSimple`** from `MonoEndIsIso`. -/
theorem stableIsSimple_of [IsProper X.hom] [IsLocallyNoetherian X.left] (hM : MonoEndIsIso X) :
    StableIsSimple X L := fun F hF e he =>
  hM F hF.1 e (mono_of_isMuStable L hF e he)

/-- `SurfaceBackground27` with `StableIsSimple` replaced by `MonoEndIsIso`. -/
def SurfaceBackground28 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  Adjunction X L n ∧ chi X L = n ∧ DegreeDivisible X L ∧ BogomolovSemistable X L ∧
    LMConstruction X L n ∧ FlatInTrivial X L ∧
    ChiStructureZero X ∧ PushedDegree X L ∧ CurveQuotientZeroDim X L ∧
    TorsionDegreeNonneg X L ∧ LMStableE X L n ∧ ElementaryKernel X L n ∧ ImageOnCurve X L ∧
    MukaiKernelHomogeneous X L ∧ CanonicalMap X L ∧ Prop314 X L ∧ ExtensionStable X L ∧
    Prop315 X L ∧ MonoEndIsIso X ∧ HomCount X L ∧ InfinitesimalCriterion X L n

/-- **The thesis's theorem from the named statements**, with `StableIsSimple` reduced to
`MonoEndIsIso`. -/
theorem mainTheorem_of_28
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground28 X L n) :
    MainTheorem :=
  mainTheorem_of_27 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD, hZ, hD, hE, hKer, hImg, hM,
      hcan, h314, hext, h315, hME, hcount, h1⟩ := hX X hdim L hamp n hn hh0 hNS
    have : IsProper X.hom := inferInstance
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    exact ⟨hAdj, hχ, hdiv, hBog, hcon, hF, hO, hPD, hZ, hD, hE, hKer, hImg, hM, hcan,
      h314, hext, h315, stableIsSimple_of L hME, hcount, h1⟩

end AbelianPetri
