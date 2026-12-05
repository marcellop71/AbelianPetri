/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelsPicZero
import StacksFrontier.AlgebraicGeometry.Divisors.DeterminantTwistBoundDivisorQuotient
import StacksFrontier.AlgebraicGeometry.Modules.ExteriorPowerDeterminant
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSliceSite

/-!
# Determinants of the kernels, and the kernels of a pencil (degree `g - 1`, second proof)

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen`, step 3). `E = E_{C,A}`, `Q = i_*(A^∨ ⊗ K_C)`, `ψ : E → Q` nonzero (hence onto),
`K = ker ψ`.

Proved (no hypothesis beyond the setting of `KernelsChiZero`):
* (D1) `nonempty_det_iso_unit`, `nonempty_det_kernel_iso_unit`: if `K` is finite locally free,
  `det K = ⋀ʳ K ≅ 𝒪_X`. Stacks Tag 0B3T (`exists_cls_exteriorPower_eq`) on `0 → K → E → Q → 0`
  and on the canonical sequence `0 → 𝒪^r → E → Q → 0` gives `[det K] ∈ {0, ±[L]}`, and
  `c₁(K) · H = 0` pins it to `0`.
* (D2) `exists_shortExact_picZero`: a μ_H-semistable `F` of rank `2` with `c₁(F) · H = 0`,
  `χ(F) = 0` containing `P ∈ Pic⁰` is an extension `0 → P → F → M → 0` of a line bundle
  `M ∈ Pic⁰`. For `h⁰(A) = 2`, `exists_shortExact_invL` (for `ker ψ`) and
  `exists_shortExact_invL_of_pencil` (for `ker(φ - l q)`): `M ≅ P⁻¹`; here `K` is locally free as
  an extension of line bundles, so (D1) applies without hypothesis.
* (D3) `cls_eq_neg_of_kernel`, `cls_eq_neg_of_pencil`: for `h⁰(A) = 2`, a second class
  `P' ≠ P` of `Pic⁰` mapping nontrivially to the kernel has `[P'] = -[P]`.

Since proved, in `KernelsLocallyFree.lean` (`nonempty_det_kernel_iso_unit'`); in this file:
Not proved: (D1) for `h⁰(A) > 2` without the hypothesis that `K` is finite locally free (an
elementary modification of a locally free sheaf along a Cartier divisor is locally free; the
depth argument is not formalized here).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri
namespace KernelsDet

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction

section Classes

variable {Y : Scheme.{0}}

/-- Isomorphic invertible modules have the same Picard class. -/
theorem cls_congr {A B : Y.Modules} [Stacks.Ample.IsInvertibleModule Y A]
    [Stacks.Ample.IsInvertibleModule Y B] (e : A ≅ B) : cls A = cls B :=
  (Stacks.SheafOfModules.picardClass_eq_iff _ _ A B _ _).2 ⟨e⟩

/-- An invertible module is finite locally free of rank `1`. -/
theorem ofRank_one (A : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A 1 := by
  have hAg : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A := inferInstance
  exact (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ A).1
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hAg)

/-- Invertible modules with the same Picard class are isomorphic. -/
theorem nonempty_iso_of_cls_eq {A B : Y.Modules} [Stacks.Ample.IsInvertibleModule Y A]
    [Stacks.Ample.IsInvertibleModule Y B] (h : cls A = cls B) : Nonempty (A ≅ B) :=
  (Stacks.SheafOfModules.picardClass_eq_iff _ _ A B _ _).1 h

/-- `[𝒪_X] = 0`. -/
theorem cls_unit : cls (SheafOfModules.unit Y.ringCatSheaf) = 0 :=
  (AddOpposite.op_eq_zero_iff _).mp rfl

/-- A module isomorphic to an invertible module is invertible. -/
theorem isInvertibleModule_of_iso {A B : Y.Modules} [Stacks.Ample.IsInvertibleModule Y A]
    (e : A ≅ B) : Stacks.Ample.IsInvertibleModule Y B := by
  have hAg : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A := inferInstance
  have : Stacks.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property A :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hAg
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).1
    (@Stacks.SheafOfModules.isInvertible_of_iso _ _ _ _ _ _ _ _ _ e this)

/-- The tensor product of two invertible modules is invertible. -/
instance isInvertibleModule_tens (A B : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A]
    [Stacks.Ample.IsInvertibleModule Y B] : Stacks.Ample.IsInvertibleModule Y (tens Y A B) :=
  Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _

/-- `[A ⊗ B] = [A] + [B]`. -/
theorem cls_tens (A B : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A]
    [Stacks.Ample.IsInvertibleModule Y B] : cls (tens Y A B) = cls A + cls B := by
  have h := Stacks.SheafOfModules.picardClass_tensorSheaf Y.presheaf
    (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) A B
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
      (isInvertibleModule_tens A B))
  exact h.symm

/-- The top exterior power `⋀ʳ F` of a finite locally free `F` of rank `r` is invertible. -/
instance isInvertibleModule_exteriorPower (F : Y.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r] :
    Stacks.Ample.IsInvertibleModule Y (Scheme.Modules.exteriorPower F (r : ℤ)) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Scheme.Modules.isInvertible_exteriorPower_self F r)

/-- The invertible sheaf `𝒪(D)` of an effective Cartier divisor is invertible. -/
instance isInvertibleModule_invertibleSheaf' (D : Y.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] :
    Stacks.Ample.IsInvertibleModule Y (Stacks.Divisors.invertibleSheaf' D) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.Divisors.isInvertible_invertibleSheaf_picard D)

theorem cls_invertibleSheaf' (D : Y.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] :
    cls (Stacks.Divisors.invertibleSheaf' D) = Stacks.Divisors.picardClass D := rfl

/-- **`[𝒪_X(Z(t))] = [L]`** for a nonzero section `t` of an invertible `L` on an integral
scheme (Stacks 01X0). -/
theorem picardClass_zeroScheme [IsIntegral Y] (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (t : Γ(L, ⊤)) (ht : t ≠ 0)
    [Stacks.Divisors.IsEffectiveCartierDivisor (Stacks.RegularSectionSequence.zeroScheme Y L t)] :
    Stacks.Divisors.picardClass (Stacks.RegularSectionSequence.zeroScheme Y L t) = cls L := by
  have hev := Stacks.SheafOfModules.sectionsOfTop_eval_top L t
  have hreg := isRegularSection_of_eval_top_ne_zero L (Stacks.SheafOfModules.sectionsOfTop L t)
    (by rw [hev]; exact ht)
  have e : Nonempty (L ≅ Stacks.Divisors.invertibleSheaf'
      (zeroScheme Y L ((Stacks.SheafOfModules.sectionsOfTop L t).eval (Opposite.op ⊤)))) :=
    ⟨invertibleSheafIsoZeroSchemeOfIsRegularSection L _ hreg⟩
  rw [hev] at e
  have e' : L ≅ Stacks.Divisors.invertibleSheaf'
      (Stacks.RegularSectionSequence.zeroScheme Y L t) := e.some
  exact (cls_congr e').symm

end Classes

section Elementary

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- `⋀ʳ F ≅ (⋀ʳ F)^∨∨` for `F` finite locally free of rank `r`. -/
noncomputable def exteriorPowerIsoHull {Y : Scheme.{0}} (F : Y.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r] :
    Scheme.Modules.exteriorPower F (r : ℤ) ≅
      reflexiveHull (Scheme.Modules.exteriorPower F (r : ℤ)) :=
  have := Scheme.Modules.isInvertible_exteriorPower_self F r
  have : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property
      (Scheme.Modules.exteriorPower F (r : ℤ)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 this
  have := isIso_toDoubleDual_of_isInvertible (Scheme.Modules.exteriorPower F (r : ℤ))
  asIso (toDoubleDual _)

/-- **(D1), the determinant of an elementary modification** ([Stacks, Tag 0B3T], bounded form).
Let `0 → F → G → i_* M → 0` be exact on `X`, with `F`, `G` finite locally free of rank `r` and
`i_* M = pushedLineBundle L t D'` a line bundle on the smooth curve `C = Z(t) ∈ |L|` pushed to
`X`. Then `det G ≅ det F ⊗ 𝒪_X(kC)` for some `k ≤ 1`: `[⋀ʳ G] = [⋀ʳ F] + k [L]`. -/
theorem exists_cls_exteriorPower_eq (hdim : topologicalKrullDim X.left = 2) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (S : ShortComplex X.left.Modules) (hS : S.ShortExact) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} S.X₁ r]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} S.X₂ r]
    (e : S.X₃ ≅ pushedLineBundle L t D') :
    ∃ k : ℕ, k ≤ 1 ∧ cls (Scheme.Modules.exteriorPower S.X₂ (r : ℤ)) =
      cls (Scheme.Modules.exteriorPower S.X₁ (r : ℤ)) + (k : ℤ) • cls L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have : Smooth X.hom := smooth_hom X
  have hreg : AlgebraicGeometry.IsRegular X.left := isRegular_of_smooth_over_field X.hom
  have ht : t ≠ 0 := ne_zero_of_curve X hdim L t
  have hD : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme X.left L t) :=
    Koszul.isEffectiveCartierDivisor_zeroScheme L t ht
  let G : (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.Modules :=
    (Stacks.Picard.picardRepresentative
    (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace
      ((divisorClass (curveOf X L t)) D')).obj
  have hG : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} G 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ G).1
      (Stacks.Picard.picardRepresentative
        (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme.toRingedSpace
          ((divisorClass (curveOf X L t)) D')).property
  have h₁ : S.X₁.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ X.hom _ r
  have h₂ : S.X₂.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ X.hom _ r
  have : Epi S.g := hS.epi_g
  obtain ⟨x⟩ : Nonempty X.left := inferInstance
  have : IsIntegral (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme :=
    inferInstance
  obtain ⟨k, hk, ⟨φ⟩⟩ := @exists_reflexiveHull_exteriorPower_iso_tensor_cartier X.left _ hreg
    hdim.le (Stacks.RegularSectionSequence.zeroScheme X.left L t) hD _ G 1 hG S h₁ h₂ hS.exact _
    e r ⊤ ⟨x, trivial⟩ (Scheme.Modules.isFiniteLocallyFreeOfRank_over S.X₁ ⊤ r)
    (Scheme.Modules.isFiniteLocallyFreeOfRank_over S.X₂ ⊤ r)
  refine ⟨k, hk.trans (min_le_left _ _), ?_⟩
  have hDk : Stacks.Divisors.IsEffectiveCartierDivisor
      (Stacks.RegularSectionSequence.zeroScheme X.left L t ^ k) := inferInstance
  have hOk : Stacks.Ample.IsInvertibleModule X.left (Stacks.Divisors.invertibleSheaf'
      (Stacks.RegularSectionSequence.zeroScheme X.left L t ^ k)) := inferInstance
  have hE1 : Stacks.Ample.IsInvertibleModule X.left
      (Scheme.Modules.exteriorPower S.X₁ (r : ℤ)) := inferInstance
  have hT : Stacks.Ample.IsInvertibleModule X.left (tens X.left (Stacks.Divisors.invertibleSheaf'
      (Stacks.RegularSectionSequence.zeroScheme X.left L t ^ k))
        (Scheme.Modules.exteriorPower S.X₁ (r : ℤ))) := isInvertibleModule_tens _ _
  let ψ : tens X.left (Stacks.Divisors.invertibleSheaf'
      (Stacks.RegularSectionSequence.zeroScheme X.left L t ^ k))
      (Scheme.Modules.exteriorPower S.X₁ (r : ℤ)) ≅
      Scheme.Modules.exteriorPower S.X₂ (r : ℤ) :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso (exteriorPowerIsoHull S.X₁ r) ≪≫
      φ ≪≫ (exteriorPowerIsoHull S.X₂ r).symm
  have h1 := cls_congr ψ
  have h2 := cls_tens (Stacks.Divisors.invertibleSheaf'
      (Stacks.RegularSectionSequence.zeroScheme X.left L t ^ k))
    (Scheme.Modules.exteriorPower S.X₁ (r : ℤ))
  have h3 : cls (Stacks.Divisors.invertibleSheaf'
      (Stacks.RegularSectionSequence.zeroScheme X.left L t ^ k)) = (k : ℤ) • cls L := by
    rw [cls_invertibleSheaf', Stacks.Divisors.picardClass_pow, picardClass_zeroScheme L t ht,
      natCast_zsmul]
  rw [← h1, h2, h3, add_comm]

end Elementary

section Trivial

variable {Y : Scheme.{0}}

/-- `↥(powersetCard (Fin m) m)` has exactly one element, `univ`. -/
instance uniquePowersetCard (m : ℕ) : Unique (Set.powersetCard (Fin m) m) where
  default := ⟨Finset.univ, by simp [Set.powersetCard]⟩
  uniq := fun s => by
    apply Subtype.ext
    exact Finset.eq_univ_of_card _ (by simp [Set.powersetCard])

instance isFiniteLocallyFreeOfRank_trivialSheaf (m : ℕ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (trivialSheaf Y m) m :=
  SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv (Fin m) m (Equiv.refl _)

/-- `det 𝒪^m = ⋀ᵐ 𝒪^m ≅ 𝒪`. -/
theorem cls_exteriorPower_trivialSheaf (m : ℕ) :
    cls (Scheme.Modules.exteriorPower (trivialSheaf Y m) (m : ℤ)) = 0 := by
  let e : Scheme.Modules.exteriorPower (trivialSheaf Y m) (m : ℤ) ≅
      SheafOfModules.unit Y.ringCatSheaf :=
    Stacks.SheafOfModules.exteriorPowerFreeIsoOfIsoAnyIndex _ (Fin m) m
      (SheafOfModules.algebras _ (trivialSheaf Y m)) (Iso.refl _) ≪≫
    Stacks.SheafOfModules.freeIsoOfEquiv (Equiv.ofUnique _ PUnit) ≪≫
    Stacks.AmpleEventualGeneration.freePUnitIso Y
  rw [cls_congr e]
  exact cls_unit

end Trivial

section LocallyFree

variable {X : Over (Spec (.of ℂ))}

/-- **An extension of finite locally free sheaves is finite locally free**: the middle term is
flat (`FlatTwoOutOfThree`) and coherent, hence of finite presentation. -/
theorem isFiniteLocallyFree_middle [IsLocallyNoetherian X.left] {S : ShortComplex X.left.Modules}
    (hS : S.ShortExact) (h₁ : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} S.X₁)
    (h₃ : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} S.X₃) :
    SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} S.X₂ := by
  obtain ⟨hf₁, -⟩ := (SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation
    S.X₁).mp h₁
  obtain ⟨hf₃, -⟩ := (SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation
    S.X₃).mp h₃
  have hc₁ : S.X₁.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ h₁
  have hc₃ : S.X₃.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ h₃
  have hc₂ : S.X₂.IsCoherent := ExtMin.isCoherent_of_shortExact hS hc₁ hc₃
  exact (SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation S.X₂).mpr
    ⟨Stacks.SheafOfModules.FlatTwoOutOfThree.isFlat_middle_of_shortExact X.left.sheaf S hS hf₁ hf₃,
      Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' S.X₂⟩

/-- A finite locally free sheaf on an integral scheme has constant rank `rk F`. -/
theorem isFiniteLocallyFreeOfRank_rk [IsIntegral X.left] (F : X.left.Modules)
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F (rk X F) :=
  @Scheme.Modules.isFiniteLocallyFreeOfRank_of_fiberRank_eq _ _ F hF (rk X F)
    (genericPoint X.left) (rk_eq_fiberRank X F).symm

/-- The same, with the rank given. -/
theorem isFiniteLocallyFreeOfRank_of_rk_eq [IsIntegral X.left] (F : X.left.Modules)
    (hF : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) {r : ℕ} (h : rk X F = r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r := by
  subst h
  exact isFiniteLocallyFreeOfRank_rk F hF

end LocallyFree

section PicZero

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- `c₁(M) · H = (L · M)` for `M` invertible. -/
theorem degH_eq_β (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M] :
    degH X L M = β X hdim.le (cls L) (cls M) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have hβ := β_cls hdim.le L M
  rw [intersectionNumber_two_eq_eulerCharacteristic ℂ X.hom hdim.le] at hβ
  change _ = chi X (Scheme.Modules.tensorProductModule X.left L M) - chi X L - chi X M +
    chi X (SheafOfModules.unit X.left.ringCatSheaf) at hβ
  have hχ : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := chiStructureZero X hdim L hamp
  rw [hβ, hχ]
  unfold degH
  rw [(KernelsPicZero.invertible_basics (X := X) M).2.2]
  push_cast
  ring

/-- An invertible `M` with `c₁(M) · H = 0` lies in `Pic⁰(X)` (`NS(X) = ℤ[L]`). -/
theorem cls_mem_picZero_of_degH (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (M : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left M] (hd : degH X L M = 0) :
    cls M ∈ Faltings.picZero ℂ X := by
  obtain ⟨m, hm⟩ := hNS (cls M)
  have hpos := β_cls_pos hdim L L hamp hamp
  have h1 : β X hdim.le (cls L) (cls M) = m * β X hdim.le (cls L) (cls L) := by
    have e : cls M = m • cls L + (cls M - m • cls L) := by abel
    rw [e, β_add_right, β_zsmul_right, β_cls_picZero hdim L hamp hNS hm, add_zero]
  rw [← degH_eq_β hdim hamp M, hd] at h1
  have hm0 : m = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd h (ne_of_gt hpos)
  rw [hm0, zero_smul, sub_zero] at hm
  exact hm

/-- `j [L] ∈ Pic⁰(X)` only for `j = 0`: `(L · jL) = j (L · L)` and `(L · L) > 0`. -/
theorem eq_zero_of_zsmul_mem_picZero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (j : ℤ) (h : j • cls L ∈ Faltings.picZero ℂ X) : j = 0 := by
  have hpos := β_cls_pos hdim L L hamp hamp
  have h1 := β_cls_picZero hdim L hamp hNS h
  rw [β_zsmul_right] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact h
  · exact absurd h (ne_of_gt hpos)

/-- **`c₁(det F) · H = c₁(F) · H`** for `F` finite locally free of rank `r`
(`ChiEndCore.detCore` tested on `L`, with `χ(𝒪_X) = 0`). -/
theorem degH_exteriorPower (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (F : X.left.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F r] :
    degH X L (Scheme.Modules.exteriorPower F (r : ℤ)) = degH X L F := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨hLc, -, hL1⟩ := KernelsPicZero.invertible_basics (X := X) L
  have h := ChiEndCore.detCore X hdim F r L hLc
  unfold ChiEndCore.defect at h
  have hχ : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := chiStructureZero X hdim L hamp
  rw [hL1, hχ] at h
  have h1 := (KernelsPicZero.invertible_basics (X := X)
    (Scheme.Modules.exteriorPower F (r : ℤ))).2.2
  unfold degH
  rw [h1, ChiEnd.rk_of_rank F r]
  change chi X (tens X.left L _) - _ - _ = chi X (tens X.left L F) - _ - _
  rw [ChiEnd.chi_swap L, ChiEnd.chi_swap L F]
  change chi X (tens X.left F L) - _ - _ + _ =
    chi X (tens X.left (Scheme.Modules.exteriorPower F (r : ℤ)) L) - _ - _ + _ at h
  push_cast at h ⊢
  linarith

end PicZero

section Kernels

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(D1), an elementary modification of `E_{C,A}` along `C`.** Let
`0 → F → E → Q → 0` be exact, with `Q = i_* B` and `F` finite locally free with
`rk F = r = h⁰(A)` and `c₁(F) · H = 0`. Then `det F = ⋀ʳ F ≅ 𝒪_X`. Proof: by Tag 0B3T
(`exists_cls_exteriorPower_eq`) applied to `0 → F → E → Q → 0` and to the canonical sequence
`0 → 𝒪^m → E → Q → 0`, `[det E] = [det F] + k₁ [L] = [det 𝒪^m] + k₂ [L] = k₂ [L]` with
`k₁, k₂ ≤ 1`; and `c₁(det F) · H = c₁(F) · H = 0` (`degH_exteriorPower`) forces `k₁ = k₂`. -/
theorem nonempty_det_iso_unit (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    {F : X.left.Modules} (f : F ⟶ lmE _ s) (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    (w : f ≫ ψ = 0) (hS : (ShortComplex.mk f ψ w).ShortExact)
    (hFf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} F) (hrk : rk X F = h0 (curveOf X L t) D)
    (hdeg : degH X L F = 0) :
    Nonempty (Scheme.Modules.exteriorPower F (h0 (curveOf X L t) D : ℤ) ≅
      SheafOfModules.unit X.left.ringCatSheaf) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} F (h0 (curveOf X L t) D) :=
    isFiniteLocallyFreeOfRank_of_rk_eq _ hFf hrk
  -- `E` is finite locally free of rank `r`
  have hdual := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hdc : (lmDual _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hdual
  have hEf := isFiniteLocallyFree_lmE X hdim s hdc
  have hEc : (lmE _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hEf
  have hQc : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have hQ0 : rk X (pushedLineBundle L t (K - D)) = 0 := pushedRankZero_of L hdim t (K - D)
  have hFc : F.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hFf
  have hrE := rankAdditive X _ hS hFc hEc hQc
  change rk X (lmE _ s) = rk X F + rk X (pushedLineBundle L t (K - D)) at hrE
  have hrE' : rk X (lmE _ s) = h0 (curveOf X L t) D := by omega
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (lmE _ s) (h0 (curveOf X L t) D) :=
    isFiniteLocallyFreeOfRank_of_rk_eq _ hEf hrE'
  obtain ⟨k₁, -, h₁⟩ :=
    exists_cls_exteriorPower_eq hdim t (K - D) _ hS (h0 (curveOf X L t) D) (Iso.refl _)
  -- the canonical sequence
  obtain ⟨m, ι, q, w', hS', -⟩ :=
    KernelsChiZero.canonicalSequence hdim hamp n hh0 t D K s hKc hD hs
  have hTc : (trivialSheaf X.left m).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ X.hom _ m
  have hrE2 := rankAdditive X _ hS' hTc hEc hQc
  change rk X (lmE _ s) = rk X (trivialSheaf X.left m) + rk X (pushedLineBundle L t (K - D))
    at hrE2
  rw [ChiEnd.rk_of_rank (trivialSheaf X.left m) m] at hrE2
  have hm : m = h0 (curveOf X L t) D := by omega
  subst hm
  obtain ⟨k₂, -, h₂⟩ := exists_cls_exteriorPower_eq hdim t (K - D) _ hS'
    (h0 (curveOf X L t) D) (Iso.refl _)
  change cls (Scheme.Modules.exteriorPower (lmE _ s) _) =
    cls (Scheme.Modules.exteriorPower (trivialSheaf X.left _) _) + (k₂ : ℤ) • cls L at h₂
  change cls (Scheme.Modules.exteriorPower (lmE _ s) _) =
    cls (Scheme.Modules.exteriorPower F _) + (k₁ : ℤ) • cls L at h₁
  rw [cls_exteriorPower_trivialSheaf, zero_add] at h₂
  have hcls : cls (Scheme.Modules.exteriorPower F (h0 (curveOf X L t) D : ℤ)) =
      ((k₂ : ℤ) - k₁) • cls L := by
    rw [sub_smul, ← h₂, h₁]; abel
  -- `c₁(det F) · H = 0` pins `k₁ = k₂`
  have hd := degH_exteriorPower hdim hamp F (h0 (curveOf X L t) D)
  rw [hdeg, degH_eq_β hdim hamp, hcls, β_zsmul_right] at hd
  have hpos := β_cls_pos hdim L L hamp hamp
  have hk : ((k₂ : ℤ) - k₁) = 0 := by
    rcases mul_eq_zero.1 hd with h | h
    · exact h
    · exact absurd h (ne_of_gt hpos)
  rw [hk, zero_smul] at hcls
  exact nonempty_iso_of_cls_eq (hcls.trans cls_unit.symm)

/-- **(D1) for the kernels**: for `ψ : E → Q` nonzero with `K = ker ψ` finite locally free,
`det K = ⋀ʳ K ≅ 𝒪_X` (`r = h⁰(A)`). `ψ` is onto and `c₁(K) · H = 0` by
`KernelsChiZero.kernel_invariants`. -/
theorem nonempty_det_kernel_iso_unit (hdim : topologicalKrullDim X.left = 2)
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
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0)
    (hKf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel ψ)) :
    Nonempty (Scheme.Modules.exteriorPower (kernel ψ) (h0 (curveOf X L t) D : ℤ) ≅
      SheafOfModules.unit X.left.ringCatSheaf) := by
  obtain ⟨hepi, -, hrk, hdeg, -⟩ :=
    KernelsChiZero.kernel_invariants hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ
  exact nonempty_det_iso_unit hdim hamp n hh0 t D K hKc s hD hs (kernel.ι ψ) ψ
    (kernel.condition ψ) { exact := ShortComplex.exact_kernel ψ } hKf hrk hdeg

end Kernels

section Quotient

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(D2), first half: `F/P` is a line bundle of `Pic⁰`.** Let `F` be μ_H-semistable of rank `2`
with `c₁(F) · H = 0` and `χ(F) = 0`, and `k : P ↪ F` with `P ∈ Pic⁰(X)`. Then there is an exact
sequence `0 → P → F → M → 0` with `M` invertible and `M ∈ Pic⁰(X)`.

* `P` is saturated: its saturation `G ⊇ P` (`Bogo.saturation`) has `c₁(G) · H ≤ 0` by
  semistability, so `G/P` has rank `0` and `c₁ · H = 0`, hence is supported at points, and `𝟙_P`
  extends along `P ↪ G` (Hartogs, `KernelsPicZero.exists_extend_invertible`) to a retraction
  `G → P` whose kernel has rank `0` in the torsion-free `F`: `G = P`, so `T = F/P` is torsion free
  of rank `1`, with `c₁(T) · H = 0` and `χ(T) = 0`.
* `M = T^∨∨` is a line bundle (reflexive of rank `1` on a smooth surface), `T ↪ M` with cokernel
  supported at points (`Bogo.supp_cokernel_toDoubleDual_le_zero`), so `c₁(M) · H = 0`, `M ∈ Pic⁰`
  (`cls_mem_picZero_of_degH`), `χ(M) = 0`, hence the cokernel has `χ = 0` and vanishes. -/
theorem exists_shortExact_picZero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hrk : rk X F = 2)
    (hdeg : degH X L F = 0) (hchi : chi X F = 0) (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] (hp : cls P ∈ Faltings.picZero ℂ X)
    (k : P ⟶ F) [Mono k] :
    ∃ (M : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left M) (π : F ⟶ M)
      (w : k ≫ π = 0), (ShortComplex.mk k π w).ShortExact ∧ cls M ∈ Faltings.picZero ℂ X := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  obtain ⟨hFc, hFtf, -, hss⟩ := hF
  obtain ⟨hPc, hPtf, hP1⟩ := KernelsPicZero.invertible_basics (X := X) P
  have hdP := KernelsPicZero.degH_picZero hdim hamp hNS P hp
  have hχP := KLVanish.chi_picZero hdim L hamp P hp
  -- the saturation `G` of `P` in `F`
  obtain ⟨G, Q, ι, p, w, u, hS, hu, hGc, hQc, hQtf, hrkG, hdegG, hrkF⟩ :=
    Bogo.saturation L hdim hamp k hFc hPc
  have : Mono ι := hS.mono_f
  have hGd : degH X L G ≤ 0 := by
    have hslope := hss G ι ⟨inferInstance, hGc, by omega, by omega⟩
    unfold slope at hslope
    rw [hdeg, hrkG, hP1] at hslope
    have : (degH X L G : ℚ) ≤ 0 := by simpa using hslope
    exact_mod_cast this
  have : Mono u := by
    have : Mono (u ≫ ι) := by rw [hu]; infer_instance
    exact mono_of_mono u ι
  obtain ⟨hTc, hrT, hdT⟩ := Bogo.rk_deg_of_mono L u hPc hGc
  have hrT0 : rk X (cokernel u) = 0 := by omega
  have hdT0 : degH X L (cokernel u) = 0 := by omega
  have hsupp := topologicalKrullDim_supp_le_zero L hdim hamp hTc hrT0 hdT0
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent _ hTc
  obtain ⟨ψ, hψ⟩ := KernelsPicZero.exists_extend_invertible hGc u
    (fun x hx => two_le_ringKrullDim_of_mem hdim hcl hsupp hx) (𝟙 P)
  -- the retraction `ψ : G → P` is an isomorphism, so `u` is one
  have : IsSplitEpi ψ := IsSplitEpi.mk' ⟨u, hψ⟩
  have : Epi ψ := IsSplitEpi.epi ψ
  have hK : (kernel ψ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hGc hPc ψ
  have hSψ : (ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)).ShortExact :=
    { exact := ShortComplex.exact_kernel ψ }
  have hrK := rankAdditive X _ hSψ hK hGc hPc
  change rk X G = rk X (kernel ψ) + rk X P at hrK
  have hKz : IsZero (kernel ψ) :=
    isZero_of_mono_torsionFree X hFtf (kernel.ι ψ ≫ ι) hK (by omega)
  have : Mono ψ := Preadditive.mono_of_kernel_zero (hKz.eq_of_src _ _)
  have : IsIso ψ := isIso_of_mono_of_epi ψ
  have hu' : u = inv ψ := by rw [← cancel_mono ψ, hψ, IsIso.inv_hom_id]
  have : IsIso u := by rw [hu']; infer_instance
  -- `0 → P → F → Q → 0`
  have w₁ : k ≫ p = 0 := by rw [← hu, Category.assoc, w, comp_zero]
  have hS₁ : (ShortComplex.mk k p w₁).ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk ι p w)
      (ShortComplex.isoMk (asIso u).symm (Iso.refl _) (Iso.refl _)
        (by simp [← hu]) (by simp)) hS
  have hrQ : rk X Q = 1 := by omega
  have hdQ : degH X L Q = 0 := by
    have h := degH_add_of_shortExact L hS₁ hPc hFc hQc (by
      change rk X F = rk X P + rk X Q; omega)
    change degH X L F = degH X L P + degH X L Q at h
    omega
  have hχQ : chi X Q = 0 := by
    have h := chi_add_of_shortExact hS₁ hPc hFc hQc
    change chi X F = chi X P + chi X Q at h
    omega
  -- `M = Q^∨∨`
  have := hQc
  have hQv := Bogo.isCoherent_dualSheaf hdim Q hQc
  have hQvv := Bogo.isCoherent_dualSheaf hdim _ hQv
  have hη : Mono (toDoubleDual Q) := mono_toDoubleDual_of_isTorsionFree Q hQtf
  obtain ⟨hCc, hrC, hdC⟩ := Bogo.rk_deg_of_mono L (toDoubleDual Q) hQc hQvv
  have hrM : rk X (dualSheaf (dualSheaf Q)) = 1 := by
    rw [rk_dualSheaf_of_isCoherent _ hQv, rk_dualSheaf_of_isCoherent _ hQc, hrQ]
  have hrC0 : rk X (cokernel (toDoubleDual Q)) = 0 := by omega
  have hsC := Bogo.supp_cokernel_toDoubleDual_le_zero hdim Q hQc hQtf
  have hdC0 : degH X L (cokernel (toDoubleDual Q)) = 0 := degH_eq_zero_of_supp L hCc hrC0 hsC
  have hMf := isFiniteLocallyFree_dualSheaf X hdim _ hQv
  have hM1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (dualSheaf (dualSheaf Q)) 1 :=
    isFiniteLocallyFreeOfRank_of_rk_eq _ hMf hrM
  have hMinv : Stacks.Ample.IsInvertibleModule X.left (dualSheaf (dualSheaf Q)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      ((Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ _).2 hM1)
  have hpM := cls_mem_picZero_of_degH hdim hamp hNS (dualSheaf (dualSheaf Q)) (by omega)
  have hχM := KLVanish.chi_picZero hdim L hamp _ hpM
  -- the cokernel of `Q → Q^∨∨` vanishes
  have hSη : (ShortComplex.mk (toDoubleDual Q) (cokernel.π (toDoubleDual Q))
      (cokernel.condition _)).ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hχC := chi_add_of_shortExact hSη hQc hQvv hCc
  change chi X (dualSheaf (dualSheaf Q)) = chi X Q + chi X (cokernel (toDoubleDual Q)) at hχC
  have hCz := KernelsPicZero.isZero_of_rk_degH_chi hdim hamp hCc hrC0 hdC0 (by omega)
  have : Epi (toDoubleDual Q) := Preadditive.epi_of_isZero_cokernel _ hCz
  have : IsIso (toDoubleDual Q) := isIso_of_mono_of_epi _
  refine ⟨_, hMinv, p ≫ toDoubleDual Q, by rw [← Category.assoc, w₁, zero_comp], ?_, hpM⟩
  exact ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk k p w₁)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (toDoubleDual Q)) (by simp) (by simp)) hS₁

end Quotient

section Pencil

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `[P] + [M] = [⋀² F]` for `0 → P → F → M → 0` with `P`, `M` invertible
(Stacks 0B38, `Scheme.Modules.exteriorPowerTensorExteriorPowerIso`). -/
theorem cls_add_eq_of_shortExact {P F M : X.left.Modules}
    [Stacks.Ample.IsInvertibleModule X.left P] [Stacks.Ample.IsInvertibleModule X.left M]
    (k : P ⟶ F) (π : F ⟶ M) (w : k ≫ π = 0) (hS : (ShortComplex.mk k π w).ShortExact)
    {N : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left N]
    (e : Scheme.Modules.exteriorPower F ((1 + (0 + 1) : ℕ) : ℤ) ≅ N) :
    cls P + cls M = cls N := by
  have hP1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} P 1 := ofRank_one P
  have hM1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} M (0 + 1) := ofRank_one M
  let a : tens X.left P M ≅ tens X.left (Scheme.Modules.exteriorPower P ((1 : ℕ) : ℤ))
      (Scheme.Modules.exteriorPower M ((0 + 1 : ℕ) : ℤ)) :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso
        (Scheme.Modules.exteriorPowerOneIsoSelf P).symm).app M ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso
        (Scheme.Modules.exteriorPowerOneIsoSelf M).symm
  let b := a ≪≫ Scheme.Modules.exteriorPowerTensorExteriorPowerIso k π w hS 1 0 ≪≫ e
  rw [← cls_tens, cls_congr b]

/-- **(D2) The kernel of a pencil map is an extension of `P⁻¹` by `P`.** For a base-point-free
pencil `A` (`h⁰(A) = 2`), a nonzero `ψ : E → i_* B` and a nonzero `u : P → ker ψ` with
`P ∈ Pic⁰(X)`, the sequence `0 → P → ker ψ → P⁻¹ → 0` is exact (for some `ker ψ → P⁻¹`).
`ker ψ / P` is a line bundle `M ∈ Pic⁰` (`exists_shortExact_picZero`), so `ker ψ` is locally free
(`isFiniteLocallyFree_middle`), `det ker ψ ≅ 𝒪_X` (`nonempty_det_kernel_iso_unit`) and
`[P] + [M] = [det ker ψ] = 0` (`cls_add_eq_of_shortExact`). -/
theorem exists_shortExact_invL (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (u : P ⟶ kernel ψ) (hu : u ≠ 0) :
    ∃ (π : kernel ψ ⟶ @invL X P inferInstance) (w : u ≫ π = 0),
      (ShortComplex.mk u π w).ShortExact := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨-, hss, hrk, hdeg, hchi⟩ :=
    KernelsChiZero.kernel_invariants hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ
  obtain ⟨hPc, hPtf, hP1⟩ := KernelsPicZero.invertible_basics (X := X) P
  have hm : Mono u := KernelsPicZero.mono_of_ne_zero_of_rk_one hPc hPtf hP1 hss.1 hss.2.1 u hu
  obtain ⟨M, hMinv, π, w, hS, hpM⟩ :=
    exists_shortExact_picZero hdim hamp hNS hss (hrk.trans h2) hdeg hchi P hp u
  -- `ker ψ` is locally free
  have lf : ∀ (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N],
      SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} N := fun N _ =>
    have := ofRank_one N
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} N 1
  have hKf := isFiniteLocallyFree_middle hS (lf P) (lf M)
  obtain ⟨e⟩ := nonempty_det_kernel_iso_unit hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ hKf
  let e' : Scheme.Modules.exteriorPower (kernel ψ) ((1 + (0 + 1) : ℕ) : ℤ) ≅
      SheafOfModules.unit X.left.ringCatSheaf :=
    eqToIso (congrArg (fun m : ℕ => Scheme.Modules.exteriorPower (kernel ψ) (m : ℤ))
      h2.symm) ≪≫ e
  have hc := cls_add_eq_of_shortExact u π w hS e'
  rw [cls_unit] at hc
  have := isInvertibleModule_invL P
  obtain ⟨f⟩ : Nonempty (M ≅ invL X P) :=
    nonempty_iso_of_cls_eq (by rw [cls_invL]; exact eq_neg_of_add_eq_zero_right hc)
  refine ⟨π ≫ f.hom, by rw [← Category.assoc, w, zero_comp], ?_⟩
  exact ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk u π w)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) f (by simp) (by simp)) hS

/-- **(D3) Two classes of `Pic⁰` in a kernel of the pencil are opposite.** Under the hypotheses of
`exists_shortExact_invL`, if moreover `P' ∈ Pic⁰(X)` with `[P'] ≠ [P]` maps nontrivially to
`ker ψ`, then `[P'] = -[P]`: the composite `P' → ker ψ → P⁻¹` is nonzero (otherwise `P' → ker ψ`
would factor through `P`, and `Hom(P', P) = 0`), so `[P'] = [P⁻¹]`
(`KernelsPicZero.hom_eq_zero_of_cls_ne`). -/
theorem cls_eq_neg_of_kernel (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0)
    (P P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    [Stacks.Ample.IsInvertibleModule X.left P']
    (hp : cls P ∈ Faltings.picZero ℂ X) (hp' : cls P' ∈ Faltings.picZero ℂ X)
    (hne : cls P' ≠ cls P) (u : P ⟶ kernel ψ) (u' : P' ⟶ kernel ψ) (hu : u ≠ 0) (hu' : u' ≠ 0) :
    cls P' = -cls P := by
  obtain ⟨π, w, hS⟩ :=
    exists_shortExact_invL hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 ψ hψ P hp u hu
  have := isInvertibleModule_invL P
  have hpi : cls (invL X P) ∈ Faltings.picZero ℂ X := by rw [cls_invL]; exact neg_mem hp
  rw [← cls_invL]
  by_contra hc
  apply hu'
  have : Mono u := hS.mono_f
  have h0 := KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS P' (invL X P) hp' hpi hc (u' ≫ π)
  have hl := hS.exact.lift_f u' h0
  have hz := KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS P' P hp' hp hne
    (hS.exact.lift u' h0)
  rw [← hl]
  change hS.exact.lift u' h0 ≫ u = 0
  rw [hz, zero_comp]

/-- **(D2) for `ker(φ - l q)`**: for `φ` not a multiple of `q`, every `l`, and a nonzero
`u : P → ker(φ - l q)` with `P ∈ Pic⁰(X)`, `0 → P → ker(φ - l q) → P⁻¹ → 0` is exact. -/
theorem exists_shortExact_invL_of_pencil (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (u : P ⟶ kernel (φ - l • q)) (hu : u ≠ 0) :
    ∃ (π : kernel (φ - l • q) ⟶ @invL X P inferInstance) (w : u ≫ π = 0),
      (ShortComplex.mk u π w).ShortExact :=
  exists_shortExact_invL hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 (φ - l • q)
    (fun h => hφ l (sub_eq_zero.1 h)) P hp u hu

/-- **(D3) for `ker(φ - l q)`**: two classes `P ≠ P'` of `Pic⁰(X)` mapping nontrivially to
`ker(φ - l q)` satisfy `[P'] = -[P]`. -/
theorem cls_eq_neg_of_pencil (hdim : topologicalKrullDim X.left = 2)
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
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (P P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    [Stacks.Ample.IsInvertibleModule X.left P']
    (hp : cls P ∈ Faltings.picZero ℂ X) (hp' : cls P' ∈ Faltings.picZero ℂ X)
    (hne : cls P' ≠ cls P) (u : P ⟶ kernel (φ - l • q)) (u' : P' ⟶ kernel (φ - l • q))
    (hu : u ≠ 0) (hu' : u' ≠ 0) :
    cls P' = -cls P :=
  cls_eq_neg_of_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 (φ - l • q)
    (fun h => hφ l (sub_eq_zero.1 h)) P P' hp hp' hne u u' hu hu'

end Pencil

end KernelsDet
end AbelianPetri
