/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.PencilEnd
import AbelianPetri.Spectral.SpectralLineBasic
import AbelianPetri.Spectral.PicAffineLine

/-!
# C4: the polynomial `f` of a normal form of the kernel family is not a square

Plan J v2, lemma C4, on the chart `l`. Let `F = ker Ψ` on `X × 𝔸¹` be the kernel family of a
Lazarsfeld–Mukai pencil (`h⁰(A) = 2`) and `(1, Y₀)`, `Y₀² = f`, a normal form of `End(F)`
(`PencilEnd.hasNormalForm_lmE`).

## What is proved

* `exists_surjective_ker_eq_range` (algebra): if `M` has a basis `(v, Y v)` with `Y² = h²` and
  `N = Y - h`, the functional `(r, s) ↦ r + h s` is onto with kernel the image of `N`.
* `nonempty_stalk_cokernel`, `isInvertibleModule_cokernel`: on a locally Noetherian scheme, if
  `Y : F ⟶ F` (`F` coherent) is cyclic for `h²` at every point (`SpectralLine.IsCyclicAt`), the
  cokernel of `N = Y - h` has stalks `𝒪_z` and is an invertible module.
* `degH_eq_zero_of_sub_of_quot`: an invertible sheaf `M` on the abelian surface with a nonzero map
  `M → K` and an epimorphism `K → M`, `K` μ_H-semistable of rank `2` with `c₁(K) · H = 0`, has
  `c₁(M) · H = 0`.
* `not_isSquare_lmE`: **`¬ IsSquare f`**, under the hypotheses of `PencilEnd.hasNormalForm_lmE`
  and the one interface hypothesis `hcyc`: `Y₀` is cyclic for `f` at every point of `X × 𝔸¹`.

The proof of `not_isSquare_lmE`. If `f = h²`, put `N = Y₀ - h`, `N' = Y₀ + h`, so `N ≫ N' = 0`;
`𝒬 = coker N` is invertible, and `N'` factors as `F ↠ 𝒬 → F`. By S1′
(`PicAffineLine.Abelian.nonempty_iso_fibreSection`) the restrictions of `𝒬` to the fibres
`X × {l}` are all isomorphic to one invertible `M` on `X`. The restriction of `𝒬 → F` to
`X × {l}` is a map `M → ker(φ - l q)`, nonzero for **every** `l` (otherwise `Y₀ + h` is
divisible by `T - l`, which `PencilEnd.basis_one_sub_ne_smul` excludes); the restriction of
`F ↠ 𝒬` is an epimorphism `ker(φ - l q) ↠ M`. So `c₁(M) · H = 0`, `M ∈ Pic⁰(X)`. If `M` is
trivial this contradicts `Hom(𝒪_X, ker(φ - l q)) = 0` (`hom_unit_kernel_eq_zero`); if not, it
contradicts `finite_eigen_of_shortExact`: a nontrivial class of `Pic⁰` maps nontrivially to
`ker(φ - l q)` for finitely many `l` only.

This differs from the plan in its last steps: the split fibres `P ⊕ P⁻¹` are not used, the
subsheaf `M → ker(φ - l q)` comes from the factorisation of `N'` through `coker N`, and the only
exactness of `s_l^*` used is that it preserves epimorphisms.

## What is NOT proved here

* The hypothesis `hcyc` (lemma C5 (c): `F_z` has a basis `(v, Y₀ v)` at every point `z`) is an
  argument of `not_isSquare_lmE`; it is not proved in this file.
* Nothing is said on the chart at infinity (the statement for `f₁ = f.reflect (2m)` follows from
  the one for `f` only with the comparison of `PencilEnd.exists_normalForms_lmE`), nor about the
  integrality of the spectral curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open AbelianPetri.PencilFamily Stacks.RegularSequence

namespace AbelianPetri.Spectral.NotSquare

open PencilEndRestrict PencilEndFibre PencilEnd SpectralLine

section Algebra

/-- In a basis `(v, Y v)` with `Y² = h²`, the cokernel of `Y - h` is free of rank one: the
functional `(r, s) ↦ r + h s` is onto with kernel the image of `Y - h`. -/
theorem exists_surjective_ker_eq_range {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Φ : (R × R) ≃ₗ[R] M) (Y N : M →ₗ[R] M) (h : R)
    (hY : ∀ x : R × R, Y (Φ x) = Φ (h * h * x.2, x.1)) (hN : ∀ m : M, N m + h • m = Y m) :
    ∃ ρ : M →ₗ[R] R, Function.Surjective ρ ∧ LinearMap.ker ρ = LinearMap.range N := by
  have hN' : ∀ x : R × R, N (Φ x) = Φ (h * h * x.2 - h * x.1, x.1 - h * x.2) := fun x => by
    rw [eq_sub_of_add_eq (hN (Φ x)), hY, ← map_smul, ← map_sub]
    rfl
  refine ⟨(LinearMap.coprod LinearMap.id (h • LinearMap.id)) ∘ₗ Φ.symm.toLinearMap,
    fun r => ⟨Φ (r, 0), by simp⟩, ?_⟩
  ext m
  obtain ⟨⟨r, s⟩, rfl⟩ := Φ.surjective m
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply, LinearMap.coprod_apply, LinearMap.id_coe, id_eq,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.mem_range]
  constructor
  · intro hrs
    refine ⟨Φ (s, 0), ?_⟩
    rw [hN']
    congr 1
    ext
    · simp only [mul_zero, zero_sub]; linear_combination -hrs
    · simp
  · rintro ⟨y, hy⟩
    obtain ⟨⟨r', s'⟩, rfl⟩ := Φ.surjective y
    rw [hN'] at hy
    have h1 := Φ.injective hy
    simp only [Prod.mk.injEq] at h1
    rw [← h1.1, ← h1.2]
    ring

end Algebra

section Stalk

variable {W : Scheme.{0}}

/-- **The cokernel of `Y - h` has stalk `𝒪_z`** at a point where `Y` is cyclic for `h²`. -/
theorem nonempty_stalk_cokernel {F : W.Modules} (Y N : F ⟶ F) (h : Γ(W, ⊤))
    (hN : N + (globalSmulCenter W h).app F = Y) (z : W) (hc : IsCyclicAt Y (h * h) z) :
    Nonempty (modStalk (cokernel N) z ≃ₗ[ringStalk W.sheaf z] ringStalk W.sheaf z) := by
  obtain ⟨Φ, hΦ⟩ := hc
  obtain ⟨ρ, hρ, hker⟩ := exists_surjective_ker_eq_range Φ (stalkHom Y z) (stalkHom N z)
    ((TopCat.Presheaf.germ W.sheaf.obj ⊤ z trivial).hom h)
    (fun x => (hΦ x).trans
      (congrArg (fun a => Φ (a * x.2, x.1)) (map_mul _ h h))) (fun m => by
      rw [← stalkHom_globalSmulCenter, ← LinearMap.add_apply,
        ← AbelianPetri.Spectral.stalkHom_add, hN])
  have hπ : Function.Surjective (stalkHom (cokernel.π N) z) :=
    surjective_stalkHom _ inferInstance z
  have hk : LinearMap.ker (stalkHom (cokernel.π N) z) = LinearMap.ker ρ := by
    rw [hker]
    ext m
    constructor
    · intro hm
      obtain ⟨a, ha⟩ := exists_stalkHom_eq_of_exact N (cokernel.π N) (cokernel.condition N)
        (ShortComplex.exact_cokernel N) z m hm
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← stalkHom_comp, cokernel.condition,
        stalkHom_zero]
      rfl
  exact ⟨((stalkHom (cokernel.π N) z).quotKerEquivOfSurjective hπ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (ρ.quotKerEquivOfSurjective hρ))⟩

/-- **The cokernel of `Y - h` is invertible** when `Y` is cyclic for `h²` at every point. -/
theorem isInvertibleModule_cokernel [IsLocallyNoetherian W] {F : W.Modules} (hF : F.IsCoherent)
    (Y N : F ⟶ F) (h : Γ(W, ⊤)) (hN : N + (globalSmulCenter W h).app F = Y)
    (hc : ∀ z : W, IsCyclicAt Y (h * h) z) : Stacks.Ample.IsInvertibleModule W (cokernel N) :=
  isInvertibleModule_of_forall_stalk_linearEquiv' _
    (@SheafOfModules.cokernel_isCoherent _ _ _ _ _ hF hF N)
    fun z => nonempty_stalk_cokernel Y N h hN z (hc z)

end Stalk

section Degree

open Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **An invertible sheaf that is both a subsheaf and a quotient of a μ_H-semistable sheaf of
rank `2` with `c₁ · H = 0` has `c₁ · H = 0`.** -/
theorem degH_eq_zero_of_sub_of_quot {F M : X.left.Modules}
    [Stacks.Ample.IsInvertibleModule X.left M] (hF : IsMuSemistable X L F) (hrk : rk X F = 2)
    (hdeg : degH X L F = 0) (u : M ⟶ F) (hu : u ≠ 0) (p : F ⟶ M) [Epi p] :
    degH X L M = 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨hFc, hFtf, -, hss⟩ := hF
  obtain ⟨hMc, hMtf, hM1⟩ := KernelsPicZero.invertible_basics (X := X) M
  have hmono := KernelsPicZero.mono_of_ne_zero_of_rk_one hMc hMtf hM1 hFc hFtf u hu
  have h1 : degH X L M ≤ 0 := by
    have hslope := hss M u ⟨hmono, hMc, by omega, by omega⟩
    unfold slope at hslope
    rw [hdeg, hM1] at hslope
    have : (degH X L M : ℚ) ≤ 0 := by simpa using hslope
    exact_mod_cast this
  have hGc : (kernel p).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hFc hMc p
  let S : ShortComplex X.left.Modules := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p }
  have hr := rankAdditive X S hS hGc hFc hMc
  change rk X F = rk X (kernel p) + rk X M at hr
  have hG1 : rk X (kernel p) = 1 := by omega
  have h2 : degH X L (kernel p) ≤ 0 := by
    have hslope := hss (kernel p) (kernel.ι p) ⟨inferInstance, hGc, by omega, by omega⟩
    unfold slope at hslope
    rw [hdeg, hG1] at hslope
    have : (degH X L (kernel p) : ℚ) ≤ 0 := by simpa using hslope
    exact_mod_cast this
  have hd := degH_add_of_shortExact L hS hGc hFc hMc hr
  change degH X L F = degH X L (kernel p) + degH X L M at hd
  omega

end Degree

section LM

open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction PencilChart
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **C4: `f` is not a square.** In every normal form `(1, Y₀)`, `Y₀² = f`, of the chart `l` of
the Lazarsfeld–Mukai pencil, the polynomial `f` is not a square, provided `Y₀` is cyclic for `f`
at every point of `X × 𝔸¹` (`hcyc`, lemma C5 (c)). -/
theorem not_isSquare_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (h2 : h0 (curveOf X L t) D = 2)
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (hdeg : divDeg D = n) (hg : IsSmoothCurveOfGenus X L t (n + 1))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (hcyc : ∀ z : fam X, IsCyclicAt (endLin (R := Polynomial ℂ) _ (b₀ 1)) (polyFn X f) z) :
    ¬ IsSquare f := by
  rintro ⟨h, rfl⟩
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  obtain ⟨hEq, hQq, hQt, hepi, -⟩ :=
    hypotheses_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have hFl : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel (pencilFamily φ q)) :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ _
      (hM := (pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ).1)
  have hFc : (kernel (pencilFamily φ q)).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ _ _ hFl
  generalize hY : endLin (R := Polynomial ℂ) _ (b₀ 1) = Y at hcyc
  have hYY : Y ≫ Y = (h * h) • 𝟙 _ := by
    rw [← hY, ← endLin_mul, hf, map_smul, endLin_one]
  have hsm : h • 𝟙 (kernel (pencilFamily φ q)) =
      (globalSmulCenter (fam X) (polyFn X h)).app _ :=
    (smul_eq_comp_globalSmulCenter (famA X) h (𝟙 _)).trans (Category.id_comp _)
  obtain ⟨N, N', hN, hN', hNN⟩ : ∃ N N' : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q),
      N + h • 𝟙 _ = Y ∧ N' = Y + h • 𝟙 _ ∧ N ≫ N' = 0 := by
    refine ⟨Y - h • 𝟙 _, Y + h • 𝟙 _, sub_add_cancel _ _, rfl, ?_⟩
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hYY, mul_smul, smul_sub]
    abel
  have hpoly : polyFn X (h * h) = polyFn X h * polyFn X h := by
    simp only [polyFn, map_mul]
  have hQi : Stacks.Ample.IsInvertibleModule (fam X) (cokernel N) :=
    isInvertibleModule_cokernel hFc Y N (polyFn X h) (hsm ▸ hN) (fun z => hpoly ▸ hcyc z)
  have hQs : Stacks.SheafOfModules.IsInvertible (fam X).presheaf (fam X).ringCatIsSheaf
      (cokernel N) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hQi
  have hMi : ∀ l : ℂ, Stacks.Ample.IsInvertibleModule X.left
      ((Scheme.Modules.pullback (fibreSection X l)).obj (cokernel N)) := fun l =>
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      (PicAffineLine.isInvertible_pullback_fibreSection X _ hQs l)
  have := hMi 0
  -- the two maps between the restriction of the cokernel and the kernel of the pencil
  have hι : ∀ l : ℂ, (Scheme.Modules.pullback (fibreSection X l)).map
      (cokernel.desc N N' hNN) ≠ 0 := by
    intro l h0
    have h1 : (Scheme.Modules.pullback (fibreSection X l)).map N' = 0 := by
      have h2 := (Scheme.Modules.pullback (fibreSection X l)).congr_map
        (cokernel.π_desc N N' hNN)
      exact h2.symm.trans (((Scheme.Modules.pullback (fibreSection X l)).map_comp _ _).trans
        ((congrArg (_ ≫ ·) h0).trans comp_zero))
    obtain ⟨Y', hY'⟩ := exists_eq_comp_of_pullback_map_eq_zero l hFl _ h1
    refine basis_one_sub_ne_smul b₀ h₀ (Polynomial.not_isUnit_X_sub_C l) (-h) (End.of Y') ?_
    apply (endLin (R := Polynomial ℂ) _).injective
    rw [neg_smul, sub_neg_eq_add, map_add, map_smul, map_smul, endLin_one, hY, ← hN', hY']
    exact (smul_eq_comp_globalSmulCenter (famA X) _ Y').symm
  have he := fun l : ℂ => PicAffineLine.Abelian.nonempty_iso_fibreSection X _ hQs 0 l
  have hk : ∀ l : ℂ, IsMuSemistable X L (kernel (φ - l • q)) ∧
      rk X (kernel (φ - l • q)) = 2 ∧ degH X L (kernel (φ - l • q)) = 0 := fun l => by
    have hl := KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ 1
      (-l) (Or.inl one_ne_zero)
    rw [one_smul, neg_smul, ← sub_eq_add_neg] at hl
    exact ⟨hl.2.1, hl.2.2.1.trans h2, hl.2.2.2.1⟩
  let u : ∀ l : ℂ, (Scheme.Modules.pullback (fibreSection X 0)).obj (cokernel N) ⟶
      kernel (φ - l • q) := fun l => (he l).some.hom ≫
    (Scheme.Modules.pullback (fibreSection X l)).map
      (cokernel.desc N N' hNN) ≫ (kerFibreIso hQt φ q hepi l).hom
  have hu : ∀ l : ℂ, u l ≠ 0 := fun l h0 => hι l (by
    have h1 := (Iso.cancel_iso_hom_left (he l).some _ _).1 (h0.trans comp_zero.symm)
    exact (Iso.cancel_iso_hom_right _ _ (kerFibreIso hQt φ q hepi l)).1 (h1.trans zero_comp.symm))
  let p : kernel (φ - (0 : ℂ) • q) ⟶
      (Scheme.Modules.pullback (fibreSection X 0)).obj (cokernel N) :=
    (kerFibreIso hQt φ q hepi 0).inv ≫
      (Scheme.Modules.pullback (fibreSection X 0)).map (cokernel.π N)
  have : Epi p := epi_comp _ _
  have hM0 := degH_eq_zero_of_sub_of_quot (hk 0).1 (hk 0).2.1 (hk 0).2.2 (u 0) (hu 0) p
  have hp := KernelsDet.cls_mem_picZero_of_degH hdim hamp hNS _ hM0
  by_cases hne : cls ((Scheme.Modules.pullback (fibreSection X 0)).obj
      (cokernel N)) = 0
  · obtain ⟨e0⟩ := KernelsDet.nonempty_iso_of_cls_eq (hne.trans KernelsDet.cls_unit.symm)
    have hinf : (KL.phi X L '' DegreeGMinusOne.dualCurve X L t D K).Infinite :=
      DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS t hg D K hKc hD h2 hdeg
    have h0 := hom_unit_kernel_eq_zero hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 hinf j q w hS
      hq φ hφ hdeg hg 0 (e0.inv ≫ u 0)
    exact hu 0 ((e0.hom_inv_id_assoc (u 0)).symm.trans
      ((congrArg (e0.hom ≫ ·) h0).trans comp_zero))
  · have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
    have hall : (Set.univ : Set ℂ) ⊆ {l : ℂ | ∃ v : (Scheme.Modules.pullback
        (fibreSection X 0)).obj (cokernel N) ⟶ kernel (φ - l • q), v ≠ 0} :=
      fun l _ => ⟨u l, hu l⟩
    exact (Set.infinite_univ (α := ℂ)).mono hall
      (finite_eigen_of_shortExact hdim hamp hNS _ hp hne j q w hS hE φ).1

end LM

end AbelianPetri.Spectral.NotSquare
