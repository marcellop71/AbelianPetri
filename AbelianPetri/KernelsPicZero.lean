/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelsEigen
import AbelianPetri.MinimalExtension
import AbelianPetri.StableSimple
import AbelianPetri.TorsionDegree
import AbelianPetri.FlatInTrivialProof

/-!
# Line bundles of `Pic⁰` in the kernels: the dual curve pointwise, and at most two per kernel

The third step of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`,
section "A second proof for pencils, by kernels"), after `KernelsChiZero.lean` and
`KernelsEigen.lean`. Notation as there: `E = E_{C,A}`, `Q = i_* B` with `B = A^∨ ⊗ K_C`,
`q : E → Q` the canonical map with kernel `𝒪_X^m`, `P ∈ Pic⁰(X)`.

## Proved here

* `linearOverBase_eq_modulesLinear`: the two `ℂ`-linear structures on `X.left.Modules` in use,
  `Scheme.Modules.linearOverBase X.hom` (`HomCountProof.h0TwistLinearEquiv`,
  `PencilChiZero.homTwist_eq_finrank_hom`) and `AlgebraicGeometry.modulesLinear ℂ X`
  (`KernelsChiZero`, `KernelsEigen`), are **equal**; `finrank_hom_linearOverBase` for Hom sets.
* **The dual curve `D_B`, pointwise.** `finrank_hom_eq_h0`: for `P ∈ Pic⁰(X)` nontrivial,
  `dim Hom(P, E) = h⁰(C, B ⊗ (P|_C)^∨)`; `exists_hom_ne_zero_iff`: `Hom(P, E) ≠ 0` if and only if
  `h⁰(C, B ⊗ (P|_C)^∨) ≠ 0`; `existsUnique_eigen_of_h0_eq_one`: if `h⁰(C, B ⊗ (P|_C)^∨) = 1`,
  for every `φ : E → Q` there is exactly one `l = λ(P)` such that `φ - l q` kills `Hom(P, E)`,
  and then `P ↪ ker(φ - l q)` (an injective map).
* **At most two line bundles of `Pic⁰` in a kernel.** Let `F` be μ_H-semistable of rank `2` with
  `c₁(F) · H = 0`, and `P₁, P₂ ∈ Pic⁰(X)` with `[P₁] ≠ [P₂]` and nonzero `uᵢ : Pᵢ → F`.
  `mono_biprod_desc`: `(u₁, u₂) : P₁ ⊕ P₂ → F` is injective (if not, its image `I` has rank `1`
  and `c₁(I) · H = 0`, `P₁ ⊆ I` with a cokernel supported at points, and `P₂ ∩ P₁ ⊆ P₂` extends by
  Hartogs to a nonzero `P₂ → P₁`, which does not exist: `hom_eq_zero_of_cls_ne`).
  `isIso_biprod_desc`: if moreover `χ(F) = 0`, then `F ≅ P₁ ⊕ P₂` (the cokernel has rank `0`,
  `c₁ · H = 0`, so it is supported at points, and `χ = h⁰ = 0`). `cls_eq_or_eq_of_hom_ne_zero`:
  a third `P₃ ∈ Pic⁰(X)` with a nonzero map to `F` has the class of `P₁` or of `P₂`.
  `cls_eq_or_eq_of_kernel`, `cls_eq_or_eq_of_pencil`: for a pencil (`h⁰(A) = 2`) and every `l`,
  the classes `P ∈ Pic⁰(X)` with a nonzero map `P → ker(φ - l q)` are at most two; so the fibres
  of `λ` have at most two points.
* Tools: `exists_extend_invertible` (Hartogs for maps into an invertible sheaf, Stacks 0E9I),
  `mono_of_ne_zero_of_rk_one`, `degH_picZero` (`c₁(P) · H = 0`), `biprod_invariants`,
  `isZero_of_rk_degH_chi` (rank `0`, `c₁ · H = 0`, `χ = 0` ⇒ zero),
  `mono_comp_cokernel_of_cls_ne`.

Nothing here uses `deg A = g - 1`; the bound "at most two" uses `h⁰(A) = 2`.

## Not proved here

* That `λ` is a morphism `D_B ∖ {0} → 𝔸¹` (or constructible): `λ(P)` is still defined pointwise,
  where `h⁰(C, B ⊗ (P|_C)^∨) = 1` (see `KernelsEigen.lean`, "Not proved here").
* That `ker(φ - l q)` contains some `P ∈ Pic⁰(X)` for every `l`, and the conclusion `φ ∈ ℂ q`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Zeta

namespace AbelianPetri
namespace KernelsPicZero

open Stacks.AlgebraicGeometry.ReflexiveModules

section LinearStructures

/-- **The two `R`-linear structures on `O_X`-modules agree**: `Scheme.Modules.linearOverBase`
(multiplication by the restriction of the image of `r` in `Γ(X, ⊤)`) and
`AlgebraicGeometry.modulesLinear` (multiplication by the image of `r` in `Γ(X, U)`). -/
theorem linearOverBase_eq_modulesLinear {R : Type} [CommRing R] (X : Over (Spec (.of R))) :
    Scheme.Modules.linearOverBase X.hom = modulesLinear R X := by
  unfold Scheme.Modules.linearOverBase Scheme.linearOfRingHom
    Stacks.SheafOfModules.linearOfTerminalSection modulesLinear
  congr 1
  ext r M U x
  change X.left.ringCatSheaf.obj.map (isTerminalTop.from U.unop).op
      (Stacks.LocalCohomology.baseScalars R X.hom r) • x = baseRingToSections R X U r • x
  congr 1
  simp only [baseRingToSections, Stacks.LocalCohomology.baseScalars, Scheme.Hom.appLE]
  change (X.left.presheaf.map (isTerminalTop.from U.unop).op).hom
      ((X.left.presheaf.map _).hom ((X.hom.app ⊤).hom (((Scheme.ΓSpecIso (.of R)).inv).hom r))) =
    (X.left.presheaf.map U.unop.leTop.op).hom
      ((X.hom.appTop).hom (((Scheme.ΓSpecIso (.of R)).inv).hom r))
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The dimension of a Hom set is the same for `Scheme.Modules.linearOverBase` and
`AlgebraicGeometry.modulesLinear`. -/
theorem finrank_hom_linearOverBase {R : Type} [Field R] (X : Over (Spec (.of R)))
    (A B : X.left.Modules) :
    @Module.finrank R (A ⟶ B) _ _
        (@Linear.homModule R _ _ _ _ (Scheme.Modules.linearOverBase X.hom) A B) =
      @Module.finrank R (A ⟶ B) _ _ (@Linear.homModule R _ _ _ _ (modulesLinear R X) A B) := by
  rw [linearOverBase_eq_modulesLinear]

end LinearStructures


/-- Extension along `i` through an adjunction: `F.map i` invertible and the unit invertible at the
target `M` of `φ`. -/
theorem exists_comp_eq_of_adjunction' {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {I A M : C} (i : I ⟶ A) [IsIso (F.map i)]
    [IsIso (adj.unit.app M)] (φ : I ⟶ M) : ∃ ψ : A ⟶ M, i ≫ ψ = φ := by
  refine ⟨adj.unit.app A ≫ G.map (inv (F.map i) ≫ F.map φ) ≫ inv (adj.unit.app M), ?_⟩
  rw [← cancel_mono (adj.unit.app M)]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  calc i ≫ adj.unit.app A ≫ G.map (inv (F.map i) ≫ F.map φ)
      = adj.unit.app I ≫ G.map (F.map i) ≫ G.map (inv (F.map i) ≫ F.map φ) := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        exact adj.unit.naturality i
    _ = adj.unit.app I ≫ G.map (F.map φ) := by rw [← G.map_comp, IsIso.hom_inv_id_assoc]
    _ = φ ≫ adj.unit.app M := adj.unit_naturality φ

/-- **Hartogs for maps into an invertible sheaf** (Stacks 0E9I): on a normal locally Noetherian
scheme, if `i : I → A` is mono with `A` coherent and its cokernel is supported at points of
codimension `≥ 2`, every `I → M` with `M` invertible extends along `i`. The case `A = M = 𝒪` is
`exists_extend_of_codim_two`. -/
theorem exists_extend_invertible {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    {I A M : Y.Modules} (hA : A.IsCoherent) (i : I ⟶ A) [Mono i]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (h2 : ∀ x ∈ SheafOfModules.supp (cokernel i),
      (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x))
    (φ : I ⟶ M) : ∃ ψ : A ⟶ M, i ≫ ψ = φ := by
  have hft : A.IsFiniteType :=
    (@Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _ A hA).2
  have hcl := Scheme.Modules.isClosed_supp_cokernel i hft
  let U : Y.Opens := ⟨(SheafOfModules.supp (cokernel i))ᶜ, hcl.isOpen_compl⟩
  have hMc : M.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Y M
  have hunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app M) := by
    refine AlgebraicGeometry.isIso_unit_restrict_pushforward_of_depth_ge_two Y M U ?_
    intro x hx
    have hx' : x ∈ SheafOfModules.supp (cokernel i) := by
      by_contra h; exact hx h
    intro Mx
    obtain ⟨e⟩ := Stacks.InvertibleStalk.nonempty_linearEquiv_stalk M x
    have key := AlgebraicGeometry.VectorBundleCodimensionOne.two_le_depth_stalk_of_isNormal x
      (by have := h2 x hx'; exact_mod_cast this)
    rwa [← Module.depth_eq_depth_of_linearEquiv _ e] at key
  have hres := isIso_restrict_of_notMem_supp i U (fun x hx => hx)
  have hpb : IsIso ((Scheme.Modules.pullback U.ι).map i) := by
    have hn := (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.naturality i
    have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map i ≫
        (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app _) := inferInstance
    rw [hn] at this
    exact IsIso.of_isIso_comp_left ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app _) _
  exact exists_comp_eq_of_adjunction' (Scheme.Modules.pullbackPushforwardAdjunction U.ι) i φ

section Basic

variable {X : Over (Spec (.of ℂ))}

/-- An invertible sheaf is coherent, torsion free, of rank `1`. -/
theorem invertible_basics [IsIntegral X.left] [IsLocallyNoetherian X.left] (P : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P] :
    P.IsCoherent ∧ IsTorsionFree P ∧ rk X P = 1 := by
  have hPag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 P := inferInstance
  have hPst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).2 hPag
  have hP1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} P 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left P).1 hPst
  have hPf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} P :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} P 1
  exact ⟨Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P,
    isTorsionFree_of_isReflexive _ (isReflexive_of_isFiniteLocallyFree P), ChiEnd.rk_of_rank P 1⟩

/-- **A nonzero map from a torsion-free sheaf of rank `1` to a torsion-free sheaf is injective**:
its image has rank `1` (a rank-`0` subsheaf of a torsion-free sheaf is `0`), so its kernel has
rank `0`. -/
theorem mono_of_ne_zero_of_rk_one [IsIntegral X.left] [IsLocallyNoetherian X.left]
    {P F : X.left.Modules} (hPc : P.IsCoherent) (hPtf : IsTorsionFree P) (hP1 : rk X P = 1)
    (hFc : F.IsCoherent) (hFtf : IsTorsionFree F) (u : P ⟶ F) (hu : u ≠ 0) : Mono u := by
  have hK : (kernel u).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hPc hFc u
  let S : ShortComplex X.left.Modules :=
    ShortComplex.mk (kernel.ι u) (Abelian.coimage.π u) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (kernel.ι u) }
  have hIc : (Abelian.coimage u).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hPc (kernel.ι u)
  have hrk := rankAdditive X S hS hK hPc hIc
  change rk X P = rk X (kernel u) + rk X (Abelian.coimage u) at hrk
  by_cases hK0 : rk X (kernel u) = 0
  · have hz := isZero_of_mono_torsionFree X hPtf (kernel.ι u) hK hK0
    exact Preadditive.mono_of_kernel_zero (hz.eq_of_src _ _)
  · exfalso
    let ι : Abelian.coimage u ⟶ F := Abelian.coimageImageComparison u ≫ Abelian.image.ι u
    have hfac : Abelian.coimage.π u ≫ ι = u := Abelian.coimage_image_factorisation u
    have h0 := ExtMin.eq_zero_of_rk_zero ι hIc (by omega) hFc hFtf
    exact hu (by rw [← hfac, h0, comp_zero])

end Basic


section Surface

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

attribute [local instance] AlgebraicGeometry.modulesLinear

open KLVanish DegDiv ExceptionalCurveContraction

/-- `c₁(P) · H = 0` for `P ∈ Pic⁰(X)`: `(L · P) = 0` (`KLVanish.β_cls_picZero`) and `χ(𝒪_X) = 0`. -/
theorem degH_picZero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) : degH X L P = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have hβ := β_cls_picZero hdim L hamp hNS hp
  rw [β_cls, intersectionNumber_two_eq_eulerCharacteristic ℂ X.hom hdim.le] at hβ
  change chi X (Scheme.Modules.tensorProductModule X.left L P) - chi X L - chi X P +
    chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 at hβ
  have hχ : chi X (SheafOfModules.unit X.left.ringCatSheaf) = 0 := chiStructureZero X hdim L hamp
  unfold degH
  rw [(invertible_basics (X := X) P).2.2]
  push_cast
  linarith

/-- **`Hom(P, P') = 0` for `P, P' ∈ Pic⁰(X)` of different classes**: after the twist by `P'⁻¹` it
is `Hom(P ⊗ P'⁻¹, 𝒪_X)` (`KernelsChiZero.hom_unit_eq_zero`). -/
theorem hom_eq_zero_of_cls_ne (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    [Stacks.Ample.IsInvertibleModule X.left P'] (hp : cls P ∈ Faltings.picZero ℂ X)
    (hp' : cls P' ∈ Faltings.picZero ℂ X) (hne : cls P ≠ cls P') (f : P ⟶ P') : f = 0 := by
  have := isInvertibleModule_invL P'
  let F : X.left.Modules ⥤ X.left.Modules := KL.tensR X.left (invL X P')
  have : F.IsEquivalence :=
    Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence X.left.presheaf
      X.left.ringCatSheaf.property (invL X P')
  let e₁ : F.obj P' ≅ structureModule X.left :=
    Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace P'
      (invL X P') ≪≫ invLTensorIso X P'
  have hT : Stacks.Ample.IsInvertibleModule X.left (tens X.left P (invL X P')) :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _
  have h := Stacks.SheafOfModules.picardClass_tensorSheaf X.left.presheaf
    (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) P (invL X P')
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance)
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hT)
  change cls P + cls (invL X P') = cls (tens X.left P (invL X P')) at h
  rw [cls_invL] at h
  have h0 := KernelsChiZero.hom_unit_eq_zero hdim hamp hNS (tens X.left P (invL X P'))
    (by rw [← h]; exact add_mem hp (neg_mem hp'))
    (by rw [← h, ← sub_eq_add_neg]; exact sub_ne_zero.2 hne) (F.map f ≫ e₁.hom)
  have h1 : F.map f = 0 := by rw [← cancel_mono e₁.hom]; exact h0.trans zero_comp.symm
  exact F.map_injective (h1.trans (F.map_zero _ _).symm)

/-! ### The dual curve `D_B`, pointwise -/

/-- **`dim Hom(P, E) = h⁰(C, B ⊗ (P|_C)^∨)`** for `P ∈ Pic⁰(X)` nontrivial: `q_*` is an
isomorphism `Hom(P, E) → Hom(P, i_* B)` (`KernelsEigen.finrank_hom_eq_of_picZero`), and
`Hom(P, i_* B) = H⁰(C, B ⊗ (P|_C)^∨)` (`h0TwistLinearEquiv`, `finrank_hom_linearOverBase`). -/
theorem finrank_hom_eq_h0 (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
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
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) :
    Module.finrank ℂ (P ⟶ lmE _ s) = Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback (curveι L t)).obj P))).obj (lineBundle L t (K - D))) 0) := by
  obtain ⟨m, ι, can, w, hS, -⟩ :=
    KernelsChiZero.canonicalSequence hdim hamp n hh0 t D K s hKc hD hs
  rw [KernelsEigen.finrank_hom_eq_of_picZero hdim hamp hNS P hp hne ι can w hS]
  have hPag : SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 P := inferInstance
  have hPst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).2 hPag
  have hP1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} P 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X.left P).1 hPst
  have hPf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} P :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} P 1
  have h : @Module.finrank ℂ (P ⟶ pushedLineBundle L t (K - D)) _ _
      (@Linear.homModule ℂ _ _ _ _ (Scheme.Modules.linearOverBase X.hom) _ _) =
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback (curveι L t)).obj P))).obj (lineBundle L t (K - D))) 0) := by
    let := Scheme.Modules.linearOverBase X.hom
    exact (h0TwistLinearEquiv (curveι L t) X.hom P hPf (lineBundle L t (K - D))).finrank_eq.symm
  rw [finrank_hom_linearOverBase] at h
  exact h

/-- `E_{C,A}` is torsion free. -/
theorem isTorsionFree_lmE (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s) :
    IsTorsionFree (lmE _ s) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hpos : 0 < chi X L := by rw [hχ]; exact_mod_cast (by omega : 0 < n)
  have hdiv := degreeDivisible X hdim L hamp n hn hh0 hNS
  have hO := chiStructureZero X hdim L hamp
  have hLM := lmStability_of X hdim L hamp hpos hdiv (flatInTrivial hdim hamp hO)
  exact (lmStableE_of X hdim L hamp n hχ hLM t D s hD hs).1.2.1

/-- **`Hom(P, E) ≠ 0` if and only if `h⁰(C, B ⊗ (P|_C)^∨) ≠ 0`**, for `P ∈ Pic⁰(X)` nontrivial:
the points of `D_B ∖ {0}` are the `P` with a nonzero map to `E`. -/
theorem exists_hom_ne_zero_iff (hdim : topologicalKrullDim X.left = 2)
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
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) :
    (∃ u : P ⟶ lmE _ s, u ≠ 0) ↔
      Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Stacks.Duality.LocallyFreeTwist.twist _
          (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
            ((Scheme.Modules.pullback (curveι L t)).obj P))).obj (lineBundle L t (K - D))) 0) ≠
        0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rw [← finrank_hom_eq_h0 hdim hamp n hh0 hNS t D K hKc s hD hs P hp hne]
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hP : P.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P
  have : FiniteDimensional ℂ (P ⟶ lmE _ s) :=
    Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X P _ hP hE
  rw [← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]

/-- **`λ(P)`, from the curve side.** If `h⁰(C, B ⊗ (P|_C)^∨) = 1` for a nontrivial
`P ∈ Pic⁰(X)`, then for the canonical sequence `0 → 𝒪_X^m → E → i_* B → 0` and every
`φ : E → i_* B` there is exactly one `l ∈ ℂ` such that `φ - l q` kills every map `P → E`, and for
it there is an injective map `P ↪ ker(φ - l q)`. -/
theorem existsUnique_eigen_of_h0_eq_one (hdim : topologicalKrullDim X.left = 2)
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
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0)
    (h1 : Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      ((Stacks.Duality.LocallyFreeTwist.twist _
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
          ((Scheme.Modules.pullback (curveι L t)).obj P))).obj (lineBundle L t (K - D))) 0) = 1) :
    ∃ (m : ℕ) (ι : trivialSheaf X.left m ⟶ lmE _ s)
      (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : ι ≫ q = 0),
      (ShortComplex.mk ι q w).ShortExact ∧ q ≠ 0 ∧
      ∀ φ : lmE _ s ⟶ pushedLineBundle L t (K - D), ∃! l : ℂ,
        (∀ u : P ⟶ lmE _ s, u ≫ (φ - l • q) = 0) ∧
        ∃ k : P ⟶ kernel (φ - l • q), k ≠ 0 ∧ Mono k := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨m, ι, q, w, hS, hq⟩ :=
    KernelsChiZero.canonicalSequence hdim hamp n hh0 t D K s hKc hD hs
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hEtf := isTorsionFree_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have h1' : Module.finrank ℂ (P ⟶ lmE _ s) = 1 := by
    rw [finrank_hom_eq_h0 hdim hamp n hh0 hNS t D K hKc s hD hs P hp hne]; exact h1
  refine ⟨m, ι, q, w, hS, hq, fun φ => ?_⟩
  obtain ⟨l, hl, huniq⟩ :=
    KernelsEigen.existsUnique_eigen_of_finrank_eq_one hdim hamp hNS P hp hne ι q w hS hE h1' φ
  refine ⟨l, ⟨hl, ?_⟩, fun l' hl' => huniq l' hl'.1⟩
  have : Module.Finite ℂ (P ⟶ lmE _ s) := Module.finite_of_finrank_eq_succ h1'
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.1
    (by omega : 0 < Module.finrank ℂ (P ⟶ lmE _ s))
  obtain ⟨k, hk, hku⟩ := KernelsEigen.exists_kernel_hom_ne_zero _ u hu (hl u)
  obtain ⟨hPc, hPtf, hP1⟩ := invertible_basics (X := X) P
  have hm : Mono u := mono_of_ne_zero_of_rk_one hPc hPtf hP1 hE hEtf u hu
  rw [← hku] at hm
  exact ⟨k, hk, mono_of_mono k (kernel.ι (φ - l • q))⟩

/-! ### At most two line bundles of `Pic⁰` in a kernel -/

/-- `P₁ ⊕ P₂` for `P₁, P₂ ∈ Pic⁰(X)`: coherent, torsion free, of rank `2`, with `c₁ · H = 0` and
`χ = 0`. -/
theorem biprod_invariants (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P₁ P₂ : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P₁] [Stacks.Ample.IsInvertibleModule X.left P₂]
    (hp₁ : cls P₁ ∈ Faltings.picZero ℂ X) (hp₂ : cls P₂ ∈ Faltings.picZero ℂ X) :
    (P₁ ⊞ P₂).IsCoherent ∧ IsTorsionFree (P₁ ⊞ P₂) ∧ rk X (P₁ ⊞ P₂) = 2 ∧
      degH X L (P₁ ⊞ P₂) = 0 ∧ chi X (P₁ ⊞ P₂) = 0 := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨hc₁, htf₁, hr₁⟩ := invertible_basics (X := X) P₁
  obtain ⟨hc₂, htf₂, hr₂⟩ := invertible_basics (X := X) P₂
  have hS0 := (ShortComplex.Splitting.ofHasBinaryBiproduct P₁ P₂).shortExact
  have hBc : (P₁ ⊞ P₂).IsCoherent := ExtMin.isCoherent_of_shortExact hS0 hc₁ hc₂
  have hBr := rankAdditive X _ hS0 hc₁ hBc hc₂
  have hBd := degH_add_of_shortExact L hS0 hc₁ hBc hc₂ hBr
  have hBχ := chi_add_of_shortExact hS0 hc₁ hBc hc₂
  change rk X (P₁ ⊞ P₂) = rk X P₁ + rk X P₂ at hBr
  change degH X L (P₁ ⊞ P₂) = degH X L P₁ + degH X L P₂ at hBd
  change chi X (P₁ ⊞ P₂) = chi X P₁ + chi X P₂ at hBχ
  refine ⟨hBc, ExtMin.isTorsionFree_of_shortExact hS0 htf₁ htf₂, by omega, ?_, ?_⟩
  · rw [hBd, degH_picZero hdim hamp hNS P₁ hp₁, degH_picZero hdim hamp hNS P₂ hp₂, add_zero]
  · rw [hBχ, KLVanish.chi_picZero hdim L hamp P₁ hp₁, KLVanish.chi_picZero hdim L hamp P₂ hp₂,
      add_zero]

/-- A coherent sheaf of rank `0` with `c₁ · H = 0` and `χ = 0` is zero: it is supported at points
(`topologicalKrullDim_supp_le_zero`), so `χ = h⁰` (Stacks 0AYT) and a sheaf supported at points
without sections is zero. -/
theorem isZero_of_rk_degH_chi (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) {C : X.left.Modules} (hC : C.IsCoherent)
    (hr : rk X C = 0) (hd : degH X L C = 0) (hχ : chi X C = 0) : IsZero C := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have hsupp := topologicalKrullDim_supp_le_zero L hdim hamp hC hr hd
  have := hC
  have h := finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero ℂ X.hom C
    (fun i hi => isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero ℂ X.hom _
      hsupp i hi)
  unfold chi hi at hχ
  rw [h] at hχ
  have : FiniteDimensional ℂ (cohomologyOverField ℂ X.hom C 0) :=
    finiteDimensional_cohomologyOverField_of_isProper ℂ X.hom _ 0
  have hsub : Subsingleton (cohomologyOverField ℂ X.hom C 0) :=
    Module.finrank_zero_iff.1 (by exact_mod_cast hχ)
  exact isZero_of_isZero_cohomologyOverField_zero_of_supp_dim_le_zero X.hom hC hsupp
    (ModuleCat.isZero_of_subsingleton _)

/-- **Hartogs between two line bundles of `Pic⁰`.** Let `v₁ : P₁ ↪ I` and `v₂ : P₂ ↪ I` with
`P₁, P₂ ∈ Pic⁰(X)` of different classes, and `T = I / P₁` supported at points. Then
`P₂ → T` is injective: its kernel `J = P₂ ∩ P₁` maps to `P₁`, and `P₂ / J ⊆ T` is supported at
points, so `J → P₁` extends to `P₂ → P₁` (`exists_extend_invertible`), which is `0`
(`hom_eq_zero_of_cls_ne`). -/
theorem mono_comp_cokernel_of_cls_ne (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P₁ P₂ : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P₁] [Stacks.Ample.IsInvertibleModule X.left P₂]
    (hp₁ : cls P₁ ∈ Faltings.picZero ℂ X) (hp₂ : cls P₂ ∈ Faltings.picZero ℂ X)
    (hne : cls P₁ ≠ cls P₂) {I : X.left.Modules} (v₁ : P₁ ⟶ I) (v₂ : P₂ ⟶ I) [Mono v₁]
    [Mono v₂] (hT : (cokernel v₁).IsCoherent)
    (hsupp : topologicalKrullDim (SheafOfModules.supp (cokernel v₁)) ≤ 0) :
    Mono (v₂ ≫ cokernel.π v₁) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  have hc₂ := (invertible_basics (X := X) P₂).1
  have hS₁ : (ShortComplex.mk v₁ (cokernel.π v₁) (cokernel.condition _)).Exact :=
    ShortComplex.exact_cokernel v₁
  obtain ⟨w, hw⟩ : ∃ w : kernel (v₂ ≫ cokernel.π v₁) ⟶ P₁,
      w ≫ v₁ = kernel.ι (v₂ ≫ cokernel.π v₁) ≫ v₂ :=
    ⟨hS₁.lift _ (by rw [Category.assoc]; exact kernel.condition _), hS₁.lift_f _ _⟩
  obtain ⟨c, hc, -⟩ : ∃ c : Abelian.coimage (v₂ ≫ cokernel.π v₁) ⟶ cokernel v₁, Mono c ∧
      Abelian.coimage.π (v₂ ≫ cokernel.π v₁) ≫ c = v₂ ≫ cokernel.π v₁ :=
    ⟨_, inferInstance, Abelian.coimage_image_factorisation _⟩
  have hsub : SheafOfModules.supp (Abelian.coimage (v₂ ≫ cokernel.π v₁)) ⊆
      SheafOfModules.supp (cokernel v₁) :=
    @Bogo.supp_subset_of_mono _ _ _ c hc
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent _ hT
  obtain ⟨ψ, hψ⟩ := exists_extend_invertible hc₂ (kernel.ι (v₂ ≫ cokernel.π v₁))
    (fun x hx => two_le_ringKrullDim_of_mem hdim hcl hsupp (hsub hx)) w
  rw [hom_eq_zero_of_cls_ne hdim hamp hNS P₂ P₁ hp₂ hp₁ (Ne.symm hne) ψ, comp_zero] at hψ
  apply Preadditive.mono_of_kernel_zero
  rw [← cancel_mono v₂, zero_comp, ← hw, ← hψ, zero_comp]

/-- **(B1)** Let `F` be μ_H-semistable of rank `2` with `c₁(F) · H = 0`, and `P₁, P₂ ∈ Pic⁰(X)` of
different classes with nonzero maps `uᵢ : Pᵢ → F`. Then `(u₁, u₂) : P₁ ⊕ P₂ → F` is injective. -/
theorem mono_biprod_desc (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hrk : rk X F = 2)
    (hdeg : degH X L F = 0) (P₁ P₂ : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P₁] [Stacks.Ample.IsInvertibleModule X.left P₂]
    (hp₁ : cls P₁ ∈ Faltings.picZero ℂ X) (hp₂ : cls P₂ ∈ Faltings.picZero ℂ X)
    (hne : cls P₁ ≠ cls P₂) (u₁ : P₁ ⟶ F) (u₂ : P₂ ⟶ F) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    Mono (biprod.desc u₁ u₂) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  obtain ⟨hFc, hFtf, -, hss⟩ := hF
  obtain ⟨hc₁, htf₁, hr₁⟩ := invertible_basics (X := X) P₁
  obtain ⟨hc₂, htf₂, hr₂⟩ := invertible_basics (X := X) P₂
  obtain ⟨hBc, hBtf, hBr, -, -⟩ := biprod_invariants hdim hamp hNS P₁ P₂ hp₁ hp₂
  have hK : (kernel (biprod.desc u₁ u₂)).IsCoherent :=
    @SheafOfModules.kernel_isCoherent _ _ _ _ _ hBc hFc _
  have hS : (ShortComplex.mk (kernel.ι (biprod.desc u₁ u₂)) (Abelian.coimage.π (biprod.desc u₁ u₂))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel (kernel.ι (biprod.desc u₁ u₂)) }
  have hIc : (Abelian.coimage (biprod.desc u₁ u₂)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hK hBc _
  have hrk' := rankAdditive X _ hS hK hBc hIc
  change rk X (P₁ ⊞ P₂) = rk X (kernel (biprod.desc u₁ u₂)) +
      rk X (Abelian.coimage (biprod.desc u₁ u₂)) at hrk'
  by_cases hK0 : rk X (kernel (biprod.desc u₁ u₂)) = 0
  · have hz := isZero_of_mono_torsionFree X hBtf (kernel.ι _) hK hK0
    exact Preadditive.mono_of_kernel_zero (hz.eq_of_src _ _)
  exfalso
  -- the image `I` of `(u₁, u₂)` has rank `1` and `c₁(I) · H ≤ 0`
  obtain ⟨ι, hι, hfac⟩ : ∃ ι : Abelian.coimage (biprod.desc u₁ u₂) ⟶ F, Mono ι ∧
      Abelian.coimage.π (biprod.desc u₁ u₂) ≫ ι = biprod.desc u₁ u₂ :=
    ⟨_, inferInstance, Abelian.coimage_image_factorisation _⟩
  have hI0 : rk X (Abelian.coimage (biprod.desc u₁ u₂)) ≠ 0 := by
    intro h0
    apply hu₁
    rw [← biprod.inl_desc u₁ u₂, ← hfac, ExtMin.eq_zero_of_rk_zero ι hIc h0 hFc hFtf, comp_zero,
      comp_zero]
  have hI1 : rk X (Abelian.coimage (biprod.desc u₁ u₂)) = 1 := by omega
  have hslope := hss _ ι ⟨hι, hIc, by omega, by omega⟩
  have hdI : degH X L (Abelian.coimage (biprod.desc u₁ u₂)) ≤ 0 := by
    unfold slope at hslope
    rw [hdeg, hrk, hI1] at hslope
    have : (degH X L (Abelian.coimage (biprod.desc u₁ u₂)) : ℚ) ≤ 0 := by simpa using hslope
    exact_mod_cast this
  -- `P₁` and `P₂` inject into `I`
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : P₁ ⟶ Abelian.coimage (biprod.desc u₁ u₂), v₁ ≫ ι = u₁ :=
    ⟨biprod.inl ≫ Abelian.coimage.π _, by rw [Category.assoc, hfac, biprod.inl_desc]⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : P₂ ⟶ Abelian.coimage (biprod.desc u₁ u₂), v₂ ≫ ι = u₂ :=
    ⟨biprod.inr ≫ Abelian.coimage.π _, by rw [Category.assoc, hfac, biprod.inr_desc]⟩
  have hm₁ : Mono u₁ := mono_of_ne_zero_of_rk_one hc₁ htf₁ hr₁ hFc hFtf u₁ hu₁
  have hm₂ : Mono u₂ := mono_of_ne_zero_of_rk_one hc₂ htf₂ hr₂ hFc hFtf u₂ hu₂
  rw [← hv₁] at hm₁
  rw [← hv₂] at hm₂
  have : Mono v₁ := mono_of_mono v₁ ι
  have : Mono v₂ := mono_of_mono v₂ ι
  -- the cokernel `T` of `v₁` has rank `0` and `c₁ · H = 0`: it is supported at points
  have hS₁ : (ShortComplex.mk v₁ (cokernel.π v₁) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel v₁ }
  have hTc : (cokernel v₁).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hc₁ hIc v₁
  have hrT := rankAdditive X _ hS₁ hc₁ hIc hTc
  change rk X (Abelian.coimage (biprod.desc u₁ u₂)) = rk X P₁ + rk X (cokernel v₁) at hrT
  have hrT0 : rk X (cokernel v₁) = 0 := by omega
  have hdT := degH_add_of_shortExact L hS₁ hc₁ hIc hTc hrT
  change degH X L (Abelian.coimage (biprod.desc u₁ u₂)) =
    degH X L P₁ + degH X L (cokernel v₁) at hdT
  have hdT0 : 0 ≤ degH X L (cokernel v₁) := torsionDegreeNonneg L hdim hamp _ hTc hrT0
  rw [degH_picZero hdim hamp hNS P₁ hp₁] at hdT
  have hsupp := topologicalKrullDim_supp_le_zero L hdim hamp hTc hrT0 (by omega)
  -- so `P₂ ↪ T`, which has rank `0`
  have := mono_comp_cokernel_of_cls_ne hdim hamp hNS P₁ P₂ hp₁ hp₂ hne v₁ v₂ hTc hsupp
  have hS₂ : (ShortComplex.mk (v₂ ≫ cokernel.π v₁) (cokernel.π (v₂ ≫ cokernel.π v₁))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hCc : (cokernel (v₂ ≫ cokernel.π v₁)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hc₂ hTc _
  have h2 := rankAdditive X _ hS₂ hc₂ hTc hCc
  change rk X (cokernel v₁) = rk X P₂ + rk X (cokernel (v₂ ≫ cokernel.π v₁)) at h2
  omega

/-- **(B2)** If moreover `χ(F) = 0`, then `(u₁, u₂) : P₁ ⊕ P₂ → F` is an isomorphism: its cokernel
has rank `0`, `c₁ · H = 0` and `χ = 0` (`isZero_of_rk_degH_chi`). -/
theorem isIso_biprod_desc (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hrk : rk X F = 2)
    (hdeg : degH X L F = 0) (hchi : chi X F = 0) (P₁ P₂ : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P₁] [Stacks.Ample.IsInvertibleModule X.left P₂]
    (hp₁ : cls P₁ ∈ Faltings.picZero ℂ X) (hp₂ : cls P₂ ∈ Faltings.picZero ℂ X)
    (hne : cls P₁ ≠ cls P₂) (u₁ : P₁ ⟶ F) (u₂ : P₂ ⟶ F) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    IsIso (biprod.desc u₁ u₂) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have := mono_biprod_desc hdim hamp hNS hF hrk hdeg P₁ P₂ hp₁ hp₂ hne u₁ u₂ hu₁ hu₂
  obtain ⟨hBc, -, hBr, hBd, hBχ⟩ := biprod_invariants hdim hamp hNS P₁ P₂ hp₁ hp₂
  have hFc := hF.1
  have hS : (ShortComplex.mk (biprod.desc u₁ u₂) (cokernel.π (biprod.desc u₁ u₂))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hCc : (cokernel (biprod.desc u₁ u₂)).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hBc hFc _
  have hr := rankAdditive X _ hS hBc hFc hCc
  have hd := degH_add_of_shortExact L hS hBc hFc hCc hr
  have hχ := chi_add_of_shortExact hS hBc hFc hCc
  change rk X F = rk X (P₁ ⊞ P₂) + rk X (cokernel (biprod.desc u₁ u₂)) at hr
  change degH X L F = degH X L (P₁ ⊞ P₂) + degH X L (cokernel (biprod.desc u₁ u₂)) at hd
  change chi X F = chi X (P₁ ⊞ P₂) + chi X (cokernel (biprod.desc u₁ u₂)) at hχ
  have hZ := isZero_of_rk_degH_chi hdim hamp hCc (by omega) (by omega) (by omega)
  have : Epi (biprod.desc u₁ u₂) := Preadditive.epi_of_isZero_cokernel _ hZ
  exact isIso_of_mono_of_epi _

/-- **(B3)** Under the hypotheses of `isIso_biprod_desc`, a third `P₃ ∈ Pic⁰(X)` with a nonzero map
`P₃ → F` has the class of `P₁` or of `P₂`. -/
theorem cls_eq_or_eq_of_hom_ne_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {F : X.left.Modules} (hF : IsMuSemistable X L F) (hrk : rk X F = 2)
    (hdeg : degH X L F = 0) (hchi : chi X F = 0) (P₁ P₂ : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left P₁] [Stacks.Ample.IsInvertibleModule X.left P₂]
    (hp₁ : cls P₁ ∈ Faltings.picZero ℂ X) (hp₂ : cls P₂ ∈ Faltings.picZero ℂ X)
    (hne : cls P₁ ≠ cls P₂) (u₁ : P₁ ⟶ F) (u₂ : P₂ ⟶ F) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (P₃ : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P₃]
    (hp₃ : cls P₃ ∈ Faltings.picZero ℂ X) (u₃ : P₃ ⟶ F) (hu₃ : u₃ ≠ 0) :
    cls P₃ = cls P₁ ∨ cls P₃ = cls P₂ := by
  have := isIso_biprod_desc hdim hamp hNS hF hrk hdeg hchi P₁ P₂ hp₁ hp₂ hne u₁ u₂ hu₁ hu₂
  by_contra h
  rw [not_or] at h
  apply hu₃
  have e1 := hom_eq_zero_of_cls_ne hdim hamp hNS P₃ P₁ hp₃ hp₁ h.1
    (u₃ ≫ inv (biprod.desc u₁ u₂) ≫ biprod.fst)
  have e2 := hom_eq_zero_of_cls_ne hdim hamp hNS P₃ P₂ hp₃ hp₂ h.2
    (u₃ ≫ inv (biprod.desc u₁ u₂) ≫ biprod.snd)
  have h0 : u₃ ≫ inv (biprod.desc u₁ u₂) = 0 := biprod.hom_ext _ _
    (by rw [Category.assoc, e1, zero_comp]) (by rw [Category.assoc, e2, zero_comp])
  rw [← cancel_mono (inv (biprod.desc u₁ u₂)), h0, zero_comp]

/-- **At most two classes of `Pic⁰` in a kernel of the pencil.** For a base-point-free pencil `A`
(`h⁰(A) = 2`) and a nonzero `ψ : E → i_* B` (for instance `ψ = φ - l q` with `φ ∉ ℂ q`): if
`P₁, P₂ ∈ Pic⁰(X)` of different classes map nontrivially to `ker ψ`, every `P₃ ∈ Pic⁰(X)` that maps
nontrivially to `ker ψ` has the class of `P₁` or of `P₂`. -/
theorem cls_eq_or_eq_of_kernel (hdim : topologicalKrullDim X.left = 2)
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
    (P₁ P₂ P₃ : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P₁]
    [Stacks.Ample.IsInvertibleModule X.left P₂] [Stacks.Ample.IsInvertibleModule X.left P₃]
    (hp₁ : cls P₁ ∈ Faltings.picZero ℂ X) (hp₂ : cls P₂ ∈ Faltings.picZero ℂ X)
    (hp₃ : cls P₃ ∈ Faltings.picZero ℂ X) (hne : cls P₁ ≠ cls P₂)
    (u₁ : P₁ ⟶ kernel ψ) (u₂ : P₂ ⟶ kernel ψ) (u₃ : P₃ ⟶ kernel ψ)
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) :
    cls P₃ = cls P₁ ∨ cls P₃ = cls P₂ := by
  obtain ⟨-, hss, hrk, hdeg, hchi⟩ :=
    KernelsChiZero.kernel_invariants hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ
  exact cls_eq_or_eq_of_hom_ne_zero hdim hamp hNS hss (hrk.trans h2) hdeg hchi P₁ P₂ hp₁ hp₂ hne
    u₁ u₂ hu₁ hu₂ P₃ hp₃ u₃ hu₃

/-- **The fibres of `λ` have at most two points**, in the form: for `φ` not a multiple of `q` and
any `l ∈ ℂ`, the classes `P ∈ Pic⁰(X)` with a nonzero map `P → ker(φ - l q)` are at most two. -/
theorem cls_eq_or_eq_of_pencil (hdim : topologicalKrullDim X.left = 2)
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
    (P₁ P₂ P₃ : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P₁]
    [Stacks.Ample.IsInvertibleModule X.left P₂] [Stacks.Ample.IsInvertibleModule X.left P₃]
    (hp₁ : cls P₁ ∈ Faltings.picZero ℂ X) (hp₂ : cls P₂ ∈ Faltings.picZero ℂ X)
    (hp₃ : cls P₃ ∈ Faltings.picZero ℂ X) (hne : cls P₁ ≠ cls P₂)
    (u₁ : P₁ ⟶ kernel (φ - l • q)) (u₂ : P₂ ⟶ kernel (φ - l • q))
    (u₃ : P₃ ⟶ kernel (φ - l • q)) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) :
    cls P₃ = cls P₁ ∨ cls P₃ = cls P₂ :=
  cls_eq_or_eq_of_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 (φ - l • q)
    (fun h => hφ l (sub_eq_zero.1 h)) P₁ P₂ P₃ hp₁ hp₂ hp₃ hne u₁ u₂ u₃ hu₁ hu₂ hu₃

end Surface

end KernelsPicZero
end AbelianPetri
