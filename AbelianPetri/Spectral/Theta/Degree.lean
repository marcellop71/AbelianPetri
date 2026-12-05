/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Theta.Numerics2
import AbelianPetri.Spectral.CurveNumerics
import AbelianPetri.Pareschi.MonoFree
import AbelianPetri.CanonicalMapProof
import AbelianPetri.CurveQuotientZero
import AbelianPetri.Spectral.KInv.Integral
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPrecompose

/-!
# `deg_H 𝒯 ≤ 2n²` for the pencil (T6, the degree half)

`𝒯 = Φ²(𝒲)` is `thetaSheaf L N (i_* A) s`, `A = 𝒪_C(D)` a pencil of degree `n` on `C ∈ |L|`,
`N ≡ L⁻¹` modulo `Pic⁰`, `Φ^q(M) = R^q pr₁_* ((pr₂^* M ⊗ Λ) ⊗ pr₁^* N)` with the Mumford bundle
`Λ = μ^* L ⊗ pr₂^* L^∨` (`Theta/Transform.lean`).

## Proved here

* `degH_thetaSheaf_le_of_sequences` (steps 1, 2, 4 and the algebra of step 3): from
  `0 ⟶ 𝒪 ⟶ V ⟶ LC ⟶ 0`, `0 ⟶ M ⟶ LC ⟶ T ⟶ 0`, `Φ¹(V) = 0`, a coherent `W ↪ Φ⁰(V)` with
  `rk Φ⁰(T) ≤ rk W`, `c ≤ deg_H W` and `deg_H Φ⁰(T) ≤ 0`, one gets `deg_H 𝒯 ≤ -c`. The image of
  `Φ¹(M) ⟶ Φ¹(LC)` sits in `Φ²(𝒪)`, of finite support, so `Φ¹(T) = 0` is not needed.
* **(Sh)**, by the shear `(x, y) ↦ (x, x y)`, an automorphism of `X × X` over `pr₁`
  (`shear₂`, `rightDerivedPushforwardIso`, `rightDerivedMuIso`) and flat base change
  (`rightDerivedFstSndIso`): `nonempty_phi0_iso` (`Φ₀^q(L) ≅ π^* R^q π_* L`),
  `isZero_thetaFunctor_self` (`Φ^q(L) = 0` for `q > 0`, in particular `Φ¹(L) = 0`) and
  `nonempty_thetaFunctor_zero_self_iso` (`Φ⁰(L) ≅ 𝒪^{h⁰(L)} ⊗ N`: more than the injectivity of
  the evaluation map).
* **(I2)** `exists_sectionSequence`: `0 ⟶ 𝒪_X ⟶ V ⟶ i_* 𝒪_C(K) ⟶ 0` with `V ≅ L`
  (multiplication by `t`, Stacks' cokernel `i_* i^* L`, adjunction `i^* L ≅ 𝒪_C(K)`).
* **(I1)** `exists_curveSequence`: a monomorphism `i_* 𝒪_C(D) ⟶ i_* 𝒪_C(K)` whose cokernel `T`
  is coherent, of zero-dimensional support, with `χ(T) = n`; from `h⁰(K - D) = 2`
  (`exists_lineBundle_hom_ne_zero`). The comparison is with `L_C = K_C`, as it must be.
* `degH_thetaSheaf_pencil_le`: `deg_H 𝒯 ≤ 2n²` under the hypotheses of
  `theta_numerics_pencil'` (without `hL`, `hA`, `hB`), a canonical divisor `K` on `C`,
  `h⁰(D) = 2`, and the one named statement below.

## NOT proved here

* `FiniteLengthTransform L N` (a `Prop`, a hypothesis of `degH_thetaSheaf_pencil_le`): for `T`
  coherent with zero-dimensional support, `rk Φ⁰(T) ≤ χ(T)` and `deg_H Φ⁰(T) ≤ 0`. Classically
  `Φ⁰(T)` is a successive extension of the `χ(T)` bundles `t_y^* L ⊗ N`, `y ∈ Supp T`, each of
  class in `Pic⁰`. What is missing: (a) the dévissage of `T` by quotients `T ⟶ y_* 𝒪`, `y` a
  `ℂ`-point of `Supp T` (no statement of this kind in the project); (b)
  `Φ⁰(y_* 𝒪) ≅ sec_y^* Λ ⊗ N`, `sec_y = (id, y)`: flat base change of `y_*` along `pr₂`, the
  projection formula for `Λ`, `pr₁ ∘ sec_y = id`, and the class `t_y^*[L] + [N] ∈ Pic⁰`; (c) the
  induction on `χ(T)`, which needs only left exactness of `Φ⁰` and that a subsheaf of an
  invertible sheaf of `deg_H = 0` has `rk ≤ 1` and `deg_H ≤ 0` (`torsionDegreeNonneg`).
* The two inputs of the task, taken as hypotheses: `Φ₀⁰(i_* A) = 0` (`h0`) and the point `a₀`
  with `H²(𝒲 ⊗ (t_{a₀}^* L ⊗ L^∨)) = 0` (`ha`), which gives `rk 𝒯 = 0`.
* The equality `deg_H 𝒯 = 2n²`: only the upper bound.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AbelianPetri.Spectral.Theta

open Stacks.ProjectionFormula (tensorRightInvertible)
open KLVanish ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof
open Stacks.Zeta

attribute [local instance] KernelsDet.ofRank_one

section Images

variable {Y : Scheme.{0}}

/-- For an exact `A ⟶ B ⟶ C` with `A ⟶ B` a monomorphism, `0 ⟶ A ⟶ B ⟶ im(B ⟶ C) ⟶ 0` is
short exact. -/
theorem shortExact_factorThruImage {A B C : Y.Modules} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hex : (ShortComplex.mk f g w).Exact) [Mono f] :
    (ShortComplex.mk f (Abelian.factorThruImage g)
      (by rw [← cancel_mono (Abelian.image.ι g), Category.assoc, Abelian.image.fac, w,
        zero_comp])).ShortExact := by
  have hw : f ≫ Abelian.factorThruImage g = 0 := by
    rw [← cancel_mono (Abelian.image.ι g), Category.assoc, Abelian.image.fac, w, zero_comp]
  let φ : ShortComplex.mk f (Abelian.factorThruImage g) hw ⟶ ShortComplex.mk f g w :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (Abelian.image.ι g) (by simp) (by simp)
  have : Epi φ.τ₁ := show Epi (𝟙 A) from inferInstance
  have : IsIso φ.τ₂ := show IsIso (𝟙 B) from inferInstance
  have : Mono φ.τ₃ := show Mono (Abelian.image.ι g) from inferInstance
  exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hex)
    ‹Mono f› (show Epi (Abelian.factorThruImage g) from inferInstance)

/-- For an exact `A ⟶ B ⟶ C`, `0 ⟶ im(A ⟶ B) ⟶ B ⟶ im(B ⟶ C) ⟶ 0` is short exact. -/
theorem shortExact_image_factorThruImage {A B C : Y.Modules} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hex : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk (Abelian.image.ι f) (Abelian.factorThruImage g)
      (by rw [← cancel_mono (Abelian.image.ι g), ← cancel_epi (Abelian.factorThruImage f)]
          simp [w])).ShortExact := by
  have hw : Abelian.image.ι f ≫ g = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage f)]; simp [w]
  let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk (Abelian.image.ι f) g hw :=
    ShortComplex.homMk (Abelian.factorThruImage f) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : Epi φ.τ₁ := show Epi (Abelian.factorThruImage f) from inferInstance
  have : IsIso φ.τ₂ := show IsIso (𝟙 B) from inferInstance
  have : Mono φ.τ₃ := show Mono (𝟙 C) from inferInstance
  exact shortExact_factorThruImage (Abelian.image.ι f) g hw
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hex)

end Images

section Chain

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- The image of a morphism of coherent sheaves is coherent. -/
theorem isCoherent_image [IsLocallyNoetherian X.left] {B C : X.left.Modules} (g : B ⟶ C)
    (hB : B.IsCoherent) (hC : C.IsCoherent) : (Abelian.image g).IsCoherent :=
  have hQ : (cokernel g).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hB hC g
  @SheafOfModules.kernel_isCoherent _ _ _ _ _ hC hQ (cokernel.π g)

/-- Rank and degree along an exact `A ⟶ B ⟶ C` with `A ⟶ B` a monomorphism. -/
theorem rk_degH_of_exact_of_mono {A B C : X.left.Modules} (f : A ⟶ B) (g : B ⟶ C)
    (w : f ≫ g = 0) (hex : (ShortComplex.mk f g w).Exact) [Mono f] (hA : A.IsCoherent)
    (hB : B.IsCoherent) (hC : C.IsCoherent) :
    rk X B = rk X A + rk X (Abelian.image g) ∧
      degH X L B = degH X L A + degH X L (Abelian.image g) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hS := shortExact_factorThruImage f g w hex
  have hI := isCoherent_image g hB hC
  have hr : rk X B = rk X A + rk X (Abelian.image g) := rankAdditive X _ hS hA hB hI
  have hd := degH_add_of_shortExact L hS hA hB hI hr
  exact ⟨hr, hd⟩

/-- Rank and degree along an exact `A ⟶ B ⟶ C`. -/
theorem rk_degH_of_exact {A B C : X.left.Modules} (f : A ⟶ B) (g : B ⟶ C)
    (w : f ≫ g = 0) (hex : (ShortComplex.mk f g w).Exact) (hA : A.IsCoherent)
    (hB : B.IsCoherent) (hC : C.IsCoherent) :
    rk X B = rk X (Abelian.image f) + rk X (Abelian.image g) ∧
      degH X L B = degH X L (Abelian.image f) + degH X L (Abelian.image g) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hS := shortExact_image_factorThruImage f g w hex
  have hI := isCoherent_image g hB hC
  have hJ := isCoherent_image f hA hB
  have hr : rk X B = rk X (Abelian.image f) + rk X (Abelian.image g) :=
    rankAdditive X _ hS hJ hB hI
  have hd := degH_add_of_shortExact L hS hJ hB hI hr
  exact ⟨hr, hd⟩

include hdim in
/-- **The chain of the degree bound** (steps 1–4), from the two sequences and the three facts
about the transform. `M ⟶ LC ⟶ T` and `𝒪 ⟶ V ⟶ LC` are short exact; `Φ¹(V) = 0`; a coherent `W`
embeds in `Φ⁰(V)` with `rk Φ⁰(T) ≤ rk W` and `c ≤ deg_H W`; `deg_H Φ⁰(T) ≤ 0`. Then
`deg_H 𝒯 ≤ -c`. -/
theorem degH_thetaSheaf_le_of_sequences (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    {M : X.left.Modules} (hM : M.IsCoherent) {h : ℕ} (s : Fin h → M.sections)
    (hepi : Epi (evalMap M s))
    (hs : topologicalKrullDim (_root_.SheafOfModules.supp M) ≤ ((1 : ℕ) : WithBot ℕ∞))
    (hrk : rk X (thetaSheaf L N M s) = 0)
    (h0 : IsZero ((thetaFunctor L N 0).obj M))
    {V LC T : X.left.Modules} (hV : V.IsCoherent) (hLC : LC.IsCoherent) (hT : T.IsCoherent)
    (f₂ : structureModule X.left ⟶ V) (g₂ : V ⟶ LC) (w₂ : f₂ ≫ g₂ = 0)
    (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact)
    (f₁ : M ⟶ LC) (g₁ : LC ⟶ T) (w₁ : f₁ ≫ g₁ = 0)
    (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact)
    (hV1 : IsZero ((thetaFunctor L N 1).obj V))
    {W : X.left.Modules} (hW : W.IsCoherent) (j : W ⟶ (thetaFunctor L N 0).obj V) [Mono j]
    (c : ℤ) (hWrk : rk X ((thetaFunctor L N 0).obj T) ≤ rk X W) (hWdeg : c ≤ degH X L W)
    (hTdeg : degH X L ((thetaFunctor L N 0).obj T) ≤ 0) :
    degH X L (thetaSheaf L N M s) ≤ -c := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hv := mumfordVanish hdim L hamp n hn hh0 hNS
  have hsR : KL.MumfordRTwoSuppDim X L :=
    openKLRqSuppFinite_of openKLMumfordBaseChange openKLFinite X hdim L hamp n hn hh0 hNS 2
  have hU := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  have hc : ∀ (q : ℕ) {F : X.left.Modules}, F.IsCoherent →
      ((thetaFunctor L N q).obj F).IsCoherent :=
    fun q _ hF => isCoherent_Phi _ N hF q
  -- `deg_H 𝒯 = deg_H Φ¹(M)` and `rk Φ¹(M) = 0`
  have hSθ := thetaSheaf_shortExact hdim L N hv hM s hepi hs
  have hrkθ := rankAdditive X _ hSθ (hc 1 hM) (isCoherent_thetaSheaf L N hM s)
    (hc 2 (trivialSheaf_isCoherent X.left h))
  have hG0 : rk X ((thetaFunctor L N 1).obj M) = 0 := by
    change rk X (thetaSheaf L N M s) = rk X ((thetaFunctor L N 1).obj M) + _ at hrkθ
    omega
  have hdegθ : degH X L (thetaSheaf L N M s) = degH X L ((thetaFunctor L N 1).obj M) := by
    rw [degH_thetaSheaf_eq' hdim L N hamp hv hsR hM s hepi hs hrk]
    unfold degH
    rw [hG0, chi_congr X (thetaTwistIso L N 1 M)]
    simp
  -- the transform of `𝒪 ⟶ V ⟶ LC`
  have hK := isZero_Phi_unit L N hv
  have hm₂ : Mono ((thetaFunctor L N 0).map g₂) :=
    (Phi_exact X _ N h₂ 0).mono_g ((hK 0 (by norm_num)).eq_of_src _ _)
  have he₂ : Epi ((thetaFunctor L N 0).map g₂) :=
    (Phi_exact_δ X _ N h₂ 0).epi_f ((hK 1 (by norm_num)).eq_of_tgt _ _)
  have hδ₂ : Mono (Phiδ X (KL.mumfordBundle X L) N h₂ 1) :=
    (Phi_exact_δ X _ N h₂ 1).mono_g (hV1.eq_of_src _ _)
  -- the transform of `M ⟶ LC ⟶ T`
  have hm₁ : Mono ((thetaFunctor L N 0).map g₁) :=
    (Phi_exact X _ N h₁ 0).mono_g (h0.eq_of_src _ _)
  have hex₁ := Phi_exact_δ X (KL.mumfordBundle X L) N h₁ 0
  have hex₂ := Phi_δ_exact X (KL.mumfordBundle X L) N h₁ 0
  -- `Φ⁰(V) ⟶ Φ⁰(T) ⟶ Φ¹(M)` is exact with the first map a monomorphism
  have hmono : Mono ((thetaFunctor L N 0).map g₂ ≫ (thetaFunctor L N 0).map g₁) := mono_comp _ _
  have hw : ((thetaFunctor L N 0).map g₂ ≫ (thetaFunctor L N 0).map g₁) ≫
      Phiδ X (KL.mumfordBundle X L) N h₁ 0 = 0 := by
    rw [Category.assoc]
    erw [map_Phiδ X (KL.mumfordBundle X L) N h₁ 0]
    rw [comp_zero]
  have hex₁' : (ShortComplex.mk _ _ hw).Exact := by
    let φ : ShortComplex.mk _ _ hw ⟶
        ShortComplex.mk _ _ (map_Phiδ X (KL.mumfordBundle X L) N h₁ 0) :=
      ShortComplex.homMk ((thetaFunctor L N 0).map g₂) (𝟙 _) (𝟙 _) (by simp) (by simp)
    have : Epi φ.τ₁ := he₂
    have : IsIso φ.τ₂ := show IsIso (𝟙 _) from inferInstance
    have : Mono φ.τ₃ := show Mono (𝟙 _) from inferInstance
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hex₁
  obtain ⟨r₁, d₁⟩ := rk_degH_of_exact_of_mono L _ _ hw hex₁' (hc 0 hV) (hc 0 hT) (hc 1 hM)
  obtain ⟨r₂, d₂⟩ := rk_degH_of_exact L _ _ _ hex₂ (hc 0 hT) (hc 1 hM) (hc 1 hLC)
  -- the image of `Φ¹(M) ⟶ Φ¹(LC)` has finite support
  set I := Abelian.image ((Phi X (KL.mumfordBundle X L) N (0 + 1)).map f₁) with hI
  have hIc : I.IsCoherent := isCoherent_image _ (hc 1 hM) (hc 1 hLC)
  have hIs : topologicalKrullDim (_root_.SheafOfModules.supp I) ≤ 0 := by
    have hsub : _root_.SheafOfModules.supp I ⊆ _root_.SheafOfModules.supp (KL.R2 X L) := by
      rw [← supp_thetaFunctor_unit L N]
      have : Mono (Abelian.image.ι ((Phi X (KL.mumfordBundle X L) N (0 + 1)).map f₁) ≫
          Phiδ X (KL.mumfordBundle X L) N h₂ 1) := mono_comp _ _
      exact Bogo.supp_subset_of_mono (Abelian.image.ι _ ≫ Phiδ X (KL.mumfordBundle X L) N h₂ 1)
    exact ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans hsR
  have hIr : rk X I = 0 := rk_eq_zero_of_supp_dim_le_one hdim hIc (hIs.trans (by norm_num))
  have hId : degH X L I = 0 := degH_eq_zero_of_supp L hIc hIr hIs
  -- the cokernel of `W ⟶ Φ⁰(V)`
  have hQc : (cokernel j).IsCoherent := @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hW (hc 0 hV) j
  have hSQ : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
    { exact := ShortComplex.exact_cokernel j }
  have r₃ := rankAdditive X _ hSQ hW (hc 0 hV) hQc
  have d₃ := degH_add_of_shortExact L hSQ hW (hc 0 hV) hQc r₃
  dsimp only at r₃ d₃
  have hQ0 : rk X (cokernel j) = 0 := by omega
  have hQd := torsionDegreeNonneg L hdim hamp _ hQc hQ0
  rw [hdegθ]
  linarith

end Chain

section IsoPush

variable {Y : Scheme.{0}} (τ ρ : Y ⟶ Y) (h₁ : τ ≫ ρ = 𝟙 Y) (h₂ : ρ ≫ τ = 𝟙 Y)

/-- Pushforward along an automorphism is an equivalence, with inverse the pushforward along the
inverse. -/
noncomputable def pushforwardEquiv : Y.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward τ) (Scheme.Modules.pushforward ρ)
    ((Scheme.Modules.pushforwardId Y).symm ≪≫ Scheme.Modules.pushforwardCongr h₁.symm ≪≫
      (Scheme.Modules.pushforwardComp τ ρ).symm)
    (Scheme.Modules.pushforwardComp ρ τ ≪≫ Scheme.Modules.pushforwardCongr h₂ ≪≫
      Scheme.Modules.pushforwardId Y)

/-- `τ_* ≅ ρ^*` for inverse automorphisms `τ`, `ρ`. -/
noncomputable def pullbackIsoPushforward :
    Scheme.Modules.pullback ρ ≅ Scheme.Modules.pushforward τ :=
  (Scheme.Modules.pullbackPushforwardAdjunction ρ).leftAdjointUniq
    (pushforwardEquiv τ ρ h₁ h₂).toAdjunction

include h₁ h₂ in
theorem isEquivalence_pushforward : (Scheme.Modules.pushforward τ).IsEquivalence :=
  (pushforwardEquiv τ ρ h₁ h₂).isEquivalence_functor

/-- **Higher direct images do not see an automorphism over the base**:
`R^q f_*(τ_* F) ≅ R^q f_* F` when `τ ≫ f = f`, for `τ` an automorphism with inverse `ρ`. -/
noncomputable def rightDerivedPushforwardIso {Z : Scheme.{0}} (f : Y ⟶ Z) (hf : τ ≫ f = f)
    (q : ℕ) :
    Scheme.Modules.pushforward τ ⋙ (Scheme.Modules.pushforward f).rightDerived q ≅
      (Scheme.Modules.pushforward f).rightDerived q :=
  haveI := isEquivalence_pushforward τ ρ h₁ h₂
  haveI : (Scheme.Modules.pushforward τ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (pushforwardEquiv τ ρ h₁ h₂).symm.toAdjunction
  (Functor.rightDerivedCompNatIsoOfPreservesInjectiveObjects (Scheme.Modules.pushforward τ)
      (Scheme.Modules.pushforward f) q).symm ≪≫
    Functor.rightDerivedIsoOfNatIso
      (Scheme.Modules.pushforwardComp τ f ≪≫ Scheme.Modules.pushforwardCongr hf) q

end IsoPush

section Shear

variable (X : Over (Spec (.of ℂ))) [GrpObj X]

/-- The shear `(x, y) ↦ (x, x y)` of `X × X`, an automorphism over `pr₁`. -/
noncomputable def shear₂ : X ⊗ X ⟶ X ⊗ X := lift (fst X X) (fst X X * snd X X)

/-- Its inverse `(x, y) ↦ (x, x⁻¹ y)`. -/
noncomputable def shear₂Inv : X ⊗ X ⟶ X ⊗ X := lift (fst X X) ((fst X X)⁻¹ * snd X X)

theorem shear₂Inv_shear₂ : shear₂Inv X ≫ shear₂ X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [shear₂, shear₂Inv]
  · simp [shear₂, shear₂Inv, MonObj.comp_mul]

theorem shear₂_shear₂Inv : shear₂ X ≫ shear₂Inv X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [shear₂, shear₂Inv]
  · simp [shear₂, shear₂Inv, MonObj.comp_mul, GrpObj.comp_inv]

theorem shear₂Inv_left_shear₂_left : (shear₂Inv X).left ≫ (shear₂ X).left = 𝟙 _ := by
  rw [← Over.comp_left, shear₂Inv_shear₂, Over.id_left]

theorem shear₂_left_shear₂Inv_left : (shear₂ X).left ≫ (shear₂Inv X).left = 𝟙 _ := by
  rw [← Over.comp_left, shear₂_shear₂Inv, Over.id_left]

theorem shear₂_snd : (shear₂ X).left ≫ (snd X X).left = μ[X].left := by
  rw [← Over.comp_left, shear₂, lift_snd, KL.mu_eq]

theorem shear₂Inv_fst : (shear₂Inv X).left ≫ (fst X X).left = (fst X X).left := by
  rw [← Over.comp_left, shear₂Inv, lift_fst]

variable (L : X.left.Modules)

/-- `μ^* L ≅ τ_* pr₂^* L` for the inverse shear `τ`. -/
noncomputable def muPullbackIso :
    (Scheme.Modules.pullback μ[X].left).obj L ≅
      (Scheme.Modules.pushforward (shear₂Inv X).left).obj
        ((Scheme.Modules.pullback (snd X X).left).obj L) :=
  (Scheme.Modules.pullbackCongr (shear₂_snd X)).symm.app L ≪≫
    ((Scheme.Modules.pullbackComp (shear₂ X).left (snd X X).left).app L).symm ≪≫
    (pullbackIsoPushforward (shear₂Inv X).left (shear₂ X).left (shear₂Inv_left_shear₂_left X)
      (shear₂_left_shear₂Inv_left X)).app _

/-- **`R^q pr₁_*(μ^* L) ≅ R^q pr₁_*(pr₂^* L)`**: the shear is an automorphism over `pr₁`. -/
noncomputable def rightDerivedMuIso (q : ℕ) :
    ((Scheme.Modules.pushforward (fst X X).left).rightDerived q).obj
        ((Scheme.Modules.pullback μ[X].left).obj L) ≅
      ((Scheme.Modules.pushforward (fst X X).left).rightDerived q).obj
        ((Scheme.Modules.pullback (snd X X).left).obj L) :=
  ((Scheme.Modules.pushforward (fst X X).left).rightDerived q).mapIso (muPullbackIso X L) ≪≫
    (rightDerivedPushforwardIso (shear₂Inv X).left (shear₂ X).left (shear₂Inv_left_shear₂_left X)
      (shear₂_left_shear₂Inv_left X) (fst X X).left (shear₂Inv_fst X) q).app _

end Shear

section Dual

/-- The dual of an invertible module is invertible. -/
instance instIsInvertibleModuleDualModule {X : Over (Spec (.of ℂ))} (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] :
    Stacks.Ample.IsInvertibleModule X.left (Stacks.Duality.dualModule L) :=
  haveI := isInvertibleModule_invL L
  KernelsDet.isInvertibleModule_of_iso (invLIsoDual X L
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1))

/-- `[L^∨] = -[L]`. -/
theorem cls_dualModule_deg {X : Over (Spec (.of ℂ))} (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] : cls (Stacks.Duality.dualModule L) = -cls L := by
  have := isInvertibleModule_invL L
  rw [← KernelsDet.cls_congr (invLIsoDual X L
    (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} L 1)), cls_invL]


end Dual

section Sh

open KLVanish KLBaseChange

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

/-- Flat base change along `X → Spec ℂ`: `R^q pr₁_*(pr₂^* L) ≅ π^* R^q π_* L`. -/
noncomputable def rightDerivedFstSndIso (q : ℕ) :
    ((Scheme.Modules.pushforward (fst X X).left).rightDerived q).obj
        ((Scheme.Modules.pullback (snd X X).left).obj L) ≅
      (Scheme.Modules.pullback X.hom).obj
        (((Scheme.Modules.pushforward X.hom).rightDerived q).obj L) :=
  haveI := Stacks.AlgebraicGeometry.HigherDirectImageSections.isIso_baseChange X.hom X.hom
    (snd X X).left (fst X X).left (KL.isPullback_fst_snd X).flip L q
  (asIso (Stacks.AlgebraicGeometry.HigherDirectImageSections.baseChange X.hom X.hom
    (snd X X).left (fst X X).left (KL.isPullback_fst_snd X).flip.w L q)).symm

omit [IsAbelianVariety ℂ X] in
/-- `pr₂^* L ⊗ Λ ≅ μ^* L` for the Mumford bundle `Λ = μ^* L ⊗ pr₂^* L^∨`. -/
theorem nonempty_sndTensMumfordIso :
    Nonempty (tens _ ((Scheme.Modules.pullback (snd X X).left).obj L) (KL.mumfordBundle X L) ≅
      (Scheme.Modules.pullback μ[X].left).obj L) := by
  have : Stacks.Ample.IsInvertibleModule (X ⊗ X).left (KL.mumfordBundle X L) := by
    unfold KL.mumfordBundle; infer_instance
  apply KernelsDet.nonempty_iso_of_cls_eq
  rw [KernelsDet.cls_tens]
  unfold KL.mumfordBundle
  rw [KernelsDet.cls_tens, ← schemePullbackClass_cls (snd X X).left L,
    ← schemePullbackClass_cls μ[X].left L,
    ← schemePullbackClass_cls (snd X X).left (Stacks.Duality.dualModule L), cls_dualModule_deg,
    DualCurveInfinite.spc_neg]
  abel

/-- `Φ₀^q(L) ≅ π^* R^q π_* L` for the Mumford kernel: the kernel turns `pr₂^* L` into `μ^* L`, the
shear turns `μ^* L` back into `pr₂^* L` over `pr₁`, and flat base change does the rest. -/
theorem nonempty_phi0_iso (q : ℕ) :
    Nonempty ((Phi0 X (KL.mumfordBundle X L) q).obj L ≅
      (Scheme.Modules.pullback X.hom).obj
        (((Scheme.Modules.pushforward X.hom).rightDerived q).obj L)) := by
  obtain ⟨e⟩ := nonempty_sndTensMumfordIso L
  exact ⟨((Stacks.DerivedIndexing.rightDerivedIso
        (Scheme.Modules.pushforward (fst X X).left) q).app _).symm ≪≫
    ((Scheme.Modules.pushforward (fst X X).left).rightDerived q).mapIso e ≪≫
    rightDerivedMuIso X L q ≪≫ rightDerivedFstSndIso L q⟩

include hdim in
/-- **`Φ^q(L) = 0` for `q > 0`** (the half of (Sh) that the degree bound needs at `q = 1`). -/
theorem isZero_thetaFunctor_self (hamp : Scheme.Modules.IsAmple X.left L) (q : ℕ) (hq : 0 < q) :
    IsZero ((thetaFunctor L N q).obj L) := by
  obtain ⟨e⟩ := nonempty_phi0_iso L q
  exact isZero_thetaFunctor_of_isZero_Phi0 L N q
    (((Scheme.Modules.pullback X.hom).map_isZero
      (KL.isZero_rightDerived_hom X L hdim hamp q hq)).of_iso e)

include hdim in
/-- **`Φ⁰(L) ≅ 𝒪^{h⁰(L)} ⊗ N`**. -/
theorem nonempty_thetaFunctor_zero_self_iso (hamp : Scheme.Modules.IsAmple X.left L) :
    Nonempty ((thetaFunctor L N 0).obj L ≅ tens X.left (trivialSheaf X.left (hi X L 0)) N) := by
  obtain ⟨e⟩ := nonempty_phi0_iso L 0
  obtain ⟨c, ⟨e'⟩⟩ := KL.exists_pushforward_iso_trivial X L
  rw [KL.hi_zero_eq_of_iso X L hdim hamp c e']
  have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} N 1
  exact ⟨(phiTwistIso X (KL.mumfordBundle X L) N 0).app L ≪≫
    (tensorRightInvertible X.left N).mapIso (e ≪≫
      (Scheme.Modules.pullback X.hom).mapIso
        ((Scheme.Modules.pushforward X.hom).rightDerivedZeroIsoSelf.app L ≪≫ e') ≪≫
      SheafOfModules.pullbackObjFreeIso X.hom.toRingCatSheafHom (Fin c))⟩

end Sh

section Free

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]

/-- `rk` and `deg_H` of `F(𝒪^k)` for an additive functor `F` with coherent values. -/
theorem rk_degH_obj_trivialSheaf (F : X.left.Modules ⥤ X.left.Modules) [F.Additive]
    (hF : ∀ G : X.left.Modules, G.IsCoherent → (F.obj G).IsCoherent) (k : ℕ) :
    rk X (F.obj (trivialSheaf X.left k)) = k * rk X (F.obj (structureModule X.left)) ∧
      degH X L (F.obj (trivialSheaf X.left k)) =
        k * degH X L (F.obj (structureModule X.left)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hU := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left
  induction k with
  | zero =>
    have hz := F.map_isZero (isZero_trivialSheaf_zero X.left)
    have hc := hF _ (trivialSheaf_isCoherent _ 0)
    refine ⟨?_, ?_⟩
    · rw [rk_eq_zero_of_isZero hz]; simp
    · rw [degH_eq_zero_of_isZero L hz hc]; simp
  | succ k ih =>
    let e := trivialSheafSuccIso X.left k
    let S₁ := ShortComplex.mk (biprod.inl : structureModule X.left ⟶ _)
      (biprod.snd : _ ⟶ trivialSheaf X.left k) (by simp)
    let S₂ := ShortComplex.mk (biprod.inl ≫ e.inv) (e.hom ≫ biprod.snd) (by simp)
    have hS₂ : S₂.ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := S₁) (S₂ := S₂) (Iso.refl _) e.symm (Iso.refl _)
          (by simp [S₁, S₂]) (by simp [S₁, S₂]))
        (show S₁.ShortExact from (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact)
    have hsp : S₂.Splitting := ShortComplex.Splitting.ofExactOfRetraction S₂ hS₂.exact
      (e.hom ≫ biprod.fst) (by simp [S₂]) hS₂.epi_g
    have hS₃ : (S₂.map F).ShortExact := (hsp.map F).shortExact
    have hc := trivialSheaf_isCoherent X.left
    have hr := rankAdditive X _ hS₃ (hF _ hU) (hF _ (hc (k + 1))) (hF _ (hc k))
    have hd := degH_add_of_shortExact L hS₃ (hF _ hU) (hF _ (hc (k + 1))) (hF _ (hc k)) hr
    change rk X (F.obj (trivialSheaf X.left (k + 1))) =
      rk X (F.obj (structureModule X.left)) + rk X (F.obj (trivialSheaf X.left k)) at hr
    change degH X L (F.obj (trivialSheaf X.left (k + 1))) =
      degH X L (F.obj (structureModule X.left)) + degH X L (F.obj (trivialSheaf X.left k)) at hd
    refine ⟨?_, ?_⟩
    · rw [hr, ih.1]; ring
    · rw [hd, ih.2]; push_cast; ring

end Free

section Curve

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
  [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]

include hdim in
/-- **(I2)** `0 ⟶ 𝒪_X ⟶ V ⟶ i_* 𝒪_C(K) ⟶ 0` with `V ≅ L`: multiplication by the section `t`,
its cokernel `i_* i^* L` (Stacks), and adjunction `i^* L ≅ 𝒪_C(K)`. -/
theorem exists_sectionSequence (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hK : IsCanonicalDivisor (curveOf X L t) K) :
    ∃ (V : X.left.Modules) (_ : V ≅ L) (f₂ : structureModule X.left ⟶ V)
      (g₂ : V ⟶ pushedLineBundle L t K) (w₂ : f₂ ≫ g₂ = 0),
      (ShortComplex.mk f₂ g₂ w₂).ShortExact := by
  let _ : MonoidalCategory X.left.Modules :=
    Stacks.SheafOfModules.sheafTensorMonoidal X.left.sheaf.obj X.left.ringCatSheaf.property
  obtain ⟨hMi, hcl⟩ := divisorClass_canonical_eq_restriction X hdim L hamp n hh0 t K hK
  obtain ⟨ε⟩ : Nonempty ((Scheme.Modules.pullback (curveι L t)).obj L ≅ lineBundle L t K) :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hMi
      (Stacks.Picard.picardRepresentative _ (divisorClass (curveOf X L t) K)).property).1
      (hcl.trans (Stacks.Picard.classOf_picardRepresentative _ _).symm)
  have ht0 := ne_zero_of_isCurve X L hdim t
  obtain ⟨σ, rfl⟩ : ∃ σ : L.sections, σ.eval (op ⊤) = t :=
    ⟨_, Stacks.SheafOfModules.sectionsOfTop_eval_top L t⟩
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.presheaf X.left.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ L
      ‹Stacks.Ample.IsInvertibleModule X.left L›
  have hLag : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hLst
  have hreg : Mono (L.unitHomEquiv.symm σ) := isRegularSection_of_eval_top_ne_zero L σ ht0
  have hm : Mono (Tor.tw L σ (structureModule X.left)) := by
    have h1 : Tor.tw L σ (structureModule X.left) = L.unitHomEquiv.symm σ ≫ (λ_ L).inv :=
      MonoFree.tw_unit_eq (𝒞 := X.left.Modules) (L.unitHomEquiv.symm σ)
    rw [h1]
    exact MonoFree.mono_comp_lambda_inv (𝒞 := X.left.Modules) _ hreg
  obtain ⟨e, -⟩ := Tor.exists_cokernelIso_tw L σ (structureModule X.left)
  obtain ⟨w, hS⟩ := CanSeq.shortExact_cokernel_iso _ hm
    (e ≪≫ (Scheme.Modules.pushforward (curveι L (σ.eval (op ⊤)))).mapIso
      ((Scheme.Modules.pullback (curveι L (σ.eval (op ⊤)))).mapIso (λ_ L) ≪≫ ε))
  exact ⟨_, λ_ L, _, _, w, hS⟩

variable (hamp : Scheme.Modules.IsAmple X.left L)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
  (n : ℕ) (hg : genus (curveOf X L t) = n + 1)
  (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
  (hKc : IsCanonicalDivisor (curveOf X L t) K) (h2 : h0 (curveOf X L t) D = 2)
  (hdeg : divDeg D = n)

omit [GrpObj X] [IsAbelianVariety ℂ X] [Stacks.Ample.IsInvertibleModule X.left L] in
include hg hKc h2 hdeg in
/-- A nonzero `𝒪_C(D) ⟶ 𝒪_C(K)` on the curve, from `h⁰(K - D) = 2`. -/
theorem exists_lineBundle_hom_ne_zero :
    ∃ φ : lineBundle L t D ⟶ lineBundle L t K, φ ≠ 0 := by
  let C := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
  have hA := DualCurveInfinite.isInvertibleModule_lineBundle L t D
  have hB := DualCurveInfinite.isInvertibleModule_lineBundle L t K
  have hR := DualCurveInfinite.isInvertibleModule_lineBundle L t (K - D)
  have hAf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (lineBundle L t D) :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{0, 0, 0} _ 1
  have hAd : Stacks.Ample.IsInvertibleModule C (Stacks.Duality.dualModule (lineBundle L t D)) :=
    instIsInvertibleModuleDualModule (X := Over.mk (curveOf X L t)) (lineBundle L t D)
  have hcd : cls (Stacks.Duality.dualModule (lineBundle L t D)) = -cls (lineBundle L t D) :=
    cls_dualModule_deg (X := Over.mk (curveOf X L t)) (lineBundle L t D)
  have hP : Stacks.Ample.IsInvertibleModule C ((Scheme.Modules.pullback (𝟙 C)).obj
      (Stacks.Duality.dualModule (lineBundle L t D))) :=
    KernelsDet.isInvertibleModule_of_iso (A := Stacks.Duality.dualModule (lineBundle L t D))
      ((Scheme.Modules.pullbackId C).app (Stacks.Duality.dualModule (lineBundle L t D))).symm
  have hcp : cls ((Scheme.Modules.pullback (𝟙 C)).obj
      (Stacks.Duality.dualModule (lineBundle L t D))) =
      cls (Stacks.Duality.dualModule (lineBundle L t D)) :=
    KernelsDet.cls_congr
      ((Scheme.Modules.pullbackId C).app (Stacks.Duality.dualModule (lineBundle L t D)))
  obtain ⟨e⟩ : Nonempty (tens C (lineBundle L t K) ((Scheme.Modules.pullback (𝟙 C)).obj
      (Stacks.Duality.dualModule (lineBundle L t D))) ≅ lineBundle L t (K - D)) := by
    apply KernelsDet.nonempty_iso_of_cls_eq
    have hcl : ∀ E : ClosedPoint C →₀ ℤ,
        (haveI := DualCurveInfinite.isInvertibleModule_lineBundle L t E
        cls (lineBundle L t E)) = divisorClass (curveOf X L t) E :=
      fun E => Stacks.Picard.classOf_picardRepresentative _ _
    rw [KernelsDet.cls_tens, hcp, hcd, hcl K, hcl D, hcl (K - D), map_sub, sub_eq_add_neg]
  have hpos : ∀ (q : C ⟶ Spec (.of ℂ)) (_ : q = curveOf X L t), 0 < Module.finrank ℂ
      (cohomologyOverField ℂ q (Scheme.Modules.tensorProductModule _ (lineBundle L t K)
        ((Scheme.Modules.pullback (𝟙 C)).obj
          (Stacks.Duality.dualModule (lineBundle L t D)))) 0) := by
    rintro q rfl
    have h1 := finrank_cohomologyOverField_eq_of_iso ℂ (curveOf X L t) e 0
    have h2' := (DualCurveInfinite.finrank_lineBundle_residual L t n hg D K hKc h2 hdeg).1
    change 0 < Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
      (tens C (lineBundle L t K) ((Scheme.Modules.pullback (𝟙 C)).obj
        (Stacks.Duality.dualModule (lineBundle L t D)))) 0)
    omega
  have : IsProper (𝟙 C ≫ curveOf X L t) := by rw [Category.id_comp]; infer_instance
  obtain ⟨φ, hφ⟩ := exists_ne_zero_of_finrank_pos (𝟙 C) (curveOf X L t) (lineBundle L t D)
    (Stacks.Duality.dualModule (lineBundle L t D)) hAf (Iso.refl _) (lineBundle L t K)
    (hpos _ (Category.id_comp _))
  refine ⟨φ ≫ ((Scheme.Modules.pushforwardId C).app (lineBundle L t K)).hom, fun h0 => hφ ?_⟩
  have h1 := congrArg (· ≫ ((Scheme.Modules.pushforwardId C).app (lineBundle L t K)).inv) h0
  simpa using h1

include hdim hamp hNS hg hKc h2 hdeg in
/-- **(I1)** `0 ⟶ i_* 𝒪_C(D) ⟶ i_* 𝒪_C(K) ⟶ T ⟶ 0` with `T` coherent, of zero-dimensional
support and `χ(T) = n`. -/
theorem exists_curveSequence :
    ∃ (f₁ : pushedLineBundle L t D ⟶ pushedLineBundle L t K) (_ : Mono f₁),
      (cokernel f₁).IsCoherent ∧
        topologicalKrullDim (_root_.SheafOfModules.supp (cokernel f₁)) ≤ 0 ∧
        chi X (cokernel f₁) = n := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨φ, hφ⟩ := exists_lineBundle_hom_ne_zero L t n hg D K hKc h2 hdeg
  let C := (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
  have ht0 := ne_zero_of_isCurve X L hdim t
  have hint : IsIntegral C := KInv.isIntegral_zeroScheme L hamp hNS hdim t ht0
  have hA := DualCurveInfinite.isInvertibleModule_lineBundle L t D
  have hB := DualCurveInfinite.isInvertibleModule_lineBundle L t K
  have hint' : IsIntegral (Over.mk (curveOf X L t)).left := hint
  have hln : IsLocallyNoetherian (Over.mk (curveOf X L t)).left :=
    ‹IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme›
  have hA' : Stacks.Ample.IsInvertibleModule (Over.mk (curveOf X L t)).left
    (lineBundle L t D) := hA
  have hB' : Stacks.Ample.IsInvertibleModule (Over.mk (curveOf X L t)).left
    (lineBundle L t K) := hB
  obtain ⟨hAc, hAtf, hA1⟩ :=
    KernelsPicZero.invertible_basics (X := Over.mk (curveOf X L t)) (lineBundle L t D)
  obtain ⟨hBc, hBtf, -⟩ :=
    KernelsPicZero.invertible_basics (X := Over.mk (curveOf X L t)) (lineBundle L t K)
  have hmono : Mono φ := KernelsPicZero.mono_of_ne_zero_of_rk_one
    (X := Over.mk (curveOf X L t)) hAc hAtf hA1 hBc hBtf φ hφ
  have := Functor.preservesMonomorphisms_of_adjunction
    (Scheme.Modules.pullbackPushforwardAdjunction (curveι L t))
  let f₁ : pushedLineBundle L t D ⟶ pushedLineBundle L t K :=
    (Scheme.Modules.pushforward (curveι L t)).map φ
  have hf : Mono f₁ := Functor.map_mono _ φ
  have hDc := pushedCoherent X L t D
  have hKc' := pushedCoherent X L t K
  have hTc : (cokernel f₁).IsCoherent :=
    @SheafOfModules.cokernel_isCoherent _ _ _ _ _ hDc hKc' f₁
  have hnz : ¬ IsZero (pushedLineBundle L t D) :=
    CanSeq.not_isZero_pushforward (curveι L t) (lineBundle L t D)
  have hdimT := curveQuotientZeroDim X L t K _ f₁ hf hDc hnz
  have hS : (ShortComplex.mk f₁ (cokernel.π f₁) (cokernel.condition f₁)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f₁ }
  have hχ := chi_add_of_shortExact hS hDc hKc' hTc
  dsimp only at hχ
  rw [chi_pushedLineBundle, chi_pushedLineBundle, hKc.1, hdeg, hg] at hχ
  refine ⟨f₁, hf, hTc, hdimT, ?_⟩
  push_cast at hχ
  linarith

end Curve

section Main

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  (hdim : topologicalKrullDim X.left = 2)
  (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L]
  (N : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left N]

/-- **Named: the transform of a sheaf of finite length.** For `T` coherent with zero-dimensional
support, `Φ⁰(T)` has rank at most `χ(T)` (the length of `T`) and `deg_H Φ⁰(T) ≤ 0`. -/
def FiniteLengthTransform : Prop :=
  ∀ T : X.left.Modules, T.IsCoherent →
    topologicalKrullDim (_root_.SheafOfModules.supp T) ≤ 0 →
    (rk X ((thetaFunctor L N 0).obj T) : ℤ) ≤ chi X T ∧
      degH X L ((thetaFunctor L N 0).obj T) ≤ 0

include hdim in
/-- **`deg_H 𝒯 ≤ 2n²`** for the pencil, from `FiniteLengthTransform`. -/
theorem degH_thetaSheaf_pencil_le (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (hN : cls N + cls L ∈ Faltings.picZero ℂ X)
    (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (hg : genus (curveOf X L t) = n + 1)
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hd : divDeg D = n) (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (h2 : h0 (curveOf X L t) D = 2)
    (s : Fin 2 → (pushedLineBundle L t D).sections) (hepi : Epi (evalMap _ s))
    (h0 : IsZero ((Phi0 X (KL.mumfordBundle X L) 0).obj (pushedLineBundle L t D)))
    (a₀ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (ha : hi X (tens X.left (lmDual _ s) (fibreBundle L a₀)) 2 = 0)
    (hF : FiniteLengthTransform L N) :
    degH X L (thetaSheaf L N (pushedLineBundle L t D) s) ≤ 2 * (n : ℤ) ^ 2 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  have hin : hi X L 0 = n := hh0
  obtain ⟨V, eV, f₂, g₂, w₂, h₂⟩ := exists_sectionSequence hdim L t hamp n hh0 K hKc
  obtain ⟨f₁, hf₁, hTc, hTd, hTχ⟩ := exists_curveSequence hdim L t hamp hNS n hg D K hKc h2 hd
  obtain ⟨hTr, hTdeg⟩ := hF _ hTc hTd
  have hLc : L.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left L
  have hVc : V.IsCoherent := by
    have := isWeakSerreClass_coherentModules X.left
    exact ObjectProperty.prop_of_iso (P := fun P : X.left.Modules => P.IsCoherent) eV.symm hLc
  -- `W = 𝒪^n ⊗ N ≅ Φ⁰(L)`
  obtain ⟨e0⟩ := nonempty_thetaFunctor_zero_self_iso hdim L N hamp
  rw [hin] at e0
  have hFc : ∀ G : X.left.Modules, G.IsCoherent →
      ((tensorRightInvertible X.left N).obj G).IsCoherent := fun G _ =>
    haveI := isInvertible_of_rankOne N
    SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X.left G N
  obtain ⟨hWr, hWd⟩ := rk_degH_obj_trivialSheaf L (tensorRightInvertible X.left N) hFc n
  change rk X (tens X.left (trivialSheaf X.left n) N) =
    n * rk X (tens X.left (structureModule X.left) N) at hWr
  change degH X L (tens X.left (trivialSheaf X.left n) N) =
    n * degH X L (tens X.left (structureModule X.left) N) at hWd
  have hU : Stacks.Ample.IsInvertibleModule X.left (tens X.left (structureModule X.left) N) :=
    KernelsDet.isInvertibleModule_of_iso (KL.unitTensIso X.left N).symm
  have hUcls : cls (tens X.left (structureModule X.left) N) - (-1 : ℤ) • cls L ∈
      Faltings.picZero ℂ X := by
    rw [KernelsDet.cls_congr (KL.unitTensIso X.left N), neg_one_zsmul, sub_neg_eq_add]
    exact hN
  have hUd := degH_eq_of_cls hdim L hamp hNS _ (-1) hUcls
  have hUr := (KernelsPicZero.invertible_basics (tens X.left (structureModule X.left) N)).2.2
  have hWc : (tens X.left (trivialSheaf X.left n) N).IsCoherent :=
    hFc _ (trivialSheaf_isCoherent X.left n)
  let ej : tens X.left (trivialSheaf X.left n) N ≅ (thetaFunctor L N 0).obj V :=
    e0.symm ≪≫ (thetaFunctor L N 0).mapIso eV.symm
  have hj : Mono ej.hom := CanSeq.mono_iso_hom ej
  have hV1 : IsZero ((thetaFunctor L N 1).obj V) :=
    (isZero_thetaFunctor_self hdim L N hamp 1 one_pos).of_iso ((thetaFunctor L N 1).mapIso eV)
  have hS₁ : (ShortComplex.mk f₁ (cokernel.π f₁) (cokernel.condition f₁)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f₁ }
  have hmain := degH_thetaSheaf_le_of_sequences hdim L N hamp n hn hh0 hNS
    (pushedCoherent X L t D) s hepi (pushedSuppDim L t D)
    (rk_thetaSheaf_eq_zero hdim L N (pushedCoherent X L t D) s a₀ ha)
    (isZero_thetaFunctor_of_isZero_Phi0 L N 0 h0) hVc (pushedCoherent X L t K) hTc
    f₂ g₂ w₂ h₂ f₁ (cokernel.π f₁) (cokernel.condition f₁) hS₁ hV1 hWc ej.hom (-(2 * (n : ℤ) ^ 2))
    (by
      rw [hWr, hUr, mul_one]
      rw [hTχ] at hTr
      exact_mod_cast hTr)
    (by
      rw [hWd, hUd, hχ]
      apply le_of_eq
      ring)
    hTdeg
  linarith

end Main

end AbelianPetri.Spectral.Theta
