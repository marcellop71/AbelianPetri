/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLVanish
import StacksFrontier.LinearAlgebra.Matrix.MinorIdealRank

/-!
# `KernelDimDualNumbers`: constant rank over a reduced base is constant to first order

`rk d(φ) = a - m` at every `ℂ`-point, so the `(a - m + 1)`-minors of `d` vanish at every `ℂ`-point,
hence in `A` (`eq_zero_of_forall_algHom`: Nullstellensatz, `A` reduced). Over `ℂ[ε]` along `ψ`,
`E = D₀ + ε D₁` has no nonzero `(r+1)`-minor with `rk D₀ = r`; then `D₁ (ker D₀) ⊆ im D₀`
(`exists_fst_mulVec_eq_snd`): otherwise replacing a column of `E` by `E x₀ = ε D₁ x₀` gives a
nonzero `(r+1)`-minor. Hence `dim ker (D₀ + ε D₁) = 2 dim ker D₀`.
-/

open Matrix

namespace AbelianPetri
namespace Sard
namespace KerDim

/-- **Nullstellensatz**: on a reduced algebra of finite type over `ℂ`, a function vanishing at
every `ℂ`-point is zero. -/
theorem eq_zero_of_forall_algHom {A : Type} [CommRing A] [Algebra ℂ A] [IsReduced A]
    [Algebra.FiniteType ℂ A] (x : A) (h : ∀ φ : A →ₐ[ℂ] ℂ, φ x = 0) : x = 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  have hj : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out ‹_› Ideal.isRadical_bot
  rw [← Ideal.mem_bot, ← hj, Ideal.jacobson, Ideal.mem_sInf]
  rintro J ⟨-, hJ⟩
  let := Ideal.Quotient.field J
  have : Module.Finite ℂ (A ⧸ J) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ J)
  have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ J)
  let e : ℂ ≃ₐ[ℂ] A ⧸ J := AlgEquiv.ofBijective (Algebra.ofId ℂ _) bij
  have := h ((e.symm : A ⧸ J →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ J))
  simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff _ e.symm.injective).1 this)

theorem minorIdeal_transpose_le {R : Type*} [CommRing R] {l o : Type*} (A : Matrix l o R)
    (r : ℕ) : _root_.minorIdeal Aᵀ r ≤ _root_.minorIdeal A r := by
  unfold _root_.minorIdeal
  rw [Ideal.span_le]
  rintro x ⟨f, g, rfl⟩
  rw [← transpose_submatrix, det_transpose]
  exact Ideal.subset_span ⟨g, f, rfl⟩

theorem minorIdeal_transpose {R : Type*} [CommRing R] {l o : Type*} (A : Matrix l o R) (r : ℕ) :
    _root_.minorIdeal Aᵀ r = _root_.minorIdeal A r := by
  refine le_antisymm (minorIdeal_transpose_le A r) ?_
  have := minorIdeal_transpose_le Aᵀ r
  rwa [transpose_transpose] at this

/-- Right multiplication by a square matrix does not enlarge the ideal of minors. -/
theorem minorIdeal_mul_right_le {R : Type*} [CommRing R] {l o : Type*} [Fintype o]
    (A : Matrix l o R) (M : Matrix o o R) (r : ℕ) :
    _root_.minorIdeal (A * M) r ≤ _root_.minorIdeal A r := by
  rw [← minorIdeal_transpose (A * M), ← minorIdeal_transpose A, transpose_mul]
  exact minorIdeal_mul_le _ _ _

/-- `rk d(φ) = a - dim ker d(φ)`. -/
theorem rank_add_finrank_ker {a b : ℕ} (B : Matrix (Fin b) (Fin a) ℂ) :
    B.rank + Module.finrank ℂ (LinearMap.ker B.mulVecLin) = a := by
  have := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rwa [Module.finrank_fin_fun] at this

/-- The minors of size `a - m + 1` vanish. -/
theorem minorIdeal_eq_bot {A : Type} [CommRing A] [Algebra ℂ A] [IsReduced A]
    [Algebra.FiniteType ℂ A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A) (m : ℕ)
    (hφ : ∀ φ : A →ₐ[ℂ] ℂ, Module.finrank ℂ (LinearMap.ker (d.map φ).mulVecLin) = m) :
    _root_.minorIdeal d (a - m + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  refine eq_zero_of_forall_algHom x fun φ => ?_
  have hr := rank_add_finrank_ker (d.map φ)
  rw [hφ φ] at hr
  have h1 : _root_.minorIdeal (d.map (φ : A →+* ℂ)) (a - m + 1) = ⊥ := by
    rcases Ideal.eq_bot_or_top (_root_.minorIdeal (d.map (φ : A →+* ℂ)) (a - m + 1)) with h | h
    · exact h
    · exfalso
      rw [StacksDraft.MinorRank.minorIdeal_eq_top_iff_le_rank] at h
      change a - m + 1 ≤ (d.map φ).rank at h
      omega
  have h2 : (φ : A →+* ℂ) x ∈ _root_.minorIdeal (d.map (φ : A →+* ℂ)) (a - m + 1) := by
    rw [StacksDraft.MinorRank.minorIdeal_map]
    exact Ideal.mem_map_of_mem _ hx
  rw [h1, Ideal.mem_bot] at h2
  exact h2

set_option maxRecDepth 8000 in
open TrivSqZeroExt in
/-- **`D₁ (ker D₀) ⊆ im D₀`** when `E = D₀ + ε D₁` has no nonzero `(r+1)`-minor and `rk D₀ = r`. -/
theorem exists_fst_mulVec_eq_snd {a b r : ℕ} (E : Matrix (Fin b) (Fin a) (DualNumber ℂ))
    (hE : _root_.minorIdeal E (r + 1) = ⊥) (hr : (E.map fst).rank = r)
    (x0 : Fin a → ℂ) (hx0 : (E.map fst) *ᵥ x0 = 0) :
    ∃ x1 : Fin a → ℂ, (E.map fst) *ᵥ x1 = (E.map snd) *ᵥ x0 := by
  classical
  by_contra hne
  push Not at hne
  generalize hy : (E.map snd) *ᵥ x0 = y at hne
  -- `x₀ ≠ 0`
  obtain ⟨j0, hj0⟩ : ∃ j0, x0 j0 ≠ 0 := by
    by_contra h
    push Not at h
    have : x0 = 0 := funext h
    subst this
    rw [mulVec_zero] at hy
    exact hne 0 (by rw [mulVec_zero, hy])
  -- `G = D₀` with column `j₀` replaced by `y` has rank `r + 1`
  let G := updateCol (E.map fst) j0 y
  have hle : LinearMap.range (E.map fst).mulVecLin ≤ LinearMap.range G.mulVecLin := by
    rintro v ⟨u, rfl⟩
    refine ⟨u - (u j0 / x0 j0) • x0, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply]
    have h1 : G *ᵥ (u - (u j0 / x0 j0) • x0) = (E.map fst) *ᵥ (u - (u j0 / x0 j0) • x0) := by
      ext i
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = j0
      · subst hj
        simp [G, div_mul_cancel₀ _ hj0]
      · simp [G, updateCol_ne hj]
    rw [h1, mulVec_sub, mulVec_smul, hx0, smul_zero, sub_zero]
  have hlt : LinearMap.range (E.map fst).mulVecLin < LinearMap.range G.mulVecLin := by
    refine IsConcreteLE.lt_iff_le_and_exists.2
        ⟨hle, y, LinearMap.mem_range.2 ⟨Pi.single j0 1, ?_⟩, ?_⟩
    · rw [mulVecLin_apply, mulVec_single_one]
      ext i
      simp [G]
    · intro hm
      obtain ⟨x1, hx1⟩ := LinearMap.mem_range.1 hm
      exact hne x1 hx1
  have hrkG : r + 1 ≤ G.rank := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    change r + 1 ≤ Module.finrank ℂ (LinearMap.range G.mulVecLin)
    rw [← hr]
    exact this
  -- a nonzero `(r+1)`-minor of `G`
  have htop := (StacksDraft.MinorRank.minorIdeal_eq_top_iff_le_rank G (r + 1)).2 hrkG
  obtain ⟨f, g, hfg⟩ : ∃ (f : Fin (r + 1) → Fin b) (g : Fin (r + 1) → Fin a),
      (G.submatrix f g).det ≠ 0 := by
    by_contra h
    push Not at h
    have : _root_.minorIdeal G (r + 1) ≤ ⊥ := by
      unfold _root_.minorIdeal
      rw [Ideal.span_le]
      rintro x ⟨f, g, rfl⟩
      rw [SetLike.mem_coe, h f g]; exact Submodule.zero_mem _
    rw [htop] at this
    exact top_ne_bot (le_bot_iff.1 this)
  -- `F = E · M` is `E` with column `j₀` replaced by `E x₀ = ε y`
  let M : Matrix (Fin a) (Fin a) (DualNumber ℂ) := updateCol 1 j0 (fun j => inl (x0 j))
  let F : Matrix (Fin b) (Fin a) (DualNumber ℂ) := updateCol E j0 (fun i => inr (y i))
  have hF : E * M = F := by
    refine Matrix.ext fun i k => ?_
    rw [mul_apply]
    by_cases hk : k = j0
    · subst hk
      simp only [M, F, updateCol_self]
      have h1 := congrFun hx0 i
      have h2 := congrFun hy i
      simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at h1 h2
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [fst_sum, h1]
      · simp only [snd_sum, snd_mul, fst_inl, snd_inl, smul_zero, zero_add, snd_inr, ← h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm]
    · simp [M, F, updateCol_ne hk, one_apply]
  have hFmin : _root_.minorIdeal F (r + 1) = ⊥ := by
    rw [← hF]
    exact le_bot_iff.1 (hE ▸ minorIdeal_mul_right_le E M (r + 1))
  have hF0 : (F.submatrix f g).det = 0 := by
    have : (F.submatrix f g).det ∈ _root_.minorIdeal F (r + 1) := Ideal.subset_span ⟨f, g, rfl⟩
    rwa [hFmin, Ideal.mem_bot] at this
  -- `F = H · diag(c)`, `H` = `E` with column `j₀` replaced by `y`, `c = (1, …, ε, …, 1)`
  let H : Matrix (Fin b) (Fin a) (DualNumber ℂ) := updateCol E j0 (fun i => inl (y i))
  let c : Fin a → DualNumber ℂ := Function.update 1 j0 DualNumber.eps
  have hFH : F.submatrix f g = H.submatrix f g * diagonal (fun k => c (g k)) := by
    refine Matrix.ext fun i k => ?_
    rw [mul_diagonal]
    by_cases hk : g k = j0
    · simp only [submatrix_apply, F, H, c, hk, updateCol_self, Function.update_self]
      change _ = inl (y (f i)) * TrivSqZeroExt.inr 1
      rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
    · simp only [submatrix_apply, F, H, c, updateCol_ne hk, Function.update_of_ne hk,
        Pi.one_apply, mul_one]
  have hdet : (F.submatrix f g).det = (H.submatrix f g).det * ∏ k, c (g k) := by
    rw [hFH, det_mul, det_diagonal]
  have hz : ((H.submatrix f g).det).fst = (G.submatrix f g).det := by
    have := RingHom.map_det (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (H.submatrix f g)
    refine this.trans (congrArg det ?_)
    ext i k
    by_cases hk : g k = j0
    · simp [H, G, hk]
    · simp [H, G, hk]
  by_cases hk : ∃ k0, g k0 = j0
  · obtain ⟨k0, hk0⟩ := hk
    by_cases hk1 : ∃ k1, k1 ≠ k0 ∧ g k1 = j0
    · obtain ⟨k1, hne1, hk1⟩ := hk1
      exact hfg (det_zero_of_column_eq hne1.symm fun i => by simp [hk0, hk1])
    · push Not at hk1
      have hprod : ∏ k, c (g k) = DualNumber.eps := by
        rw [Fintype.prod_eq_single k0 fun k hk => by
          simp [c, hk1 k hk]]
        simp [c, hk0]
      rw [hdet, hprod, mul_comm] at hF0
      exact hfg (hz ▸ (EpsSeq.eps_mul_eq_zero_iff _).1 hF0)
  · push Not at hk
    have hprod : ∏ k, c (g k) = 1 :=
      Finset.prod_eq_one fun k _ => by simp [c, hk k]
    rw [hdet, hprod, mul_one] at hF0
    exact hfg (by rw [← hz, hF0]; rfl)

/-- **`dim ker (D₀ + ε D₁) = 2 dim ker D₀`** when `D₁ (ker D₀) ⊆ im D₀`. -/
theorem finrank_ker_fromBlocks {a b : ℕ} (D0 D1 : Matrix (Fin b) (Fin a) ℂ)
    (h : ∀ x0, D0 *ᵥ x0 = 0 → ∃ x1, D0 *ᵥ x1 = D1 *ᵥ x0) :
    Module.finrank ℂ (LinearMap.ker (fromBlocks D0 0 D1 D0).mulVecLin) =
      2 * Module.finrank ℂ (LinearMap.ker D0.mulVecLin) := by
  classical
  let T := fromBlocks D0 0 D1 D0
  have hT : ∀ v : Fin a ⊕ Fin a → ℂ, v ∈ LinearMap.ker T.mulVecLin ↔
      D0 *ᵥ (v ∘ Sum.inl) = 0 ∧ D1 *ᵥ (v ∘ Sum.inl) + D0 *ᵥ (v ∘ Sum.inr) = 0 := by
    intro v
    rw [LinearMap.mem_ker, mulVecLin_apply, fromBlocks_mulVec, zero_mulVec, add_zero]
    constructor
    · intro hv
      exact ⟨funext fun i => by simpa using congrFun hv (Sum.inl i),
        funext fun i => by simpa using congrFun hv (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      funext i
      cases i <;> simp [h1, h2]
  let π : LinearMap.ker T.mulVecLin →ₗ[ℂ] (Fin a → ℂ) :=
    (LinearMap.funLeft ℂ ℂ Sum.inl).comp (LinearMap.ker T.mulVecLin).subtype
  have hπ : ∀ v, π v = v.1 ∘ Sum.inl := fun v => rfl
  have hrange : LinearMap.range π = LinearMap.ker D0.mulVecLin := by
    ext x0
    rw [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ((hT v.1).1 v.2).1
    · intro hx0
      obtain ⟨x1, hx1⟩ := h x0 hx0
      refine ⟨⟨Sum.elim x0 (-x1), (hT _).2 ⟨?_, ?_⟩⟩, ?_⟩
      · simpa using hx0
      · simp [mulVec_neg, hx1]
      · rw [hπ]
        exact Sum.elim_comp_inl _ _
  let κ : LinearMap.ker π →ₗ[ℂ] (Fin a → ℂ) :=
    (LinearMap.funLeft ℂ ℂ Sum.inr).comp
      ((LinearMap.ker T.mulVecLin).subtype.comp (LinearMap.ker π).subtype)
  have hκ : ∀ v, κ v = v.1.1 ∘ Sum.inr := fun v => rfl
  have hl : ∀ v : LinearMap.ker π, v.1.1 ∘ Sum.inl = 0 := fun v => by
    rw [← hπ]
    exact v.2
  have hκinj : Function.Injective κ := by
    intro v w hvw
    rw [hκ, hκ] at hvw
    have hv := hl v
    have hw := hl w
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    cases i with
    | inl i => exact (congrFun hv i).trans (congrFun hw i).symm
    | inr i => exact congrFun hvw i
  have hκrange : LinearMap.range κ = LinearMap.ker D0.mulVecLin := by
    ext x1
    rw [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      have h2 := ((hT v.1.1).1 v.1.2).2
      rw [hl v, mulVec_zero, zero_add] at h2
      exact h2
    · intro hx1
      refine ⟨⟨⟨Sum.elim 0 x1, (hT _).2 ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
      · simp
      · simpa using hx1
      · rw [LinearMap.mem_ker, hπ]
        exact Sum.elim_comp_inl _ _
      · rw [hκ]
        exact Sum.elim_comp_inr _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hrange, ← LinearMap.finrank_range_of_inj hκinj, hκrange] at hrn
  change Module.finrank ℂ (LinearMap.ker T.mulVecLin) = _
  omega

end KerDim
end Sard
end AbelianPetri


/-!
# `GrauertDualNumbers` from the extension of sections over `ℂ[ε]`

For `g : Z → Spec ℂ[ε]` flat and `G` invertible, `0 → j_* j^* G → G → j_* j^* G → 0` with `j` the
closed fibre (`EpsSeq.isIso_mulK`, `ker_eq_baseIdealSheaf'`, Stacks 0EL1), and the right map is the
adjunction unit. So `h⁰(G) = 2 h⁰(j^* G)` as soon as `H⁰(G) → H⁰(j_* j^* G)` is onto
(`finrank_eq_two_mul_of_surjective`). Pulled back along `ξ' : Spec ℂ[ε] → W`, the closed fibre is
the fibre at `w = ξ'(0)`, so `GrauertDualNumbers` follows from `SectionsExtendDualNumbers`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Algebraization
open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)

namespace AbelianPetri
namespace Sard
namespace Grauert

open EpsSeq InfBN

section General

variable {Z : Scheme.{0}} (g : Z ⟶ Spec (.of (DualNumber ℂ))) (G : Z.Modules)

/-- The closed fibre of `g`. -/
noncomputable abbrev j0 : pullback g dualClosedPoint ⟶ Z := pullback.fst g dualClosedPoint

theorem ker_j0 : IsClosedImmersion (j0 g) ∧ (j0 g).ker = Jε g ^ 1 :=
  ker_eq_baseIdealSheaf' (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
    (fun z => ⟨TrivSqZeroExt.inl z, rfl⟩) g (j0 g) (pullback.snd g dualClosedPoint)
    (IsPullback.of_hasPullback g dualClosedPoint)

/-- The restriction to the closed fibre, `G → j_* j^* G`. -/
noncomputable abbrev unitJ : G ⟶ (Scheme.Modules.pushforward (j0 g)).obj
    ((Scheme.Modules.pullback (j0 g)).obj G) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (j0 g)).unit.app G

theorem j0_comp_structure : j0 g ≫ g ≫ dualStructure = pullback.snd g dualClosedPoint := by
  rw [← Category.assoc, pullback.condition, Category.assoc, dualClosedPoint_comp_dualStructure,
    Category.comp_id]

/-- `h⁰` of `j_* N` is `h⁰` of `N` on the closed fibre. -/
noncomputable def h0PushIso [IsClosedImmersion (j0 g)] (N : (pullback g dualClosedPoint).Modules) :
    cohomologyOverField ℂ (g ≫ dualStructure) ((Scheme.Modules.pushforward (j0 g)).obj N) 0 ≅
      cohomologyOverField ℂ (pullback.snd g dualClosedPoint) N 0 :=
  (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion ℂ (j0 g) (g ≫ dualStructure) N 0).symm ≪≫
    eqToIso (by rw [j0_comp_structure])

/-- Exactness with an onto right map: `dim V₂ = dim V₁ + dim V₃`. -/
theorem finrank_eq_add_of_exact {K V₁ V₂ V₃ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₁]
    [FiniteDimensional K V₃]
    (f : V₁ →ₗ[K] V₂) (g : V₂ →ₗ[K] V₃) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    Module.finrank K V₂ = Module.finrank K V₁ + Module.finrank K V₃ := by
  have : FiniteDimensional K V₂ := Module.Finite.of_exact hfg hg
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hfg.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf, LinearMap.range_eq_top.2 hg,
    finrank_top] at hrn
  omega

/-- **`h⁰(G) = 2 h⁰(G|closed fibre)` when sections of the closed fibre extend.** -/
theorem finrank_eq_two_mul_of_surjective [Flat g] [Stacks.Ample.IsInvertibleModule Z G]
    (hsurj : Function.Surjective (cohomologyOverFieldMap ℂ (g ≫ dualStructure) (unitJ g G) 0))
    (hfin : FiniteDimensional ℂ (cohomologyOverField ℂ (pullback.snd g dualClosedPoint)
      ((Scheme.Modules.pullback (j0 g)).obj G) 0)) :
    Module.finrank ℂ (cohomologyOverField ℂ (g ≫ dualStructure) G 0) =
      2 * Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd g dualClosedPoint)
        ((Scheme.Modules.pullback (j0 g)).obj G) 0) := by
  have : G.IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule G
  have : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property G := ‹_›
  obtain ⟨hj, hker⟩ := ker_j0 g
  have := hj
  have := isIso_mulK g G
  let e1 := idealQuotientPushforwardIso (Jε g) 1 G (j0 g) hker
  have hπ : π1 g G ≫ e1.hom = unitJ g G := by
    simp only [e1, idealQuotientPushforwardIso_hom]
    exact idealQuotientPushforwardMap_π _ _ _ _ _
  let S := ShortComplex.mk (kernel.ι (C := Z.Modules) (π1 g G)) (π1 g G) (kernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel (C := Z.Modules) _
      mono_f := equalizer.ι_mono (C := Z.Modules)
      epi_g := inferInstance }
  let f0 := g ≫ dualStructure
  let N := (Scheme.Modules.pullback (j0 g)).obj G
  -- `H⁰(S.X₃) ≅ H⁰(S.X₁) ≅ H⁰(N)`
  let c3 : cohomologyOverField ℂ f0 S.X₃ 0 ≅
      cohomologyOverField ℂ (pullback.snd g dualClosedPoint) N 0 :=
    cohomologyOverFieldIso ℂ f0 e1 0 ≪≫ h0PushIso g N
  let c1 : cohomologyOverField ℂ f0 S.X₁ 0 ≅
      cohomologyOverField ℂ (pullback.snd g dualClosedPoint) N 0 :=
    cohomologyOverFieldIso ℂ f0 ((asIso (mulK g G)).symm ≪≫ e1) 0 ≪≫ h0PushIso g N
  have : FiniteDimensional ℂ (cohomologyOverField ℂ f0 S.X₃ 0) :=
    Module.Finite.equiv c3.toLinearEquiv.symm
  have : FiniteDimensional ℂ (cohomologyOverField ℂ f0 S.X₁ 0) :=
    Module.Finite.equiv c1.toLinearEquiv.symm
  obtain ⟨-, hinj, hex, -, -⟩ := exists_cohomologyOverField_longExactSequence ℂ f0 hS
  -- `H⁰(π) ≫ H⁰(e1) = H⁰(unit)` is onto and `H⁰(e1)` is injective, so `H⁰(π)` is onto
  have hsurjπ : Function.Surjective (cohomologyOverFieldMap ℂ f0 S.g 0) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (cohomologyOverFieldMap ℂ f0 e1.hom 0 y)
    refine ⟨x, ?_⟩
    have hinv : ∀ z, cohomologyOverFieldMap ℂ f0 e1.inv 0
        (cohomologyOverFieldMap ℂ f0 e1.hom 0 z) = z :=
      fun z => by
        rw [← ConcreteCategory.comp_apply, ← cohomologyOverFieldMap_comp, e1.hom_inv_id,
          cohomologyOverFieldMap_id, ConcreteCategory.id_apply]
    apply Function.LeftInverse.injective hinv
    rw [← hx, ← hπ, cohomologyOverFieldMap_comp, ConcreteCategory.comp_apply]
  have key := finrank_eq_add_of_exact
    (cohomologyOverFieldMap ℂ f0 S.f 0).hom (cohomologyOverFieldMap ℂ f0 S.g 0).hom hinj (hex 0)
    hsurjπ
  change Module.finrank ℂ (cohomologyOverField ℂ f0 G 0) = _
  rw [show Module.finrank ℂ (cohomologyOverField ℂ f0 G 0) =
      Module.finrank ℂ (cohomologyOverField ℂ f0 S.X₂ 0) from rfl, key,
    c1.toLinearEquiv.finrank_eq, c3.toLinearEquiv.finrank_eq]
  ring

end General

end Grauert

open InfBN

/-- **Sections of the closed fibre extend over `ℂ[ε]`** (named, true). For `ξ' : Spec ℂ[ε] → W` on a
reduced base with constant `h⁰ = m` on the `ℂ`-fibres, every section of `𝒜` on the closed fibre of
`P_ε = P ×_W Spec ℂ[ε]` lifts to `P_ε`: `H⁰(P_ε, 𝒜_ε) → H⁰(P_ε, j_* j^* 𝒜_ε)` is onto. This is
cohomology and base change in degree `0` (Grauert; Mumford, *Abelian varieties* §5 Cor. 2). -/
def SectionsExtendDualNumbers : Prop :=
  ∀ (W : Scheme.{0}) [IsReduced W] (s : W ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s]
    (P : Scheme.{0}) (q : P ⟶ W) [IsProper q] [Flat q] (𝒜 : P.Modules)
    [Stacks.Ample.IsInvertibleModule P 𝒜] (m : ℕ),
    (∀ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ →
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q w)
        ((Scheme.Modules.pullback (pullback.fst q w)).obj 𝒜) 0) = m) →
    ∀ ξ' : Spec (.of (DualNumber ℂ)) ⟶ W, ξ' ≫ s = dualStructure →
      Function.Surjective (cohomologyOverFieldMap ℂ (pullback.snd q ξ' ≫ dualStructure)
        ((Scheme.Modules.pullbackPushforwardAdjunction
            (pullback.fst (pullback.snd q ξ') dualClosedPoint)).unit.app
          ((Scheme.Modules.pullback (pullback.fst q ξ')).obj 𝒜)) 0)

/-- The closed fibre of `P ×_W Spec ℂ[ε]` is the fibre at `ξ'(0)`: equal `h⁰`. -/
theorem finrank_closedFibre_eq {W P : Scheme.{0}} (q : P ⟶ W) (𝒜 : P.Modules)
    (ξ' : Spec (.of (DualNumber ℂ)) ⟶ W) :
    Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd q ξ') dualClosedPoint)
        ((Scheme.Modules.pullback (Grauert.j0 (pullback.snd q ξ'))).obj
          ((Scheme.Modules.pullback (pullback.fst q ξ')).obj 𝒜)) 0) =
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q (dualClosedPoint ≫ ξ'))
        ((Scheme.Modules.pullback (pullback.fst q (dualClosedPoint ≫ ξ'))).obj 𝒜) 0) := by
  let e := pullbackLeftPullbackSndIso q ξ' dualClosedPoint
  have hsnd : pullback.snd q (dualClosedPoint ≫ ξ') =
      e.inv ≫ pullback.snd (pullback.snd q ξ') dualClosedPoint := by
    rw [Iso.eq_inv_comp, pullbackLeftPullbackSndIso_hom_snd]
  have hfst : e.hom ≫ pullback.fst q (dualClosedPoint ≫ ξ') =
      Grauert.j0 (pullback.snd q ξ') ≫ pullback.fst q ξ' :=
    pullbackLeftPullbackSndIso_hom_fst _ _ _
  let iM : (Scheme.Modules.pushforward e.inv).obj
      ((Scheme.Modules.pullback (pullback.fst q (dualClosedPoint ≫ ξ'))).obj 𝒜) ≅
      (Scheme.Modules.pullback (Grauert.j0 (pullback.snd q ξ'))).obj
          ((Scheme.Modules.pullback (pullback.fst q ξ')).obj 𝒜) :=
    ((Scheme.Modules.pullbackIsoPushforward e.symm).app _).symm ≪≫
      (Scheme.Modules.pullbackComp e.hom (pullback.fst q (dualClosedPoint ≫ ξ'))).app 𝒜 ≪≫
      (Scheme.Modules.pullbackCongr hfst).app 𝒜 ≪≫
      ((Scheme.Modules.pullbackComp (Grauert.j0 (pullback.snd q ξ'))
          (pullback.fst q ξ')).app 𝒜).symm
  rw [hsnd, (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion ℂ e.inv
      (pullback.snd (pullback.snd q ξ') dualClosedPoint) _ 0).toLinearEquiv.finrank_eq,
    finrank_cohomologyOverField_eq_of_iso ℂ _ iM 0]

/-- **`GrauertDualNumbers` from `SectionsExtendDualNumbers`.** -/
theorem grauertDualNumbers_of (h : SectionsExtendDualNumbers) : GrauertDualNumbers := by
  intro W _ s _ P q _ _ 𝒜 _ m hfib ξ' hξ
  have : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback (pullback.fst q ξ')).obj 𝒜) :=
    isInvertible_pullbackObj _ _
  have hw : (dualClosedPoint ≫ ξ') ≫ s = 𝟙 _ := by
    rw [Category.assoc, hξ, dualClosedPoint_comp_dualStructure]
  have hm := (finrank_closedFibre_eq q 𝒜 ξ').trans (hfib _ hw)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hfin := Module.finite_of_finrank_pos (hm.symm ▸ hpos)
  have := Grauert.finrank_eq_two_mul_of_surjective (pullback.snd q ξ')
    ((Scheme.Modules.pullback (pullback.fst q ξ')).obj 𝒜) (h W s P q 𝒜 m hfib ξ' hξ) hfin
  rw [this, hm]

/-- `d ⊗_ψ ℂ[ε] = D₀ + ε D₁` as a `ℂ`-linear map of `ℂ^a ⊕ ε ℂ^a`:
`x₀ + ε x₁ ↦ D₀ x₀ + ε (D₁ x₀ + D₀ x₁)`. -/
abbrev epsMatrix {A : Type} [CommRing A] [Algebra ℂ A] {a b : ℕ} (d : Matrix (Fin b) (Fin a) A)
    (ψ : A →ₐ[ℂ] DualNumber ℂ) : Matrix (Fin b ⊕ Fin b) (Fin a ⊕ Fin a) ℂ :=
  Matrix.fromBlocks (d.map fun z => (ψ z).fst) 0 (d.map fun z => (ψ z).snd)
    (d.map fun z => (ψ z).fst)

/-- **A two-term complex computing `h⁰` near a point** (named, true). Around the image of `ξ'`
there is an affine open `Spec A ⊆ W` and a matrix `d : A^a → A^b` with `H⁰(P_B, 𝒜_B) = ker(d ⊗ B)`
for every `A → B`; stated for `B = ℂ` and for `ξ'` itself. The perfect complex of `q` over an affine
base (Stacks 0B91/07VK: the Čech complex of a finite affine cover, `C ⊗ B` computes `P_B`, replaced
by finite free `K⁰ → K¹ → ⋯`; `H⁰` only sees `K⁰ → K¹`). -/
def H0TwoTermComplex : Prop :=
  ∀ (W : Scheme.{0}) [IsReduced W] (s : W ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s]
    (P : Scheme.{0}) (q : P ⟶ W) [IsProper q] [Flat q] (𝒜 : P.Modules)
    [Stacks.Ample.IsInvertibleModule P 𝒜] (ξ' : Spec (.of (DualNumber ℂ)) ⟶ W),
    ξ' ≫ s = dualStructure →
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : IsReduced A) (_ : Algebra.FiniteType ℂ A)
      (U : Spec (.of A) ⟶ W) (_ : IsOpenImmersion U) (a b : ℕ) (d : Matrix (Fin b) (Fin a) A)
      (ψ : A →ₐ[ℂ] DualNumber ℂ),
      U ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ∧
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ U = ξ' ∧
      (∀ φ : A →ₐ[ℂ] ℂ,
        Module.finrank ℂ (cohomologyOverField ℂ
          (pullback.snd q (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U))
          ((Scheme.Modules.pullback
            (pullback.fst q (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ U))).obj 𝒜) 0) =
          Module.finrank ℂ (LinearMap.ker (d.map φ).mulVecLin)) ∧
      Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd q ξ' ≫ dualStructure)
        ((Scheme.Modules.pullback (pullback.fst q ξ')).obj 𝒜) 0) =
        Module.finrank ℂ (LinearMap.ker (epsMatrix d ψ).mulVecLin)

/-- **Constant rank over a reduced base is constant to first order** (named, true; pure algebra).
For `A` reduced of finite type over `ℂ` and a matrix `d` over `A` whose kernel has dimension `m` at
every `ℂ`-point, its kernel over every `ℂ[ε]`-point has dimension `2m`. Proof: `rk d(φ) = a - m` at
every closed point, so the `(a-m+1)`-minors of `d` vanish at every closed point, hence in `A`
(Nullstellensatz, `A` reduced); writing `d ⊗_ψ ℂ[ε] = D₀ + ε D₁`, the vanishing `ε`-parts of these
minors say `D₁ (ker D₀) ⊆ im D₀`, which is `dim ker (D₀ + ε D₁) = 2 dim ker D₀`. -/
def KernelDimDualNumbers : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A] (a b : ℕ)
    (d : Matrix (Fin b) (Fin a) A) (m : ℕ),
    (∀ φ : A →ₐ[ℂ] ℂ, Module.finrank ℂ (LinearMap.ker (d.map φ).mulVecLin) = m) →
    ∀ ψ : A →ₐ[ℂ] DualNumber ℂ,
      Module.finrank ℂ (LinearMap.ker (epsMatrix d ψ).mulVecLin) = 2 * m

/-- **`GrauertDualNumbers` from the two-term complex and the linear algebra.** -/
theorem grauertDualNumbers_of_complex (hC : H0TwoTermComplex) (hK : KernelDimDualNumbers) :
    GrauertDualNumbers := by
  intro W _ s _ P q _ _ 𝒜 _ m hfib ξ' hξ
  obtain ⟨A, _, _, _, _, U, _, a, b, d, ψ, hUs, -, hφ, hε⟩ := hC W s P q 𝒜 ξ' hξ
  rw [hε, hK A a b d m (fun φ => (hφ φ).symm.trans (hfib _ ?_)) ψ]
  have h1 : CommRingCat.ofHom (algebraMap ℂ A) ≫ CommRingCat.ofHom φ.toRingHom = 𝟙 _ := by
    ext z; simp
  rw [Category.assoc, hUs, ← Spec.map_comp, h1, Spec.map_id]

end Sard
end AbelianPetri


namespace AbelianPetri
namespace Sard

/-- **`KernelDimDualNumbers` is proved.** -/
theorem kernelDimDualNumbers : KernelDimDualNumbers := by
  intro A _ _ _ _ a b d m hφ ψ
  let φ0 : A →ₐ[ℂ] ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp ψ
  have hr := KerDim.rank_add_finrank_ker (d.map φ0)
  rw [hφ φ0] at hr
  have hd := KerDim.minorIdeal_eq_bot d m hφ
  have hE : _root_.minorIdeal (d.map (ψ : A →+* DualNumber ℂ)) (a - m + 1) = ⊥ := by
    rw [StacksDraft.MinorRank.minorIdeal_map, hd, Ideal.map_bot]
  have hrk : ((d.map (ψ : A →+* DualNumber ℂ)).map TrivSqZeroExt.fst).rank = a - m := by
    change (d.map φ0).rank = a - m
    omega
  have key : ∀ x0 : Fin a → ℂ, (d.map fun z => (ψ z).fst) *ᵥ x0 = 0 →
      ∃ x1, (d.map fun z => (ψ z).fst) *ᵥ x1 = (d.map fun z => (ψ z).snd) *ᵥ x0 :=
    fun x0 hx0 => KerDim.exists_fst_mulVec_eq_snd _ hE hrk x0 hx0
  calc Module.finrank ℂ (LinearMap.ker (epsMatrix d ψ).mulVecLin)
      = 2 * Module.finrank ℂ (LinearMap.ker (d.map fun z => (ψ z).fst).mulVecLin) :=
        KerDim.finrank_ker_fromBlocks _ _ key
    _ = 2 * m := by
        rw [show (d.map fun z => (ψ z).fst) = d.map φ0 from rfl, hφ φ0]

/-- **`GrauertDualNumbers` from the two-term complex alone.** -/
theorem grauertDualNumbers_of_twoTerm (hC : H0TwoTermComplex) : GrauertDualNumbers :=
  grauertDualNumbers_of_complex hC kernelDimDualNumbers

end Sard
end AbelianPetri

/-!
# `OpenBNStratumFamily` split

* `BNStratumPoincare` (named, true): the reduced Brill–Noether stratum of `W^r_d` (`h⁰ = r + 1`,
  degree `d`, base-point free, Petri failing) in the relative Picard scheme of `𝒞_U → U`
  (`U ⊆ |L|` the smooth locus), replaced by an étale cover on which a Poincaré family `𝒜` exists,
  together with the moduli property `onto`: every failing pair `(c, D)` is a point `w` of it, with
  `𝒜|_{C_c} ≅ 𝒪(D)`. Everything `BNStratumFamily` asks except the covering clause.
* The covering clause (`BNStratumPoincare.cover`): proved, a failing curve is a failing pair.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- **The Brill–Noether stratum of the relative Picard scheme with a Poincaré family** (named,
true): `BNStratumFamily` without its covering clause, plus the moduli property `onto`. -/
structure BNStratumPoincare (b : Fin n → Γ(L, ⊤)) (r d : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  red : IsReduced W
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  proper : IsProper (pullback.snd (univQ b) p)
  flat : Flat (pullback.snd (univQ b) p)
  𝒜 : (pullback (univQ b) p).Modules
  inv : Stacks.Ample.IsInvertibleModule _ 𝒜
  /-- constant `h⁰ = r + 1` on the `ℂ`-fibres -/
  h0fibre : ∀ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ →
    Module.finrank ℂ (cohomologyOverField ℂ (pullback.snd (pullback.snd (univQ b) p) w)
      ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) p) w)).obj 𝒜) 0) = r + 1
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
      2 ≤ h0 (curveOf X L (comb X L b c)) D ∧ divDeg D < n ∧
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) ∧
      h0 (curveOf X L (comb X L b c)) D = r + 1 ∧
      ∀ jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
          pullback (univQ b) p,
        jW ≫ pullback.snd (univQ b) p = curveOf X L (comb X L b c) ≫ w →
        jW ≫ pullback.fst (univQ b) p ≫ (univCurve b).subschemeι ≫
            pullback.fst X.hom (affStr n) =
          (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι →
        Nonempty ((Scheme.Modules.pullback jW).obj 𝒜 ≅ lineBundle L (comb X L b c) D)
  /-- **moduli property**: every failing pair `(c, D)` is a point, with fibre `𝒪(D)` -/
  onto : ∀ c, IsSmoothCurveOfGenus X L (comb X L b c) (n + 1) →
    ∀ [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
      [IsCurve ℂ (curveOf X L (comb X L b c))]
      [IsLocallyNoetherian
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
      (D K : ClosedPoint
        (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L (comb X L b c)) K →
      IsBasePointFree (curveOf X L (comb X L b c)) D →
      h0 (curveOf X L (comb X L b c)) D = r + 1 → divDeg D = d →
      ¬ Function.Injective (petriMap (curveOf X L (comb X L b c)) D K) →
      ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c ∧
        ∀ jW : (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme ⟶
            pullback (univQ b) p,
          jW ≫ pullback.snd (univQ b) p = curveOf X L (comb X L b c) ≫ w →
          jW ≫ pullback.fst (univQ b) p ≫ (univCurve b).subschemeι ≫
              pullback.fst X.hom (affStr n) =
            (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subschemeι →
          Nonempty ((Scheme.Modules.pullback jW).obj 𝒜 ≅ lineBundle L (comb X L b c) D)

/-- **The covering clause**, proved: a failing curve is a failing pair, hence a point. -/
theorem BNStratumPoincare.cover {b : Fin n → Γ(L, ⊤)} {r d : ℕ}
    (F : BNStratumPoincare X L n b r d) (c : Fin n → ℂ)
    (hc : FailsWith X L n r d (comb X L b c)) :
    ∃ w : Spec (.of ℂ) ⟶ F.W, w ≫ F.s = 𝟙 _ ∧ w ≫ F.p = evalPt c := by
  obtain ⟨hs, i1, i2, i3, i4, D, K, hK, hD, hh, hdeg, hni⟩ := hc
  obtain ⟨w, hw, hwp, -⟩ := F.onto c hs D K hK hD hh hdeg hni
  exact ⟨w, hw, hwp⟩

/-- A stratum with its moduli property is a stratum with a family. -/
def BNStratumPoincare.toFamily {b : Fin n → Γ(L, ⊤)} {r d : ℕ}
    (F : BNStratumPoincare X L n b r d) : BNStratumFamily X L n b r d where
  W := F.W
  s := F.s
  ft := F.ft
  qc := F.qc
  red := F.red
  p := F.p
  hover := F.hover
  proper := F.proper
  flat := F.flat
  𝒜 := F.𝒜
  inv := F.inv
  h0fibre := F.h0fibre
  cover := F.cover
  realize := F.realize

variable (X L n) in
/-- Every stratum has its Brill–Noether stratum with a Poincaré family (named, true). -/
def ExistsBNStratumPoincare : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (BNStratumPoincare X L n b r d)

theorem existsBNStratumFamily_of (h : ExistsBNStratumPoincare X L n) :
    ExistsBNStratumFamily X L n :=
  fun b hb r d hr hd =>
    let ⟨F⟩ := h b hb r d hr hd
    ⟨F.toFamily⟩

end Sard

end AbelianPetri
