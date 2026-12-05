/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.SpecLocus
import AbelianPetri.Spectral.FibreMatrix
import AbelianPetri.Spectral.GaloisModelLocus

/-!
# The locus `C_j(N)` on `X`: lines, base change, `ℂ`-points (plan J v3, H3 and N25)

## The definition (referee of plan J v3, correction 1)

A **reference configuration** `C : Config X` is the data of plan J v3, H3, on the two charts of
`X × ℙ¹`: sheaves `G₀`, `G₁` on `X × 𝔸¹` (coordinates `l` and `l' = 1 / l`), quasi-coherent,
`G₀` of finite type, glued over `X × 𝔾_m` by `glue`, with endomorphisms `Y₀`, `Y₁` and
`Y₁ = T^{-m} Y₀` through the gluing (`Config.rel`). For `j ∈ J_x` the plan takes
`(G, Y) = (G′^j, y′)`, the eigen-quotient data of `t_{a_j}^* F^j` twisted by `P_{N_j}^∨`
(referee 5.1); this file does not construct them: `C` is arbitrary.

A **line over a ring `S`** (`Line X S`) is `Spec S[l] → X × 𝔸¹` with its punctured line
`Spec S[T, T⁻¹] → X × 𝔾_m`, compatible with both charts. `L.gluing C` is the restriction of `C`
to `L` as chart data on `ℙ¹_S` (global sections of the pull-backs), `L.specEnd C` the restricted
`Y`. For `c : Fin (dim C.m) → S`, the coefficients of a `2 × 2` matrix `N` of polynomials of
degree `≤ m` (`SpecLocus.mat`), the `N`-twisted data are
`((L.gluing C).specTwist (L.specEnd C) c).twist d`: on each chart
`coker(N ⊗ 1 - 1 ⊗ Y)` on `𝒪² ⊗ G|_L`, twisted by `𝒪(d)` (`SpecLocus.lean`). Pull-back is right
exact, so this is the restriction to `L` of `coker(N ⊗ 1 - 1 ⊗ Y)` on `𝒪² ⊗ G`.

For a `ℂ`-point `a` of `X`, `lineThrough a` is the line `{a} × ℙ¹` (`FibreLine.lineAt`) and, for
`N ∈ ℂ^M`, `M = dim C.m = 4 (m + 1)`,

  `a ∈ C_j(N) :⟺ H¹({a} × ℙ¹, coker(N ⊗ 1 - 1 ⊗ Y)|_{{a} × ℙ¹}(d)) ≠ 0` (`cLocus C N d`),

`H¹` the Čech cokernel on the two charts. It is defined for every `N`.

## Proved here

* `Line.IsBase.baseChange`: if `L'` is the base change of `L` along `S → S'`
  (`Line.IsBase`; `Line.base` constructs it), the restriction of `C` to `L'` is the base change of
  its restriction to `L` (a `LineGluing.BaseChange`: pull-back of sections, the map on the
  overlap a base change by `isBaseChange_gammaBC`); `Line.IsBase.endCompat`: it respects `Y`.
* `Line.isSpanning`, `Line.finite₀`: the restriction to a line is spanning with a finite module
  on the chart `l`; hence (`SpecLocus.lean`) `isClosed_support_H1_line`: **the support of
  `H¹` of the `N`-twisted restriction to a line over `S` is closed in `Spec S`**.
* `Line.IsBase.nontrivial_H1_iff`: **for a field point `S → K`, `H¹` of the `N(x)`-twisted fibre
  is not zero iff the point is in that support**; `nontrivial_H1_iff_of_field`: over fields the
  condition does not depend on the field.
* `lineThrough`, `cLocus` (the definition above), `mem_cLocus_iff`: for any line `L` over `S`
  whose base change along a `ℂ`-point `S → ℂ` is `{a} × ℙ¹`, `a ∈ C_j(N)` iff the point is in the
  closed support. This is goals (2) and (3) of the brief, for every affine base `S`.
* `Config.ofPencil`, `gluing_lineThrough_ofPencil` (goal (5)): for the configuration of a pencil
  (the kernels of `PencilFamily`, `glueIso`, `Y` from `PencilEnd.exists_normalForms_lmE`) the
  restriction to `{x} × ℙ¹` **is** `FibreLine.fibreGluing φ q x` (by `rfl`), so the criterion
  "`x ∈ C ⟺ H¹ ≠ 0`" of H4 is about the same object as C2.

## Not proved here

* **Goal (4)**, stated as `HasClosedLocus C d`: a closed `W ⊂ X × 𝔸^M` with
  `Locus.locus X M W N = cLocus C N d` for all `N`. The route: for each affine open
  `U = Spec A` of `X`, the line over `S_U = A ⊗ ℂ[x_1, …, x_M]` (`Spec S_U[l] → U × 𝔸¹`) with
  `c = x`, and the open immersion `ι_U : Spec S_U → X × 𝔸^M` onto `U × 𝔸^M`; put
  `W := ⋃_U ι_U (supp H¹_U)`. Missing: (a) these lines and `ι_U` (identification of
  `pullback X.hom (affStr M)` over `U` with `Spec (A ⊗ R)`); (b) `W ∩ (U × 𝔸^M) = ι_U (supp H¹_U)`,
  which by `nontrivial_H1_iff` and `nontrivial_H1_iff_of_field` reduces to: the base changes of
  the lines of `U` and `U'` to the residue field of a point of `U ∩ U'` are the same `Line`,
  with the same coefficients; (c) at a `ℂ`-point `(a, N)`, `IsBase` between the line of `U` and
  `lineThrough a` (then `mem_cLocus_iff` gives the fibre).
* The reference configurations `(G′^j, y′)` of the plan (eigen-quotients twisted by
  `P_{N_j}^∨`) and the comparison of `C_j(N)` with v2's `Comm(N_j, N)` for cyclic `N`.
* Nothing about `H⁰` (it does not commute with base change without flatness).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

namespace AbelianPetri.Spectral.SpecLocus

open LaurentPolynomial PencilFamily PencilChart PencilEnd FibreLine FibreMatrix Scheme.Modules
open Module

/-! ### Algebra: base change along a pushout square -/

section Pushout

variable {R S A B M N : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R A B]
  [IsScalarTower R S B] [Algebra.IsPushout R S A B]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [Module S N] [Module B N] [IsScalarTower A B N]
  [IsScalarTower S B N] [IsScalarTower R S N] [IsScalarTower R A N]

/-- If `B = S ⊗[R] A` and `f : M → N` is a base change of the `A`-module `M` along `A → B`, then
`f` is a base change of the `R`-module `M` along `R → S`. -/
theorem isBaseChange_of_isPushout (f : M →ₗ[A] N) (hf : IsBaseChange B f) :
    IsBaseChange S (f.restrictScalars R) := by
  refine IsBaseChange.of_equiv ((Algebra.IsPushout.cancelBaseChange R S A B M).symm ≪≫ₗ
    hf.equiv.restrictScalars S) fun x => ?_
  rw [LinearEquiv.trans_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]
  exact (hf.equiv_tmul 1 x).trans (one_smul _ _)

end Pushout

section Span

variable {B B' : Type*} [CommRing B] [CommRing B'] {σ : B →+* B'} {P P' : Type*}
  [AddCommGroup P] [Module B P] [AddCommGroup P'] [Module B' P']

/-- If the image of a semilinear map generates and every scalar of the target is in the image
of `σ` up to a power of `σ x`, every element of the target is in the image up to a power of
`σ x`. -/
theorem exists_of_span (f : P →ₛₗ[σ] P') (x : B)
    (hσ : ∀ p : B', ∃ (n : ℕ) (q : B), σ q = p * σ x ^ n)
    (h : Submodule.span B' (Set.range f) = ⊤) (z : P') :
    ∃ (n : ℕ) (a : P), f a = σ x ^ n • z := by
  have hz : z ∈ Submodule.span B' (Set.range f) := h ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    exact ⟨0, a, by rw [pow_zero, one_smul]⟩
  | zero => exact ⟨0, 0, by rw [map_zero, smul_zero]⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨n₁, a₁, e₁⟩ := h₁
    obtain ⟨n₂, a₂, e₂⟩ := h₂
    refine ⟨n₁ + n₂, x ^ n₂ • a₁ + x ^ n₁ • a₂, ?_⟩
    rw [map_add, map_smulₛₗ, map_smulₛₗ, e₁, e₂, map_pow, map_pow, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm n₂ n₁, smul_add]
  | smul p z _ hz =>
    obtain ⟨n, a, e⟩ := hz
    obtain ⟨k, q, hq⟩ := hσ p
    refine ⟨k + n, q • a, ?_⟩
    rw [map_smulₛₗ, e, hq, smul_smul, smul_smul]
    congr 1
    ring

end Span

section SpanBase

variable {S S' : Type*} [CommRing S] [CommRing S'] [Algebra S S'] {P P' : Type*}
  [AddCommGroup P] [Module (Polynomial S) P] [AddCommGroup P'] [Module (Polynomial S') P']
  [Module S' P'] [IsScalarTower S' (Polynomial S') P']

/-- If the image of a map semilinear over `S[l] → S'[l]` generates over `S'[l]`, it generates
over `S'`. -/
theorem span_base_of_span (f : P →ₛₗ[Polynomial.mapRingHom (algebraMap S S')] P')
    (hf : Submodule.span (Polynomial S') (Set.range f) = ⊤) :
    Submodule.span S' (Set.range f) = ⊤ := by
  have hX : ∀ z ∈ Submodule.span S' (Set.range f),
      (Polynomial.X : Polynomial S') • z ∈ Submodule.span S' (Set.range f) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine Submodule.subset_span ⟨(Polynomial.X : Polynomial S) • a, ?_⟩
      rw [map_smulₛₗ, Polynomial.coe_mapRingHom, Polynomial.map_X]
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul s x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ s hx
  have hp : ∀ (p : Polynomial S') (z : P'), z ∈ Submodule.span S' (Set.range f) →
      p • z ∈ Submodule.span S' (Set.range f) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      intro z hz
      rw [Polynomial.C_eq_algebraMap, algebraMap_smul]
      exact Submodule.smul_mem _ a hz
    | add p q hp hq =>
      intro z hz
      rw [add_smul]
      exact Submodule.add_mem _ (hp z hz) (hq z hz)
    | monomial n a ih =>
      intro z hz
      rw [pow_succ, ← mul_assoc, mul_comm, mul_smul]
      exact hX _ (ih z hz)
  rw [eq_top_iff]
  rintro z -
  have hz : z ∈ Submodule.span (Polynomial S') (Set.range f) := hf ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul p x _ hx => exact hp p x hx

end SpanBase

section Laurent

open scoped AlgebraMonoidAlgebra

variable {S S' : Type*} [CommRing S] [CommRing S'] [Algebra S S']

theorem algebraMap_laurent_C (s : S) :
    algebraMap (LaurentPolynomial S) (LaurentPolynomial S') (algebraMap S _ s) =
      algebraMap S' (LaurentPolynomial S') (algebraMap S S' s) := by
  rw [← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.C_eq_algebraMap]
  exact AddMonoidAlgebra.mapRingHom_single (algebraMap S S') 0 s

theorem algebraMap_laurent_T (n : ℤ) :
    algebraMap (LaurentPolynomial S) (LaurentPolynomial S') (T n) = T n :=
  (AddMonoidAlgebra.mapRingHom_single (algebraMap S S') n 1).trans
    (congrArg (AddMonoidAlgebra.single n) (map_one _))

variable {M N : Type*} [AddCommGroup M] [Module (LaurentPolynomial S) M] [Module S M]
  [IsScalarTower S (LaurentPolynomial S) M]
  [AddCommGroup N] [Module (LaurentPolynomial S') N] [Module S' N]
  [IsScalarTower S' (LaurentPolynomial S') N] [Module S N] [IsScalarTower S S' N]

/-- A map semilinear over `S[T, T⁻¹] → S'[T, T⁻¹]` is `S`-linear. -/
theorem semilinear_smul
    (f : M →ₛₗ[algebraMap (LaurentPolynomial S) (LaurentPolynomial S')] N) (s : S) (z : M) :
    f (s • z) = s • f z :=
  calc f (s • z) = f (algebraMap S (LaurentPolynomial S) s • z) := by rw [algebraMap_smul]
    _ = algebraMap (LaurentPolynomial S) (LaurentPolynomial S')
        (algebraMap S (LaurentPolynomial S) s) • f z := map_smulₛₗ f _ z
    _ = algebraMap S' (LaurentPolynomial S') (algebraMap S S' s) • f z := by
      rw [algebraMap_laurent_C]
    _ = algebraMap S S' s • f z := algebraMap_smul _ _ _
    _ = s • f z := algebraMap_smul _ _ _

/-- A base change along `S[T, T⁻¹] → S'[T, T⁻¹]` is a base change along `S → S'`. -/
theorem isBaseChange_laurent [Module (LaurentPolynomial S) N]
    [IsScalarTower (LaurentPolynomial S) (LaurentPolynomial S') N]
    [IsScalarTower S (LaurentPolynomial S) N] (f : M →ₗ[LaurentPolynomial S] N)
    (hf : IsBaseChange (LaurentPolynomial S') f) : IsBaseChange S' (f.restrictScalars S) :=
  isBaseChange_of_isPushout f hf

/-- A map `f` semilinear over `S[T, T⁻¹] → S'[T, T⁻¹]` which is `m ↦ 1 ⊗ m` up to an
isomorphism of `S'[T, T⁻¹] ⊗ M` with its target is a base change along `S → S'`. -/
theorem isBaseChange_of_tensor_equiv
    (f : M →ₛₗ[algebraMap (LaurentPolynomial S) (LaurentPolynomial S')] N)
    (e : TensorProduct (LaurentPolynomial S) (LaurentPolynomial S') M ≃ₗ[LaurentPolynomial S'] N)
    (he : ∀ m, e ((1 : LaurentPolynomial S') ⊗ₜ m) = f m) (g : M →ₗ[S] N)
    (hg : ∀ m, g m = f m) : IsBaseChange S' g := by
  let : Module (LaurentPolynomial S) N :=
    Module.compHom N (algebraMap (LaurentPolynomial S) (LaurentPolynomial S'))
  have : IsScalarTower (LaurentPolynomial S) (LaurentPolynomial S') N :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S (LaurentPolynomial S) N :=
    IsScalarTower.of_algebraMap_smul fun s n =>
      (congrArg (· • n) (algebraMap_laurent_C s)).trans
        ((algebraMap_smul _ _ _).trans (algebraMap_smul _ _ _))
  let f' : M →ₗ[LaurentPolynomial S] N :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun p z => map_smulₛₗ f p z }
  have hf' : IsBaseChange (LaurentPolynomial S') f' := IsBaseChange.of_equiv e he
  have hgf : g = f'.restrictScalars S := LinearMap.ext hg
  rw [hgf]
  exact isBaseChange_laurent f' hf'

end Laurent


/-! ### Sections of a pull-back between affine schemes -/

/-- The sections of a sheaf of modules on `Spec R` as an `R`-module, for `R` given as a type
(as `FibreLine.specModule`; for `R = ℂ[l]`, `ℂ[T, T⁻¹]` it is the instance of
`FibreLine.lean`). -/
local instance specInst {R : Type} [CommRing R] (K : (Spec (.of R)).Modules) :
    Module R Γ(K, ⊤) := specModule R K ⊤

section Affine

variable {R S : Type} [CommRing R] [CommRing S]

theorem gammaMap_eq_app {P P' : (Spec (.of R)).Modules} (f : P ⟶ P') (z : Γ(P, ⊤)) :
    gammaMap f z = f.app ⊤ z := rfl

theorem gammaPullback_eq_unitTop (σ : R →+* S) (K : (Spec (.of R)).Modules) (z : Γ(K, ⊤)) :
    gammaPullback σ K z = unitTop (Spec.map (CommRingCat.ofHom σ)) K z := rfl

theorem comp_gammaPullback_apply (σ : R →+* S) {K : (Spec (.of R)).Modules}
    {P : (Spec (.of S)).Modules}
    (B : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).obj K ⟶ P) (z : Γ(K, ⊤)) :
    ((gammaMap B).comp (gammaPullback σ K)) z =
      B.app ⊤ (unitTop (Spec.map (CommRingCat.ofHom σ)) K z) := rfl

theorem comp_comp_gammaPullback_apply (σ : R →+* S) {K : (Spec (.of R)).Modules}
    {P P' : (Spec (.of S)).Modules} (A : P ⟶ P')
    (B : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom σ))).obj K ⟶ P) (z : Γ(K, ⊤)) :
    ((gammaMap A).comp ((gammaMap B).comp (gammaPullback σ K))) z =
      A.app ⊤ (B.app ⊤ (unitTop (Spec.map (CommRingCat.ofHom σ)) K z)) := rfl

/-- The pulled back sections generate the sections of the pull-back. -/
theorem span_range_gammaPullback (σ : R →+* S) (K : (Spec (.of R)).Modules)
    [K.IsQuasicoherent] : Submodule.span S (Set.range (gammaPullback σ K)) = ⊤ := by
  let : Algebra R S := σ.toAlgebra
  rw [eq_top_iff]
  rintro z -
  obtain ⟨t, rfl⟩ := (tensorGammaEquiv S K).surjective z
  induction t with
  | tmul s v =>
    have h : s ⊗ₜ[R] v = s • ((1 : S) ⊗ₜ[R] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, _root_.map_smul, tensorGammaEquiv_one_tmul]
    exact Submodule.smul_mem _ s (Submodule.subset_span ⟨v, rfl⟩)
  | add x y hx hy =>
    rw [_root_.map_add]
    exact Submodule.add_mem _ hx hy

/-- `S ⊗_R Γ(K) ≃ Γ(Spec S, K|_{Spec S})` (`FibreMatrix.tensorGammaEquiv`, with the sections
of `K` as an `R`-module). -/
def tensorGamma [Algebra R S] (K : (Spec (.of R)).Modules) [K.IsQuasicoherent] :
    S ⊗[R] Γ(K, ⊤) ≃ₗ[S]
      Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj K, ⊤) :=
  tensorGammaEquiv S K

theorem tensorGamma_one_tmul [Algebra R S] (K : (Spec (.of R)).Modules) [K.IsQuasicoherent]
    (v : Γ(K, ⊤)) : tensorGamma (S := S) K (1 ⊗ₜ[R] v) =
      unitTop (Spec.map (CommRingCat.ofHom (algebraMap R S))) K v :=
  tensorGammaEquiv_one_tmul K v

/-- On `Spec R`, the sections of a quasi-coherent sheaf of finite type are a finite module. -/
theorem finite_gamma (K : (Spec (.of R)).Modules) [K.IsQuasicoherent] [K.IsFiniteType] :
    Module.Finite R Γ(K, ⊤) := by
  have h := Stacks.AlgebraicGeometry.CoherentFinite.finite_sections K
    (isAffineOpen_top (Spec (.of R)))
  obtain ⟨s, hs⟩ := (Module.finite_def (R := Γ(Spec (.of R), ⊤)) (M := Γ(K, ⊤))).1 h
  refine ⟨s, ?_⟩
  rw [eq_top_iff]
  rintro z -
  have hz : z ∈ Submodule.span Γ(Spec (.of R), ⊤) (s : Set Γ(K, ⊤)) := hs ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have hc : c = (Spec (.of R)).presheaf.map (⊤ : (Spec (.of R)).Opens).leTop.op
        ((Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom c)) := by
      have e : (⊤ : (Spec (.of R)).Opens).leTop.op = 𝟙 _ := rfl
      rw [e, (Spec (.of R)).presheaf.map_id]
      exact (congrArg (fun k => k.hom c) (Scheme.ΓSpecIso (.of R)).hom_inv_id).symm
    rw [hc, ← smul_Spec_def (R := .of R)]
    exact Submodule.smul_mem _ _ hx

end Affine

/-! ### Coherence of pull-backs -/

section Coherence

theorem iso_hom_inv_app {Z : Scheme.{0}} {P P' : Z.Modules} (e : P ≅ P') (y : Γ(P', ⊤)) :
    e.hom.app ⊤ (e.inv.app ⊤ y) = y :=
  ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) e.inv_hom_id) y

theorem app_comp₃ {Z : Scheme.{0}} {P₁ P₂ P₃ P₄ P₂' P₃' : Z.Modules} {a : P₁ ⟶ P₂}
    {b : P₂ ⟶ P₃} {c : P₃ ⟶ P₄} {a' : P₁ ⟶ P₂'} {b' : P₂' ⟶ P₃'} {c' : P₃' ⟶ P₄}
    (e : a ≫ b ≫ c = a' ≫ b' ≫ c') (w : Γ(P₁, ⊤)) :
    c.app ⊤ (b.app ⊤ (a.app ⊤ w)) = c'.app ⊤ (b'.app ⊤ (a'.app ⊤ w)) :=
  ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) e) w

/-- The pull-back of sections around a commutative square. -/
theorem squareIso_unitTop {W A B Y : Scheme.{0}} {j : W ⟶ A} {c : A ⟶ Y} {g : W ⟶ B}
    {l : B ⟶ Y} (h : j ≫ c = g ≫ l) (K : Y.Modules) (n : Γ(K, ⊤)) :
    (squareIso h K).hom.app ⊤ (unitTop g _ (unitTop l K n)) = unitTop j _ (unitTop c K n) := by
  rw [squareIso_eq, Iso.trans_hom, Iso.symm_hom, comp_app_apply,
    ← unitTop_comp2 g l h.symm K n, iso_hom_inv_app, unitTop_comp2 j c rfl K n]

theorem comp2_naturality {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) {k : A ⟶ C}
    (e : f ≫ g = k) {M M' : C.Modules} (a : M ⟶ M') :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map a) ≫ (comp2 f g e M').hom =
      (comp2 f g e M).hom ≫ (Scheme.Modules.pullback k).map a :=
  (Scheme.Modules.pullbackComp f g ≪≫ Scheme.Modules.pullbackCongr e).hom.naturality a

/-- **Two commutative squares on a common edge**: the base change `r`, `p` of a square
`lg ≫ c = σ ≫ l`. -/
theorem squareIso_cube {W' W A' A V Y : Scheme.{0}} {r : W' ⟶ W} {σ : W ⟶ A} {l : A ⟶ Y}
    {σ' : W' ⟶ A'} {p : A' ⟶ A} {lg : W ⟶ V} {c : V ⟶ Y} (h : σ' ≫ p = r ≫ σ)
    (z : lg ≫ c = σ ≫ l) (z' : (r ≫ lg) ≫ c = σ' ≫ p ≫ l) (G : Y.Modules) :
    (squareIso h ((Scheme.Modules.pullback l).obj G)).hom ≫
        (Scheme.Modules.pullback σ').map (comp2 p l rfl G).hom ≫ (squareIso z' G).hom =
      (Scheme.Modules.pullback r).map (squareIso z G).hom ≫
        (comp2 r lg rfl ((Scheme.Modules.pullback c).obj G)).hom := by
  have ht : (σ' ≫ p) ≫ l = (r ≫ lg) ≫ c := by rw [z', Category.assoc]
  have e1 := comp2_assoc σ' p l rfl rfl ht z'.symm G
  have e2 := comp2_assoc r σ l h.symm z.symm ht (Category.assoc r lg c).symm G
  have e3 := comp2_assoc r lg c rfl rfl rfl (Category.assoc r lg c).symm G
  have e1' : (comp2 σ' p rfl ((Scheme.Modules.pullback l).obj G)).inv ≫
      (Scheme.Modules.pullback σ').map (comp2 p l rfl G).hom ≫ (comp2 σ' (p ≫ l) z'.symm G).hom =
      (comp2 (σ' ≫ p) l ht G).hom := by
    rw [e1, Iso.inv_hom_id_assoc]
  have e3' : (comp2 r (lg ≫ c) (Category.assoc r lg c).symm G).hom ≫
      (comp2 (r ≫ lg) c rfl G).inv = (Scheme.Modules.pullback r).map (comp2 lg c rfl G).inv ≫
        (comp2 r lg rfl ((Scheme.Modules.pullback c).obj G)).hom := by
    rw [Iso.comp_inv_eq]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← e3, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [squareIso_eq h, squareIso_eq z', squareIso_eq z]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [← e3', reassoc_of% e1', ← reassoc_of% e2]

/-- `squareIso_cube`, for the far square given up to equality of its sides. -/
theorem squareIso_cube' {W' W A' A V Y : Scheme.{0}} {r : W' ⟶ W} {σ : W ⟶ A} {l : A ⟶ Y}
    {σ' : W' ⟶ A'} {p : A' ⟶ A} {lg : W ⟶ V} {c : V ⟶ Y} {l' : A' ⟶ Y} {lg' : W' ⟶ V}
    (h : σ' ≫ p = r ≫ σ) (z : lg ≫ c = σ ≫ l) (el : p ≫ l = l') (eg : r ≫ lg = lg')
    (z' : lg' ≫ c = σ' ≫ l') (G : Y.Modules) :
    (squareIso h ((Scheme.Modules.pullback l).obj G)).hom ≫
        (Scheme.Modules.pullback σ').map (comp2 p l el G).hom ≫ (squareIso z' G).hom =
      (Scheme.Modules.pullback r).map (squareIso z G).hom ≫
        (comp2 r lg eg ((Scheme.Modules.pullback c).obj G)).hom := by
  subst el eg
  exact squareIso_cube h z z' G

/-- **The base change of a gluing**: two charts `σ₀`, `σ₁` of a punctured line, glued by `γ`,
and their base change. -/
theorem glue_cube {W' W A' A V Y : Scheme.{0}} {r : W' ⟶ W} {σ₀ σ₁ : W ⟶ A} {l : A ⟶ Y}
    {σ₀' σ₁' : W' ⟶ A'} {p : A' ⟶ A} {lg : W ⟶ V} {c₀ c₁ : V ⟶ Y} {l' : A' ⟶ Y} {lg' : W' ⟶ V}
    (h₀ : σ₀' ≫ p = r ≫ σ₀) (h₁ : σ₁' ≫ p = r ≫ σ₁) (z₀ : lg ≫ c₀ = σ₀ ≫ l)
    (z₁ : lg ≫ c₁ = σ₁ ≫ l) (el : p ≫ l = l') (eg : r ≫ lg = lg') (z₀' : lg' ≫ c₀ = σ₀' ≫ l')
    (z₁' : lg' ≫ c₁ = σ₁' ≫ l') {G₀ G₁ : Y.Modules}
    (γ : (Scheme.Modules.pullback c₁).obj G₁ ⟶ (Scheme.Modules.pullback c₀).obj G₀) :
    (squareIso h₁ ((Scheme.Modules.pullback l).obj G₁)).hom ≫
        (Scheme.Modules.pullback σ₁').map (comp2 p l el G₁).hom ≫
          (squareIso z₁' G₁).hom ≫ (Scheme.Modules.pullback lg').map γ ≫ (squareIso z₀' G₀).inv =
      (Scheme.Modules.pullback r).map
          ((squareIso z₁ G₁).hom ≫ (Scheme.Modules.pullback lg).map γ ≫ (squareIso z₀ G₀).inv) ≫
        (squareIso h₀ ((Scheme.Modules.pullback l).obj G₀)).hom ≫
          (Scheme.Modules.pullback σ₀').map (comp2 p l el G₀).hom := by
  have c1 := squareIso_cube' h₁ z₁ el eg z₁' G₁
  have c0 := squareIso_cube' h₀ z₀ el eg z₀' G₀
  have nat := comp2_naturality r lg eg γ
  have c0' : (comp2 r lg eg ((Scheme.Modules.pullback c₀).obj G₀)).hom ≫ (squareIso z₀' G₀).inv =
      (Scheme.Modules.pullback r).map (squareIso z₀ G₀).inv ≫
        (squareIso h₀ ((Scheme.Modules.pullback l).obj G₀)).hom ≫
          (Scheme.Modules.pullback σ₀').map (comp2 p l el G₀).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, c0, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [reassoc_of% c1, ← reassoc_of% nat, c0']
  simp only [Functor.map_comp, Category.assoc]

end Coherence

section GammaIso

variable {R : Type} [CommRing R] {P P' : (Spec (.of R)).Modules}

theorem gammaMap_surjective (e : P ≅ P') : Function.Surjective (gammaMap e.hom) := fun y =>
  ⟨e.inv.app ⊤ y, (gammaMap_eq_app e.hom _).trans (iso_hom_inv_app e y)⟩

theorem gammaEquiv_apply (e : P ≅ P') (y : Γ(P, ⊤)) : gammaEquiv e y = e.hom.app ⊤ y := rfl

end GammaIso

section SpanComp

variable {B B' : Type*} [CommRing B] [CommRing B'] {σ : B →+* B'} {P P' P'' : Type*}
  [AddCommGroup P] [Module B P] [AddCommGroup P'] [Module B' P'] [AddCommGroup P'']
  [Module B' P'']

theorem span_range_comp (g : P' →ₗ[B'] P'') (hg : Function.Surjective g) (f : P →ₛₗ[σ] P')
    (hf : Submodule.span B' (Set.range f) = ⊤) :
    Submodule.span B' (Set.range (g.comp f)) = ⊤ := by
  rw [LinearMap.coe_comp, Set.range_comp, Submodule.span_image, hf, Submodule.map_top,
    LinearMap.range_eq_top.2 hg]


end SpanComp

/-! ### Reference configurations and lines -/

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

/-- The sections of a sheaf on `Spec S[l]`, as an `S`-module. -/
local instance polyInst {S : Type} [CommRing S] (K : (Spec (.of (Polynomial S))).Modules) :
    Module S Γ(K, ⊤) := Module.compHom _ (algebraMap S (Polynomial S))

local instance polyTower {S : Type} [CommRing S] (K : (Spec (.of (Polynomial S))).Modules) :
    IsScalarTower S (Polynomial S) Γ(K, ⊤) := IsScalarTower.of_compHom S (Polynomial S) Γ(K, ⊤)

/-- The sections of a sheaf on `Spec S[T, T⁻¹]`, as an `S`-module. -/
local instance laurentInst {S : Type} [CommRing S]
    (K : (Spec (.of (LaurentPolynomial S))).Modules) : Module S Γ(K, ⊤) :=
  Module.compHom _ (algebraMap S (LaurentPolynomial S))

local instance laurentTower {S : Type} [CommRing S]
    (K : (Spec (.of (LaurentPolynomial S))).Modules) :
    IsScalarTower S (LaurentPolynomial S) Γ(K, ⊤) :=
  IsScalarTower.of_compHom S (LaurentPolynomial S) Γ(K, ⊤)

/-- **A reference configuration**: two sheaves with an endomorphism on `X × 𝔸¹` (the two charts
of `X × ℙ¹`), glued over `X × 𝔾_m`, with `Y₁ = T ^ (-m) Y₀` through the gluing. This is the
shape of `PencilEnd.exists_normalForms_lmE`. Nothing is asked of `Y₀ ≫ Y₀`. -/
structure Config (X : Over (Spec (.of ℂ))) where
  /-- The sheaf on the chart `l`. -/
  G₀ : (fam X).Modules
  /-- The sheaf on the chart `l' = 1 / l`. -/
  G₁ : (fam X).Modules
  /-- The endomorphism on the chart `l`. -/
  Y₀ : G₀ ⟶ G₀
  /-- The endomorphism on the chart `l'`. -/
  Y₁ : G₁ ⟶ G₁
  /-- The gluing over `X × 𝔾_m`. -/
  glue : (Scheme.Modules.pullback (chart X (T 1))).obj G₀ ≅
    (Scheme.Modules.pullback (chart X (T (-1)))).obj G₁
  /-- The order of the pole of `Y` at infinity. -/
  m : ℕ
  rel : glue.hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫ glue.inv =
    (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀
  qc₀ : G₀.IsQuasicoherent
  qc₁ : G₁.IsQuasicoherent
  ft₀ : G₀.IsFiniteType

/-- **A line over `Spec S` in `X × ℙ¹`**, by charts: `Spec S[l] → X × 𝔸¹` and
`Spec S[T, T⁻¹] → X × 𝔾_m`, compatible with the two charts `l = T`, `l' = T⁻¹`, and compatible
with the coordinate `T` of `𝔾_m`. For `S = ℂ`: `FibreLine.lineAt`, `FibreLine.lineGmAt`. -/
structure Line (X : Over (Spec (.of ℂ))) (S : Type) [CommRing S] where
  /-- The line in `X × 𝔸¹`. -/
  l : Spec (.of (Polynomial S)) ⟶ fam X
  /-- The punctured line in `X × 𝔾_m`. -/
  lg : Spec (.of (LaurentPolynomial S)) ⟶ famGm X
  zero : lg ≫ chart X (T 1) = Spec.map (CommRingCat.ofHom (chartZero S)) ≫ l
  inf : lg ≫ chart X (T (-1)) = Spec.map (CommRingCat.ofHom (chartInf S)) ≫ l
  gmA : ∃ χ : LaurentPolynomial ℂ →+* LaurentPolynomial S,
    lg ≫ famGmA X = Spec.map (CommRingCat.ofHom χ) ∧ ∀ n : ℤ, χ (T n) = T n

set_option quotPrecheck false in
/-- The restriction of `G₀` to a line. (A notation and not a definition: the kernel compares
these sheaves syntactically, and unfolding a definition against `Functor.obj` sends it into
the definition of the pull-back functor.) -/
local notation "K₀⟪" L ", " C "⟫" => (Scheme.Modules.pullback (Line.l L)).obj (Config.G₀ C)

set_option quotPrecheck false in
/-- The restriction of `G₁` to a line. -/
local notation "K₁⟪" L ", " C "⟫" => (Scheme.Modules.pullback (Line.l L)).obj (Config.G₁ C)

set_option quotPrecheck false in
/-- The restriction of `G₀` to a punctured line. -/
local notation "K₀₁⟪" L ", " C "⟫" =>
  (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero _)))).obj
    ((Scheme.Modules.pullback (Line.l L)).obj (Config.G₀ C))

section Gluing

variable {X : Over (Spec (.of ℂ))} {S : Type} [CommRing S] (L : Line X S) (C : Config X)

/-- The restriction of the gluing to the punctured line (as `FibreLine.lineGlue`). -/
def Line.glue :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartInf S)))).obj K₁⟪L, C⟫ ≅
      K₀₁⟪L, C⟫ :=
  squareIso L.inf _ ≪≫ (Scheme.Modules.pullback L.lg).mapIso C.glue.symm ≪≫
    (squareIso L.zero _).symm

/-- **The restriction of a reference configuration to a line**, as chart data on `ℙ¹_S`
(as `FibreLine.fibreGluing`). -/
def Line.gluing : LineGluing S Γ(K₀⟪L, C⟫, ⊤) Γ(K₁⟪L, C⟫, ⊤) Γ(K₀₁⟪L, C⟫, ⊤) where
  res₀ := gammaPullback (chartZero S) K₀⟪L, C⟫
  res₁ := (gammaMap (L.glue C).hom).comp (gammaPullback (chartInf S) K₁⟪L, C⟫)

theorem Line.gluing_res₀_apply (a : Γ(K₀⟪L, C⟫, ⊤)) :
    (L.gluing C).res₀ a = unitTop (Spec.map (CommRingCat.ofHom (chartZero S))) _ a := rfl

theorem Line.gluing_res₁_apply (b : Γ(K₁⟪L, C⟫, ⊤)) :
    (L.gluing C).res₁ b =
      (L.glue C).hom.app ⊤ (unitTop (Spec.map (CommRingCat.ofHom (chartInf S))) _ b) := rfl

/-- The endomorphism of the restriction to a line. -/
def Line.specEnd : (L.gluing C).SpecEnd C.m where
  y₀ := gammaMap ((Scheme.Modules.pullback L.l).map C.Y₀)
  y₁ := gammaMap ((Scheme.Modules.pullback L.l).map C.Y₁)
  y₀₁ := gammaMap ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero S)))).map
    ((Scheme.Modules.pullback L.l).map C.Y₀))
  res₀_y a := unitTop_naturality _ _ a
  res₁_y b := by
    have h2 : (Scheme.Modules.pullback L.lg).map
          ((Scheme.Modules.pullback (chart X (T (-1)))).map C.Y₁) ≫
        ((Scheme.Modules.pullback L.lg).mapIso C.glue.symm).hom =
        ((Scheme.Modules.pullback L.lg).mapIso C.glue.symm).hom ≫
          (Scheme.Modules.pullback L.lg).map ((T (-(C.m : ℤ)) : LaurentPolynomial ℂ) •
            (Scheme.Modules.pullback (chart X (T 1))).map C.Y₀) := by
      rw [Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp, ← Functor.map_comp, ← C.rel,
        Iso.inv_hom_id_assoc]
    obtain ⟨χ, hχ, hT⟩ := L.gmA
    rw [Line.gluing_res₁_apply, Line.gluing_res₁_apply]
    refine (congrArg _ (unitTop_naturality (Spec.map (CommRingCat.ofHom (chartInf S)))
      ((Scheme.Modules.pullback L.l).map C.Y₁) b)).trans ?_
    exact conj_app_top (squareIso L.inf _)
      ((Scheme.Modules.pullback L.lg).mapIso C.glue.symm) (squareIso L.zero _) _ _ _ _ _ _
      (squareIso_hom_naturality L.inf C.Y₁) h2
      (fun w => (pullback_smul_app_top (famGmA X) L.lg χ hχ (T (-(C.m : ℤ)))
        ((Scheme.Modules.pullback (chart X (T 1))).map C.Y₀) w).trans (by rw [hT]))
      (squareIso_inv_naturality L.zero C.Y₀).symm _

instance Line.qc₀ : K₀⟪L, C⟫.IsQuasicoherent :=
  have := C.qc₀
  Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _

instance Line.qc₁ : K₁⟪L, C⟫.IsQuasicoherent :=
  have := C.qc₁
  Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _

instance Line.qc₀₁ : K₀₁⟪L, C⟫.IsQuasicoherent :=
  Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _

/-- The module on the chart `l` is finite. -/
instance Line.finite₀ : Module.Finite (Polynomial S) Γ(K₀⟪L, C⟫, ⊤) :=
  have := C.ft₀
  finite_gamma K₀⟪L, C⟫

theorem exists_T_pow_chartZero (p : LaurentPolynomial S) :
    ∃ (n : ℕ) (q : Polynomial S), chartZero S q = p * chartZero S Polynomial.X ^ n := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  exact ⟨n, q, by
    rw [← map_pow, chartZero_apply, chartZero_apply, Polynomial.toLaurent_X_pow, hq]⟩

theorem exists_T_pow_chartInf (p : LaurentPolynomial S) :
    ∃ (n : ℕ) (q : Polynomial S), chartInf S q = p * chartInf S Polynomial.X ^ n := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow (invert p)
  refine ⟨n, q, ?_⟩
  rw [← map_pow, chartInf_apply, chartInf_apply, Polynomial.toLaurent_X_pow, hq, map_mul,
    invert_T, LaurentPolynomial.involutive_invert p]

/-- The restriction of a reference configuration to a line is generated, on the overlap, by
either chart. -/
theorem Line.isSpanning : (L.gluing C).IsSpanning where
  exists_res₀ z := by
    obtain ⟨n, a, ha⟩ := exists_of_span (gammaPullback (chartZero S) K₀⟪L, C⟫) Polynomial.X
      exists_T_pow_chartZero (span_range_gammaPullback _ _) z
    refine ⟨n, a, ha.trans ?_⟩
    rw [← map_pow, chartZero_apply, Polynomial.toLaurent_X_pow]
  exists_res₁ z := by
    obtain ⟨n, b, hb⟩ := exists_of_span (gammaPullback (chartInf S) K₁⟪L, C⟫) Polynomial.X
      exists_T_pow_chartInf (span_range_gammaPullback _ _)
      ((gammaEquiv (L.glue C)).symm z)
    refine ⟨n, b, ?_⟩
    have h1 : (L.gluing C).res₁ b =
        gammaEquiv (L.glue C) (gammaPullback (chartInf S) K₁⟪L, C⟫ b) := rfl
    rw [h1, hb, _root_.map_smul, LinearEquiv.apply_symm_apply, ← map_pow, chartInf_apply,
      Polynomial.toLaurent_X_pow, invert_T]

end Gluing

/-! ### Base change of a line -/

section Base

variable {X : Over (Spec (.of ℂ))} {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S']

open scoped AlgebraMonoidAlgebra

set_option quotPrecheck false in
/-- The map `S[T, T⁻¹] → S'[T, T⁻¹]`. -/
local notation "𝔩" => algebraMap (LaurentPolynomial S) (LaurentPolynomial S')

variable (S S') in
/-- The map `S[l] → S'[l]`. -/
abbrev pmap : Polynomial S →+* Polynomial S' := Polynomial.mapRingHom (algebraMap S S')

theorem lmap_C (a : S) : 𝔩 (C a) = C (algebraMap S S' a) :=
  AddMonoidAlgebra.mapRingHom_single (algebraMap S S') 0 a

theorem lmap_toLaurent (q : Polynomial S) :
    𝔩 (Polynomial.toLaurent q) = Polynomial.toLaurent (q.map (algebraMap S S')) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T, Polynomial.toLaurent_C_mul_T,
      map_mul, lmap_C, algebraMap_laurent_T]

theorem lmap_invert (p : LaurentPolynomial S) : 𝔩 (invert p) = invert (𝔩 p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | C_mul_T n a => simp only [map_mul, invert_C, invert_T, lmap_C, algebraMap_laurent_T]

theorem spec_zero :
    Spec.map (CommRingCat.ofHom (chartZero S')) ≫ Spec.map (CommRingCat.ofHom (pmap S S')) =
      Spec.map (CommRingCat.ofHom 𝔩) ≫ Spec.map (CommRingCat.ofHom (chartZero S)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun q => (lmap_toLaurent q).symm

theorem spec_inf :
    Spec.map (CommRingCat.ofHom (chartInf S')) ≫ Spec.map (CommRingCat.ofHom (pmap S S')) =
      Spec.map (CommRingCat.ofHom 𝔩) ≫ Spec.map (CommRingCat.ofHom (chartInf S)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun q => ((lmap_invert _).trans (congrArg _ (lmap_toLaurent q))).symm

variable (S') in
/-- **The base change of a line** along `S → S'`. -/
def Line.base (L : Line X S) : Line X S' where
  l := Spec.map (CommRingCat.ofHom (pmap S S')) ≫ L.l
  lg := Spec.map (CommRingCat.ofHom 𝔩) ≫ L.lg
  zero := by rw [Category.assoc, L.zero, ← Category.assoc, ← spec_zero, Category.assoc]
  inf := by rw [Category.assoc, L.inf, ← Category.assoc, ← spec_inf, Category.assoc]
  gmA := by
    obtain ⟨χ, hχ, hT⟩ := L.gmA
    refine ⟨RingHom.comp 𝔩 χ, ?_, fun n => ?_⟩
    · rw [Category.assoc, hχ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    · rw [RingHom.comp_apply, hT, algebraMap_laurent_T]

set_option quotPrecheck false in
/-- `Spec S'[l] → Spec S[l]`. -/
local notation "𝔭" => Spec.map (CommRingCat.ofHom (pmap S S'))

set_option quotPrecheck false in
/-- `Spec S'[T, T⁻¹] → Spec S[T, T⁻¹]`. -/
local notation "𝔯" => Spec.map (CommRingCat.ofHom 𝔩)

set_option quotPrecheck false in
/-- The chart `l` over `S'`. -/
local notation "𝔷" => Spec.map (CommRingCat.ofHom (chartZero S'))

set_option quotPrecheck false in
/-- The chart `l'` over `S'`. -/
local notation "𝔦" => Spec.map (CommRingCat.ofHom (chartInf S'))

/-- `FibreMatrix.tensorGammaEquiv` for `S[T, T⁻¹] → S'[T, T⁻¹]`. (Stated for a variable sheaf:
the two semiring structures of `S[T, T⁻¹]`, the one found directly and the one of its ring
structure, are then compared by the kernel away from any pull-back.) -/
def tensorGammaLaurent (K : (Spec (.of (LaurentPolynomial S))).Modules) [K.IsQuasicoherent] :
    TensorProduct (LaurentPolynomial S) (LaurentPolynomial S') Γ(K, ⊤)
      ≃ₗ[LaurentPolynomial S'] Γ((Scheme.Modules.pullback 𝔯).obj K, ⊤) :=
  tensorGamma K

theorem tensorGammaLaurent_one_tmul (K : (Spec (.of (LaurentPolynomial S))).Modules)
    [K.IsQuasicoherent] (v : Γ(K, ⊤)) :
    tensorGammaLaurent (S' := S') K ((1 : LaurentPolynomial S') ⊗ₜ[LaurentPolynomial S] v) =
      unitTop 𝔯 K v :=
  tensorGamma_one_tmul K v

/-- `L'` is the base change of the line `L` along `S → S'`. -/
structure Line.IsBase (L : Line X S) (L' : Line X S') : Prop where
  l : Spec.map (CommRingCat.ofHom (pmap S S')) ≫ L.l = L'.l
  lg : Spec.map (CommRingCat.ofHom 𝔩) ≫ L.lg = L'.lg

theorem Line.isBase_base (L : Line X S) : L.IsBase (L.base S') := ⟨rfl, rfl⟩

variable (S') in
/-- The square of the chart `l` and of the base change, on `G₀`. -/
def Line.sqZero (L : Line X S) (C : Config X) :
    (Scheme.Modules.pullback 𝔯).obj K₀₁⟪L, C⟫ ≅
      (Scheme.Modules.pullback 𝔷).obj
        ((Scheme.Modules.pullback 𝔭).obj K₀⟪L, C⟫) :=
  squareIso spec_zero K₀⟪L, C⟫

variable (S') in
/-- The square of the chart `l'` and of the base change, on `G₁`. -/
def Line.sqInf (L : Line X S) (C : Config X) :
    (Scheme.Modules.pullback 𝔯).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartInf S)))).obj K₁⟪L, C⟫) ≅
      (Scheme.Modules.pullback 𝔦).obj
        ((Scheme.Modules.pullback 𝔭).obj K₁⟪L, C⟫) :=
  squareIso spec_inf K₁⟪L, C⟫

variable {L : Line X S} {L' : Line X S'} (h : L.IsBase L') (C : Config X)

/-- The restriction of `G₀` to the base change of a line. -/
def Line.IsBase.iso₀ : (Scheme.Modules.pullback 𝔭).obj K₀⟪L, C⟫ ≅ K₀⟪L', C⟫ :=
  comp2 _ L.l h.l C.G₀

/-- The restriction of `G₁` to the base change of a line. -/
def Line.IsBase.iso₁ : (Scheme.Modules.pullback 𝔭).obj K₁⟪L, C⟫ ≅ K₁⟪L', C⟫ :=
  comp2 _ L.l h.l C.G₁

/-- The restriction of `G₀` to the base change of a punctured line. -/
def Line.IsBase.iso₀₁ :
    (Scheme.Modules.pullback 𝔷).obj ((Scheme.Modules.pullback 𝔭).obj K₀⟪L, C⟫) ≅
      K₀₁⟪L', C⟫ :=
  (Scheme.Modules.pullback 𝔷).mapIso (h.iso₀ C)

/-- The map on the chart `l`: pull-back of sections along `Spec S'[l] → Spec S[l]`. -/
def Line.IsBase.semi₀ : Γ(K₀⟪L, C⟫, ⊤) →ₛₗ[pmap S S'] Γ(K₀⟪L', C⟫, ⊤) :=
  (gammaMap (h.iso₀ C).hom).comp (gammaPullback (pmap S S') K₀⟪L, C⟫)

/-- The map on the chart `l'`. -/
def Line.IsBase.semi₁ : Γ(K₁⟪L, C⟫, ⊤) →ₛₗ[pmap S S'] Γ(K₁⟪L', C⟫, ⊤) :=
  (gammaMap (h.iso₁ C).hom).comp (gammaPullback (pmap S S') K₁⟪L, C⟫)

/-- The map on the overlap. -/
def Line.IsBase.semi₀₁ : Γ(K₀₁⟪L, C⟫, ⊤) →ₛₗ[𝔩] Γ(K₀₁⟪L', C⟫, ⊤) :=
  (gammaMap (h.iso₀₁ C).hom).comp
    ((gammaMap (L.sqZero S' C).hom).comp (gammaPullback 𝔩 K₀₁⟪L, C⟫))

theorem Line.IsBase.semi₀_apply (a : Γ(K₀⟪L, C⟫, ⊤)) :
    h.semi₀ C a = (h.iso₀ C).hom.app ⊤ (unitTop 𝔭 K₀⟪L, C⟫ a) :=
  comp_gammaPullback_apply (pmap S S') (h.iso₀ C).hom a

theorem Line.IsBase.semi₁_apply (b : Γ(K₁⟪L, C⟫, ⊤)) :
    h.semi₁ C b = (h.iso₁ C).hom.app ⊤ (unitTop 𝔭 K₁⟪L, C⟫ b) :=
  comp_gammaPullback_apply (pmap S S') (h.iso₁ C).hom b

theorem Line.IsBase.semi₀₁_def : h.semi₀₁ C = (gammaMap (h.iso₀₁ C).hom).comp
    ((gammaMap (L.sqZero S' C).hom).comp (gammaPullback 𝔩 K₀₁⟪L, C⟫)) := rfl

theorem Line.IsBase.semi₀₁_apply (z : Γ(K₀₁⟪L, C⟫, ⊤)) :
    h.semi₀₁ C z = (h.iso₀₁ C).hom.app ⊤ ((L.sqZero S' C).hom.app ⊤ (unitTop 𝔯 K₀₁⟪L, C⟫ z)) :=
  (DFunLike.congr_fun (h.semi₀₁_def C) z).trans
    (comp_comp_gammaPullback_apply 𝔩 (h.iso₀₁ C).hom (L.sqZero S' C).hom z)

variable (S') in
theorem Line.sqZero_unitTop (L : Line X S) (C : Config X) (a : Γ(K₀⟪L, C⟫, ⊤)) :
    (L.sqZero S' C).hom.app ⊤ (unitTop 𝔯 K₀₁⟪L, C⟫
        (unitTop (Spec.map (CommRingCat.ofHom (chartZero S))) K₀⟪L, C⟫ a)) =
      unitTop 𝔷 _ (unitTop 𝔭 K₀⟪L, C⟫ a) :=
  squareIso_unitTop spec_zero K₀⟪L, C⟫ a

variable (S') in
theorem Line.sqInf_unitTop (L : Line X S) (C : Config X) (b : Γ(K₁⟪L, C⟫, ⊤)) :
    (L.sqInf S' C).hom.app ⊤ (unitTop 𝔯 _
        (unitTop (Spec.map (CommRingCat.ofHom (chartInf S))) K₁⟪L, C⟫ b)) =
      unitTop 𝔦 _ (unitTop 𝔭 K₁⟪L, C⟫ b) :=
  squareIso_unitTop spec_inf K₁⟪L, C⟫ b

theorem Line.IsBase.iso₀₁_hom :
    (h.iso₀₁ C).hom = (Scheme.Modules.pullback 𝔷).map (h.iso₀ C).hom := rfl

theorem Line.IsBase.semi_res₀ (a : Γ(K₀⟪L, C⟫, ⊤)) :
    (L'.gluing C).res₀ (h.semi₀ C a) = h.semi₀₁ C ((L.gluing C).res₀ a) := by
  rw [h.semi₀₁_apply, L.gluing_res₀_apply C a, Line.sqZero_unitTop S' L C a, h.semi₀_apply,
    L'.gluing_res₀_apply, h.iso₀₁_hom]
  exact unitTop_naturality 𝔷 (h.iso₀ C).hom _

/-- The gluing of the base change of a line is the base change of the gluing. -/
theorem Line.IsBase.glue_comm :
    (L.sqInf S' C).hom ≫ (Scheme.Modules.pullback 𝔦).map (h.iso₁ C).hom ≫ (L'.glue C).hom =
      (Scheme.Modules.pullback 𝔯).map (L.glue C).hom ≫
        (L.sqZero S' C).hom ≫ (h.iso₀₁ C).hom :=
  glue_cube spec_zero spec_inf L.zero L.inf h.l h.lg L'.zero L'.inf C.glue.inv

theorem Line.IsBase.semi_res₁ (b : Γ(K₁⟪L, C⟫, ⊤)) :
    (L'.gluing C).res₁ (h.semi₁ C b) = h.semi₀₁ C ((L.gluing C).res₁ b) := by
  rw [h.semi₀₁_apply, L.gluing_res₁_apply C b, L'.gluing_res₁_apply, h.semi₁_apply,
    unitTop_naturality 𝔯 (L.glue C).hom, unitTop_naturality 𝔦 (h.iso₁ C).hom,
    ← Line.sqInf_unitTop S' L C b]
  exact app_comp₃ (h.glue_comm C) _

end Base

/-! ### The map on the overlap, for a variable sheaf -/

section Overlap

variable {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S']

open scoped AlgebraMonoidAlgebra

set_option quotPrecheck false in
/-- `Spec S'[T, T⁻¹] → Spec S[T, T⁻¹]`. -/
local notation "𝔯" => Spec.map (CommRingCat.ofHom
  (algebraMap (LaurentPolynomial S) (LaurentPolynomial S')))

/-- Pull-back of sections along `Spec S'[T, T⁻¹] → Spec S[T, T⁻¹]` followed by an isomorphism,
as an `S`-linear map. (Stated for a variable sheaf `K`: the kernel then never has to compare
module structures on the sections of a pull-back.) -/
def gammaBC (K : (Spec (.of (LaurentPolynomial S))).Modules)
    {P : (Spec (.of (LaurentPolynomial S'))).Modules} (e : (Scheme.Modules.pullback 𝔯).obj K ≅ P)
    [Module S Γ(P, ⊤)] [IsScalarTower S S' Γ(P, ⊤)] : Γ(K, ⊤) →ₗ[S] Γ(P, ⊤) where
  toFun := (gammaMap e.hom).comp
    (gammaPullback (algebraMap (LaurentPolynomial S) (LaurentPolynomial S')) K)
  map_add' := map_add _
  map_smul' := semilinear_smul _

/- The binders below are repeated in each statement on purpose: elaborated once in a `variable`
command, the type of `e` gets other instance terms than the same type in a signature, and
comparing the two times out. -/

theorem gammaBC_apply (K : (Spec (.of (LaurentPolynomial S))).Modules)
    {P : (Spec (.of (LaurentPolynomial S'))).Modules} (e : (Scheme.Modules.pullback 𝔯).obj K ≅ P)
    [Module S Γ(P, ⊤)] [IsScalarTower S S' Γ(P, ⊤)] (z : Γ(K, ⊤)) :
    gammaBC K e z = e.hom.app ⊤ (unitTop 𝔯 K z) := rfl

theorem gammaBC_T_smul (K : (Spec (.of (LaurentPolynomial S))).Modules)
    {P : (Spec (.of (LaurentPolynomial S'))).Modules} (e : (Scheme.Modules.pullback 𝔯).obj K ≅ P)
    [Module S Γ(P, ⊤)] [IsScalarTower S S' Γ(P, ⊤)] (d : ℤ) (z : Γ(K, ⊤)) :
    gammaBC K e ((T d : LaurentPolynomial S) • z) = (T d : LaurentPolynomial S') • gammaBC K e z :=
  (map_smulₛₗ ((gammaMap e.hom).comp
    (gammaPullback (algebraMap (LaurentPolynomial S) (LaurentPolynomial S')) K)) _ z).trans
    (by rw [algebraMap_laurent_T]; rfl)

/-- **Sections of a pull-back along `Spec S'[T, T⁻¹] → Spec S[T, T⁻¹]` are a base change along
`S → S'`**, for `K` quasi-coherent. -/
theorem isBaseChange_gammaBC (K : (Spec (.of (LaurentPolynomial S))).Modules) [K.IsQuasicoherent]
    {P : (Spec (.of (LaurentPolynomial S'))).Modules} (e : (Scheme.Modules.pullback 𝔯).obj K ≅ P)
    [Module S Γ(P, ⊤)] [IsScalarTower S S' Γ(P, ⊤)] : IsBaseChange S' (gammaBC K e) :=
  isBaseChange_of_tensor_equiv ((gammaMap e.hom).comp
      (gammaPullback (algebraMap (LaurentPolynomial S) (LaurentPolynomial S')) K))
    ((tensorGammaLaurent K).trans (gammaEquiv e))
    (fun z => by
      rw [LinearEquiv.trans_apply, tensorGammaLaurent_one_tmul, gammaEquiv_apply]
      rfl)
    _ fun _ => rfl

end Overlap

/-! ### The restriction to the base change of a line is the base change of the restriction -/

section BaseChangeLine

variable {X : Over (Spec (.of ℂ))} {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S']

open scoped AlgebraMonoidAlgebra

set_option quotPrecheck false in
/-- `Spec S'[T, T⁻¹] → Spec S[T, T⁻¹]`. -/
local notation "𝔯" => Spec.map (CommRingCat.ofHom
  (algebraMap (LaurentPolynomial S) (LaurentPolynomial S')))

set_option quotPrecheck false in
/-- `Spec S'[l] → Spec S[l]`. -/
local notation "𝔭" => Spec.map (CommRingCat.ofHom (pmap S S'))

set_option quotPrecheck false in
/-- The chart `l` over `S'`. -/
local notation "𝔷" => Spec.map (CommRingCat.ofHom (chartZero S'))

variable {L : Line X S} {L' : Line X S'} (h : L.IsBase L') (C : Config X)

theorem app_eq_of_comp {Z : Scheme.{0}} {P₁ P₂ P₃ P₂' : Z.Modules} {a : P₁ ⟶ P₂} {b : P₂ ⟶ P₃}
    {a' : P₁ ⟶ P₂'} {b' : P₂' ⟶ P₃} (e : a ≫ b = a' ≫ b') (w : Γ(P₁, ⊤)) :
    b.app ⊤ (a.app ⊤ w) = b'.app ⊤ (a'.app ⊤ w) :=
  ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) e) w

theorem Line.specEnd_y₀ (L : Line X S) (a : Γ(K₀⟪L, C⟫, ⊤)) :
    (L.specEnd C).y₀ a = ((Scheme.Modules.pullback L.l).map C.Y₀).app ⊤ a := rfl

theorem Line.specEnd_y₁ (L : Line X S) (b : Γ(K₁⟪L, C⟫, ⊤)) :
    (L.specEnd C).y₁ b = ((Scheme.Modules.pullback L.l).map C.Y₁).app ⊤ b := rfl

theorem Line.specEnd_y₀₁ (L : Line X S) (z : Γ(K₀₁⟪L, C⟫, ⊤)) :
    (L.specEnd C).y₀₁ z = ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (chartZero S)))).map
        ((Scheme.Modules.pullback L.l).map C.Y₀)).app ⊤ z := rfl

theorem Line.IsBase.iso₀_hom : (h.iso₀ C).hom = (comp2 _ L.l h.l C.G₀).hom := rfl

theorem Line.IsBase.iso₁_hom : (h.iso₁ C).hom = (comp2 _ L.l h.l C.G₁).hom := rfl

variable [Module S Γ(K₀₁⟪L', C⟫, ⊤)] [IsScalarTower S S' Γ(K₀₁⟪L', C⟫, ⊤)]

theorem Line.IsBase.gammaBC_eq (z : Γ(K₀₁⟪L, C⟫, ⊤)) :
    gammaBC K₀₁⟪L, C⟫ (L.sqZero S' C ≪≫ h.iso₀₁ C) z = h.semi₀₁ C z := by
  rw [gammaBC_apply, Iso.trans_hom, comp_app_apply, h.semi₀₁_apply]

theorem Line.IsBase.res₀_comm (a : Γ(K₀⟪L, C⟫, ⊤)) :
    (L'.gluing C).res₀ ((h.semi₀ C).toAddMonoidHom a) =
      gammaBC K₀₁⟪L, C⟫ (L.sqZero S' C ≪≫ h.iso₀₁ C) ((L.gluing C).res₀ a) := by
  rw [h.gammaBC_eq, LinearMap.toAddMonoidHom_coe]
  exact h.semi_res₀ C a

theorem Line.IsBase.res₁_comm (b : Γ(K₁⟪L, C⟫, ⊤)) :
    (L'.gluing C).res₁ ((h.semi₁ C).toAddMonoidHom b) =
      gammaBC K₀₁⟪L, C⟫ (L.sqZero S' C ≪≫ h.iso₀₁ C) ((L.gluing C).res₁ b) := by
  rw [h.gammaBC_eq, LinearMap.toAddMonoidHom_coe]
  exact h.semi_res₁ C b

/-- **The restriction of a reference configuration to the base change of a line is the base
change of its restriction to the line**: `L'` the base change of `L` along `S → S'`, the maps
are the pull-backs of sections. -/
def Line.IsBase.baseChange : (L.gluing C).BaseChange (L'.gluing C) where
  φ₀ := (h.semi₀ C).toAddMonoidHom
  φ₁ := (h.semi₁ C).toAddMonoidHom
  φ₀₁ := gammaBC K₀₁⟪L, C⟫ (L.sqZero S' C ≪≫ h.iso₀₁ C)
  res₀_comm := h.res₀_comm C
  res₁_comm := h.res₁_comm C
  map_T_smul := gammaBC_T_smul _ _
  span₀ := span_base_of_span (h.semi₀ C) (span_range_comp _ (gammaMap_surjective (h.iso₀ C)) _
    (span_range_gammaPullback (pmap S S') K₀⟪L, C⟫))
  span₁ := span_base_of_span (h.semi₁ C) (span_range_comp _ (gammaMap_surjective (h.iso₁ C)) _
    (span_range_gammaPullback (pmap S S') K₁⟪L, C⟫))
  isBaseChange := isBaseChange_gammaBC _ _

theorem Line.IsBase.baseChange_φ₀ : ⇑(h.baseChange C).φ₀ = h.semi₀ C := rfl

theorem Line.IsBase.baseChange_φ₁ : ⇑(h.baseChange C).φ₁ = h.semi₁ C := rfl

theorem Line.IsBase.baseChange_φ₀₁ :
    (h.baseChange C).φ₀₁ = gammaBC K₀₁⟪L, C⟫ (L.sqZero S' C ≪≫ h.iso₀₁ C) := rfl

/-- The base change of a line respects the endomorphisms `Y`. -/
theorem Line.IsBase.endCompat :
    (h.baseChange C).EndCompat (L.specEnd C) (L'.specEnd C) where
  map_smul₀ p a := map_smulₛₗ (h.semi₀ C) p a
  map_smul₁ p b := map_smulₛₗ (h.semi₁ C) p b
  map_y₀ a := by
    rw [h.baseChange_φ₀, Line.specEnd_y₀, Line.specEnd_y₀, h.semi₀_apply, h.semi₀_apply,
      unitTop_naturality, h.iso₀_hom]
    exact app_eq_of_comp (comp2_naturality _ L.l h.l C.Y₀) _
  map_y₁ b := by
    rw [h.baseChange_φ₁, Line.specEnd_y₁, Line.specEnd_y₁, h.semi₁_apply, h.semi₁_apply,
      unitTop_naturality, h.iso₁_hom]
    exact app_eq_of_comp (comp2_naturality _ L.l h.l C.Y₁) _
  map_y₀₁ z := by
    rw [h.baseChange_φ₀₁, Line.specEnd_y₀₁, Line.specEnd_y₀₁, gammaBC_apply, gammaBC_apply,
      unitTop_naturality]
    refine app_eq_of_comp ?_ _
    rw [Iso.trans_hom, ← Category.assoc, Line.sqZero, squareIso_hom_naturality,
      Category.assoc, Category.assoc, h.iso₀₁_hom, ← Functor.map_comp, ← Functor.map_comp,
      h.iso₀_hom, comp2_naturality]

end BaseChangeLine

/-! ### The fibre at a field point -/

section Fibre

variable {X : Over (Spec (.of ℂ))}

/-- Over a field, a point is in the support of a module if and only if the module is not zero. -/
theorem mem_support_field_iff {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (p : PrimeSpectrum K) : p ∈ Module.support K M ↔ Nontrivial M := by
  rw [← not_subsingleton_iff_nontrivial, ← Module.support_eq_empty_iff (R := K)]
  constructor
  · intro hp he
    rw [he] at hp
    exact hp
  · intro hne
    obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.2 hne
    have : p = q := PrimeSpectrum.ext (by
      rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal])
    rwa [this]

/-- **The fibre criterion.** `L'` the base change of a line `L` over `S` along `S → K`, `K` a
field (a `K`-point of `Spec S`), `c` the coefficients of a matrix `N` over `S`: `H¹` of the
`N(x)`-twisted restriction of `C` to `L'`, twisted by `𝒪(d)`, is not zero if and only if the
point is in the support of the finite `S`-module `H¹` of the `N`-twisted restriction to `L`, a
closed subset of `Spec S` (`isClosed_support_H1_line`). -/
theorem Line.IsBase.nontrivial_H1_iff {S K : Type} [CommRing S] [Field K] [Algebra S K]
    {L : Line X S} {L' : Line X K} (h : L.IsBase L') (C : Config X) (c : Fin (dim C.m) → S)
    (d : ℤ) :
    Nontrivial (((L'.gluing C).specTwist (L'.specEnd C) (algebraMap S K ∘ c)).twist d).H1 ↔
      (⟨RingHom.ker (algebraMap S K), RingHom.ker_isPrime _⟩ : PrimeSpectrum S) ∈
        Module.support S (((L.gluing C).specTwist (L.specEnd C) c).twist d).H1 := by
  let : Module S Γ(K₀₁⟪L', C⟫, ⊤) := Module.compHom _ (algebraMap S K)
  have : IsScalarTower S K Γ(K₀₁⟪L', C⟫, ⊤) := IsScalarTower.of_compHom S K _
  exact (h.endCompat C).nontrivial_H1_specTwist_iff (L.isSpanning C) c d

/-- **The locus is closed in `Spec S`**: the support of the relative `H¹` of the `N`-twisted
restriction of `C` to a line over `S`. -/
theorem isClosed_support_H1_line {S : Type} [CommRing S] (L : Line X S) (C : Config X)
    (c : Fin (dim C.m) → S) (d : ℤ) :
    IsClosed (Module.support S (((L.gluing C).specTwist (L.specEnd C) c).twist d).H1) :=
  LineGluing.isClosed_support_H1_specTwist (L.isSpanning C) (L.specEnd C) c d

/-- Over fields the condition does not depend on the field: `H¹` of the twisted restriction to a
line over `K` is not zero iff it is not zero after any extension `K → K'`. -/
theorem Line.IsBase.nontrivial_H1_iff_of_field {K K' : Type} [Field K] [Field K'] [Algebra K K']
    {L : Line X K} {L' : Line X K'} (h : L.IsBase L') (C : Config X) (c : Fin (dim C.m) → K)
    (d : ℤ) :
    Nontrivial (((L'.gluing C).specTwist (L'.specEnd C) (algebraMap K K' ∘ c)).twist d).H1 ↔
      Nontrivial (((L.gluing C).specTwist (L.specEnd C) c).twist d).H1 := by
  rw [h.nontrivial_H1_iff C c d, mem_support_field_iff]

end Fibre

/-! ### `ℂ`-points: the line through a point, the locus `C_j(N)`, the pencil -/

section Points

open MonoidalCategory in
/-- The unit of `Over (Spec ℂ)`: `ℂ`-points of `X` are maps `unitOver ⟶ X`. -/
abbrev unitOver : Over (Spec (.of ℂ)) := 𝟙_ (Over (Spec (.of ℂ)))

variable {X : Over (Spec (.of ℂ))}

/-- **The line `{x} × ℙ¹` through a `ℂ`-point `x` of `X`** (`FibreLine.lineAt`,
`FibreLine.lineGmAt`). -/
def lineThrough (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) : Line X ℂ where
  l := lineAt x hx
  lg := lineGmAt x hx
  zero := lineGmAt_chartZero x hx
  inf := lineGmAt_chartInf x hx
  gmA := ⟨RingHom.id _, by rw [lineGmAt_famGmA, CommRingCat.ofHom_id, Spec.map_id],
    fun _ => rfl⟩

/-- **The locus `C_j(N)`** of plan J v3, H3, in the cokernel form of the referee (correction 1),
on `ℂ`-points: the points `a` of `X` at which `H¹` of the restriction to `{a} × ℙ¹` of
`coker(N ⊗ 1 - 1 ⊗ Y)` on `𝒪² ⊗ G`, twisted by `𝒪(d)`, is not zero. `C` is the reference
configuration `(G, Y)` (`G = G′^j`, `Y = y′`), `N` the coefficients of the matrix
(`SpecLocus.mat`), `d = -1` in the plan. Defined for every `N`. -/
def cLocus (C : Config X) (N : Fin (dim C.m) → ℂ) (d : ℤ) :
    Set (unitOver ⟶ X) :=
  {a | Nontrivial ((((lineThrough a.left (Over.w a)).gluing C).specTwist
    ((lineThrough a.left (Over.w a)).specEnd C) N).twist d).H1}

/-- **`C_j(N)` is cut out by the support of a finite module**: for a line `L` over `S` whose base
change along a `ℂ`-point `S → ℂ` is the line through `a`, `a ∈ C_j(N)` exactly when the point is
in the support of `H¹` of the universal twist over `S`, `N` the image of the coefficients `c`. -/
theorem mem_cLocus_iff {S : Type} [CommRing S] [Algebra S ℂ] {L : Line X S} (C : Config X)
    (c : Fin (dim C.m) → S) (d : ℤ) (a : unitOver ⟶ X)
    (h : L.IsBase (lineThrough a.left (Over.w a))) :
    a ∈ cLocus C (algebraMap S ℂ ∘ c) d ↔
      (⟨RingHom.ker (algebraMap S ℂ), RingHom.ker_isPrime _⟩ : PrimeSpectrum S) ∈
        Module.support S (((L.gluing C).specTwist (L.specEnd C) c).twist d).H1 :=
  h.nontrivial_H1_iff C c d

/-- **Goal (4), stated and NOT proved here**: a closed subset `W` of `X × 𝔸^M`,
`M = dim C.m = 4 (m + 1)`, whose fibre over every `ℂ`-point `N` of `𝔸^M` is `C_j(N)` on
`ℂ`-points (`Locus.locus`, the input of `GaloisModelLocus.exists_galoisCoords_locus_act`). -/
def HasClosedLocus (C : Config X) (d : ℤ) : Prop :=
  ∃ W : Set (MonoidalCategoryStruct.tensorObj X (Locus.aff (dim C.m))).left, IsClosed W ∧
    ∀ N : Fin (dim C.m) → ℂ, Locus.locus X (dim C.m) W N = cLocus C N d

variable [LocallyOfFiniteType X.hom] {E Q : X.left.Modules} [E.IsQuasicoherent]
  [Q.IsQuasicoherent] (φ q : E ⟶ Q)

/-- **The configuration of a pencil**: the two kernels of `PencilFamily`, glued by
`PencilChart.glueIso`, with endomorphisms `Y₀`, `Y₁` related as in
`PencilEnd.exists_normalForms_lmE` (which provides `Y₀ = b₀ 1`, `Y₁ = b₁ 1`, `m` and `rel`). -/
def Config.ofPencil (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ)) (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (m : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily φ q)).IsFiniteType) : Config X where
  G₀ := kernel (pencilFamily φ q)
  G₁ := kernel (pencilFamilyInfty φ q)
  Y₀ := Y₀
  Y₁ := Y₁
  glue := glueIso hQ φ q h h'
  m := m
  rel := rel
  qc₀ := inferInstance
  qc₁ := inferInstance
  ft₀ := hft

/-- **The link with `FibreLine.fibreGluing`**: the restriction of the configuration of a pencil
to the line through `x` is the chart data `fibreGluing φ q x` of `FibreLine.lean`, on the nose. -/
theorem gluing_lineThrough_ofPencil (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)
    (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
    (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (m : ℕ)
    (rel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    [(kernel (pencilFamily φ q)).IsQuasicoherent] [(kernel (pencilFamilyInfty φ q)).IsQuasicoherent]
    (hft : (kernel (pencilFamily φ q)).IsFiniteType) :
    (lineThrough x hx).gluing (Config.ofPencil φ q hQ h h' Y₀ Y₁ m rel hft) =
      fibreGluing φ q x hx hQ h h' :=
  rfl

end Points

end AbelianPetri.Spectral.SpecLocus
