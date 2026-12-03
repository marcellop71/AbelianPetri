/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KLFirstOrder
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import AbelianPetri.Petri.PetriModel
import AbelianPetri.Petri.PetriPairing
import AbelianPetri.Petri.PetriSplit
import AbelianPetri.Petri.PetriRank

/-!
# `PetriTensorModel` from the multiplication in kernel coordinates (the assembly)

* `PetriKernelPairing X L n` (named): near every point a chart `Spec A'`, two matrices `D₁, D₂`
  over `A'` and a multiplication `μ_B : ker (D₁ ⊗ B) × ker (D₂ ⊗ B) → B^{a₃}`, additive and
  homogeneous in the second variable, natural in `B`, which at every `ℂ`-point of the stratum is
  the multiplication `Γ(𝒜_w) × Γ(ℬ_w) → Γ(𝒜_w ⊗ ℬ_w)` of the fibre, up to linear isomorphisms of
  the two kernels with the two spaces of sections and an injection on the target.
* `petriTensorModel_of_kernelPairing` (proved): the pieces are `V(I_{k₁+1}(D₁) + I_{k₂+1}(D₂)) ∩
  D(det D₁[ρ₁,σ₁] · det D₂[ρ₂,σ₂])`, the kernels are free on them (`FreeModel.kernel_free`), the
  matrix is `μ` on the two bases.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct Matrix

set_option synthInstance.maxHeartbeats 200000

namespace AbelianPetri
namespace Sard

open InfBN Stacks.Zeta

namespace PetriPairing

/-! ### Linear algebra -/

/-- `injective_iff_pairing` on one basis of `V`. -/
theorem injective_iff_pairing_basis {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]
    (P Q : Submodule k F) {V W T : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup T] (α : V ≃ₗ[k] P) (β : W ≃ₗ[k] Q) (m : V → W → T)
    (hm : ∀ (d : ℕ) (v : Fin d → V) (w : Fin d → W),
      ∑ i, m (v i) (w i) = 0 ↔ ∑ i, (α (v i) : F) * (β (w i) : F) = 0)
    {d : ℕ} (e : Module.Basis (Fin d) k V) :
    Function.Injective (TensorProduct.lift ((LinearMap.mul k F).compl₁₂ P.subtype Q.subtype)) ↔
      ∀ w : Fin d → W, ∑ i, m (e i) (w i) = 0 → ∀ i, w i = 0 := by
  haveI : FiniteDimensional k P := Module.Finite.of_basis (e.map α)
  constructor
  · intro h w
    exact (injective_iff_pairing P Q α β m hm).1 h d e w e.linearIndependent
  · intro h
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (e.map α) z
    rw [Finsupp.sum_fintype _ _ (fun i => tmul_zero _ _)] at hz ⊢
    have hz' : ∑ i, (α (e i) : F) * (c i : F) = 0 := by
      simpa [map_sum] using hz
    have hw := h (fun i => β.symm (c i)) ((hm _ _ _).2 (by simpa using hz'))
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(LinearEquiv.map_eq_zero_iff β.symm).1 (hw i), tmul_zero]

/-- **The matrix of a pairing on two bases**: `N` has columns `μ₀(e_j, e'_{j'})`, `e'` a basis of
`K₂` with coordinates at `τ`; then `N` is injective iff `∑ⱼ μ₀(e_j, w_j) = 0` with `w_j ∈ K₂`
forces `w = 0`. -/
theorem pairingMatrix_injective_iff {a₁ a₂ a₃ m₁ m₂ : ℕ}
    (μ₀ : (Fin a₁ → ℂ) → (Fin a₂ → ℂ) → (Fin a₃ → ℂ)) (K₂ : Submodule ℂ (Fin a₂ → ℂ))
    (e : Fin m₁ → Fin a₁ → ℂ) (e' : Fin m₂ → Fin a₂ → ℂ) (τ : Fin m₂ → Fin a₂)
    (he' : ∀ j, e' j ∈ K₂) (hδ : ∀ j j', e' j (τ j') = if j = j' then 1 else 0)
    (hspan : ∀ w ∈ K₂, w = ∑ j, w (τ j) • e' j)
    (hadd : ∀ j, ∀ w ∈ K₂, ∀ w' ∈ K₂, μ₀ (e j) (w + w') = μ₀ (e j) w + μ₀ (e j) w')
    (hsmul : ∀ j (c : ℂ), ∀ w ∈ K₂, μ₀ (e j) (c • w) = c • μ₀ (e j) w)
    (N : Matrix (Fin a₃) (Fin (m₁ * m₂)) ℂ)
    (hN : ∀ l col, N l col =
      μ₀ (e (finProdFinEquiv.symm col).1) (e' (finProdFinEquiv.symm col).2) l) :
    Function.Injective N.mulVecLin ↔
      ∀ w : Fin m₁ → K₂, ∑ j, μ₀ (e j) (w j) = 0 → ∀ j, w j = 0 := by
  classical
  have hzero : ∀ j, μ₀ (e j) 0 = 0 := fun j => by
    have := hsmul j 0 0 K₂.zero_mem
    simpa using this
  have hsum : ∀ j (c : Fin m₂ → ℂ),
      μ₀ (e j) (∑ j', c j' • e' j') = ∑ j', c j' • μ₀ (e j) (e' j') := by
    intro j c
    have key : ∀ s : Finset (Fin m₂),
        μ₀ (e j) (∑ j' ∈ s, c j' • e' j') = ∑ j' ∈ s, c j' • μ₀ (e j) (e' j') := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hzero j
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          hadd j _ (K₂.smul_mem _ (he' a)) _ (K₂.sum_mem fun i _ => K₂.smul_mem _ (he' i)),
          hsmul j _ _ (he' a), ih]
    exact key _
  have hmv : ∀ x : Fin (m₁ * m₂) → ℂ,
      N *ᵥ x = ∑ j, μ₀ (e j) (∑ j', x (finProdFinEquiv (j, j')) • e' j') := by
    intro x
    funext l
    simp only [Matrix.mulVec, dotProduct, hN]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Finset.sum_apply, hsum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => mul_comm _ _
  constructor
  · intro hinj w hw j
    let x : Fin (m₁ * m₂) → ℂ := fun col =>
      (w (finProdFinEquiv.symm col).1 : Fin a₂ → ℂ) (τ (finProdFinEquiv.symm col).2)
    have hx : N *ᵥ x = 0 := by
      rw [hmv, ← hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [x, Equiv.symm_apply_apply]
      exact (hspan _ (w j).2).symm
    have hx0 : x = 0 := hinj (by rw [map_zero]; exact hx)
    have hc : ∀ j', (w j : Fin a₂ → ℂ) (τ j') = 0 := fun j' => by
      have h2 := congrFun hx0 (finProdFinEquiv (j, j'))
      change (w (finProdFinEquiv.symm (finProdFinEquiv (j, j'))).1 : Fin a₂ → ℂ)
        (τ (finProdFinEquiv.symm (finProdFinEquiv (j, j'))).2) = 0 at h2
      rwa [Equiv.symm_apply_apply] at h2
    apply Subtype.ext
    calc (w j : Fin a₂ → ℂ) = ∑ j', (w j : Fin a₂ → ℂ) (τ j') • e' j' := hspan _ (w j).2
      _ = 0 := by simp [hc]
  · intro hBF
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : N *ᵥ x = 0 := hx
    rw [hmv] at hx'
    have hw := hBF (fun j => ⟨∑ j', x (finProdFinEquiv (j, j')) • e' j',
      K₂.sum_mem fun j' _ => K₂.smul_mem _ (he' j')⟩) hx'
    funext col
    obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective col
    have h1 := congrFun (congrArg Subtype.val (hw j)) (τ j')
    simpa [hδ, Finset.sum_apply] using h1

/-- A non-zero minor has injective columns. -/
theorem injective_of_det_ne_zero {R : Type} [CommRing R] {a β k : ℕ} (D : Matrix (Fin β) (Fin a) R)
    (f : Fin k → Fin β) (g : Fin k → Fin a) (h : (D.submatrix f g).det ≠ 0) :
    Function.Injective g := by
  intro i j hij
  by_contra hne
  exact h (Matrix.det_zero_of_column_eq hne fun l => by simp [Matrix.submatrix_apply, hij])

/-- Over `ℂ`: `dim ker D(φ) = m` kills the `(a - m + 1)`-minors and leaves an `(a - m)`-minor. -/
theorem minors_of_finrank_ker {A : Type} [CommRing A] {a β : ℕ} (D : Matrix (Fin β) (Fin a) A)
    (φ : A →+* ℂ) (m : ℕ) (h : Module.finrank ℂ (LinearMap.ker (D.map φ).mulVecLin) = m) :
    (∀ y ∈ _root_.minorIdeal D (a - m + 1), φ y = 0) ∧
      ∃ fg : (Fin (a - m) → Fin β) × (Fin (a - m) → Fin a),
        φ (D.submatrix fg.1 fg.2).det ≠ 0 := by
  have hle : m ≤ a := by
    have h1 := Submodule.finrank_le (LinearMap.ker (D.map φ).mulVecLin)
    rw [Module.finrank_fin_fun] at h1
    omega
  cases m with
  | zero =>
    refine ⟨?_, ?_⟩
    · have hker : _root_.minorIdeal D (a - 0 + 1) ≤ RingHom.ker φ := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨f, g, rfl⟩
        obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
        rw [SetLike.mem_coe, RingHom.mem_ker,
          Matrix.det_zero_of_column_eq hne fun l => by simp [Matrix.submatrix_apply, hij],
          map_zero]
      exact fun y hy => RingHom.mem_ker.1 (hker hy)
    · have h0 := BNCutA.le_finrank_ker_iff D φ 0
      rw [h] at h0
      have h1 : ¬ ∀ y ∈ _root_.minorIdeal D (a - 0), φ y = 0 := fun hc => by
        have := h0.2 hc
        omega
      push_neg at h1
      exact (exists_minor_ne_iff D φ _).1 h1
  | succ r =>
    obtain ⟨h1, h2⟩ := (BNCutA.finrank_ker_eq_iff D φ r).1 h
    have e : a - (r + 1) + 1 = a - r := by omega
    rw [e]
    exact ⟨h1, (exists_minor_ne_iff D φ _).1 h2⟩

end PetriPairing

/-! ### Coordinates of sections -/

section Curve

variable {C : Scheme.{0}} (g : C ⟶ Spec (.of ℂ)) [IsProper g] [Smooth g] [IsCurve ℂ g]
  [IsLocallyNoetherian C]

/-- Coordinates on `Γ(L)`, `Γ(N)` for `[L] = [D]`, `[N] = [K - D]`: linear isomorphisms with
`L(D)`, `L(K - D)` under which sums of products of sections vanish iff the sums of products in
the function field do. -/
theorem exists_coord_equivs (L N : C.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L)
    (hN : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property N)
    (D K : ClosedPoint C →₀ ℤ)
    (h1 : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property L hL =
      divisorClass g D)
    (h2 : Stacks.SheafOfModules.picardClass C.sheaf.obj C.ringCatSheaf.property N hN =
      divisorClass g (K - D)) :
    letI := ffAlg g
    ∃ (α : (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
          ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj L) ≃ₗ[ℂ]
          rrSpace g D)
      (β : (ModuleCat.restrictScalars (globalAlgebraMap g)).obj
          ((_root_.SheafOfModules.evaluation C.ringCatSheaf (op (⊤ : C.Opens))).obj N) ≃ₗ[ℂ]
          rrSpace g (K - D)),
      ∀ (d : ℕ) (v : Fin d → _) (w : Fin d → _),
        ∑ i, PetriPairing.mulSec L N (v i) (w i) = 0 ↔
          ∑ i, ((α (v i) : C.functionField)) * ((β (w i) : C.functionField)) = 0 := by
  letI := ffAlg g
  have : IsIntegral C := inferInstance
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property L :=
    hL.toAlgebraicGeometry
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property N :=
    hN.toAlgebraicGeometry
  obtain ⟨s, hs, f, hf, hD⟩ := exists_frame_of_class g L hL D h1
  obtain ⟨t, ht, f', hf', hE⟩ := exists_frame_of_class g N hN (K - D) h2
  refine ⟨(RR.sectionsEquivRR g L s hs hf).trans (LinearEquiv.ofEq _ _ (by rw [hD])),
    (RR.sectionsEquivRR g N t ht hf').trans (LinearEquiv.ofEq _ _ (by rw [hE])), fun d v w => ?_⟩
  have hsum : ∑ i, ((((RR.sectionsEquivRR g L s hs hf).trans
        (LinearEquiv.ofEq _ _ (by rw [hD]))) (v i) : rrSpace g D) : C.functionField) *
      ((((RR.sectionsEquivRR g N t ht hf').trans
        (LinearEquiv.ofEq _ _ (by rw [hE]))) (w i) : rrSpace g (K - D)) : C.functionField) =
      (f⁻¹ * f'⁻¹) * ∑ i, genericCoord C L s hs (v i) * genericCoord C N t ht (w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (f⁻¹ * genericCoord C L s hs (v i)) * (f'⁻¹ * genericCoord C N t ht (w i)) = _
    ring
  rw [hsum, mul_eq_zero]
  rw [PetriPairing.sum_mulSec_eq_zero_iff C L N s hs t ht v w]
  constructor
  · intro h
    exact Or.inr h
  · rintro (h | h)
    · exact absurd h (mul_ne_zero (inv_ne_zero hf) (inv_ne_zero hf'))
    · exact h

end Curve

/-! ### The kernel of a matrix on a piece -/

theorem det_submatrix_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a β k : ℕ}
    (D : Matrix (Fin β) (Fin a) R) (ρ : Fin k → Fin β) (σ : Fin k → Fin a) :
    ((D.map f).submatrix ρ σ).det = f (D.submatrix ρ σ).det := by
  rw [RingHom.map_det]
  rfl

/-- On a piece where the `(k+1)`-minors of `D` vanish and a `k`-minor divides the function
inverted, the kernel of `D` has a basis natural in the base ring. -/
theorem piece_kernel_basis {A' : Type} [CommRing A'] (J : Ideal A') (h : A') {a β k : ℕ}
    (D : Matrix (Fin β) (Fin a) A') (ρ : Fin k → Fin β) (σ : Fin k → Fin a)
    (hσ : Function.Injective σ) (hJ : _root_.minorIdeal D (k + 1) ≤ J)
    (hdvd : ∃ u, h = (D.submatrix ρ σ).det * u) :
    ∃ (τ : Fin (a - k) → Fin a) (vv : Fin (a - k) → Fin a → Realize.pieceRing J h),
      ∀ {B : Type} [CommRing B] (ψ : Realize.pieceRing J h →+* B),
        (∀ j, D.map (ψ.comp (Realize.pieceMap J h)) *ᵥ (ψ ∘ vv j) = 0) ∧
        (∀ j j', ψ (vv j (τ j')) = if j = j' then 1 else 0) ∧
        ∀ w : Fin a → B, D.map (ψ.comp (Realize.pieceMap J h)) *ᵥ w = 0 →
          w = ∑ j, w (τ j) • (ψ ∘ vv j) := by
  have hu : IsUnit (Realize.pieceMap J h h) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Ideal.Quotient.mk J h))
      (Ideal.Quotient.mk J h)).map (Ideal.Quotient.mk _)
  have hkill : ∀ y ∈ J, Realize.pieceMap J h y = 0 := fun y hy => by
    simp [Realize.pieceMap, Ideal.Quotient.eq_zero_iff_mem.2 hy]
  obtain ⟨τ, vv, H⟩ := FreeModel.kernel_free (D.map (Realize.pieceMap J h)) ρ σ hσ
    (by
      rw [det_submatrix_map]
      obtain ⟨u, hu'⟩ := hdvd
      have hmul : Realize.pieceMap J h h =
          Realize.pieceMap J h (D.submatrix ρ σ).det * Realize.pieceMap J h u := by
        rw [← map_mul, ← hu']
      rw [hmul] at hu
      exact isUnit_of_mul_isUnit_left hu)
    (fun f g => by
      rw [det_submatrix_map]
      exact hkill _ (hJ (Ideal.subset_span ⟨f, g, rfl⟩)))
  refine ⟨τ, vv, fun {B} _ ψ => ?_⟩
  have e : D.map (ψ.comp (Realize.pieceMap J h)) = (D.map (Realize.pieceMap J h)).map ψ := by
    rw [Matrix.map_map]
    rfl
  rw [e]
  exact H ψ

/-! ### The named input and the assembly -/

variable {X : Over (Spec (.of ℂ))} {L : X.left.Modules} {n : ℕ}

variable (X L n) in
/-- **The multiplication of sections in kernel coordinates** (named, true): near every point of
an atlas there is an affine open `Spec A'`, matrices `D₁, D₂` over `A'` and, for every
`φ : A' → B`, a map `μ φ : B^{a₁} → B^{a₂} → B^{a₃}` which on `ker (D₁ ⊗ B) × ker (D₂ ⊗ B)` is
additive and homogeneous in the second variable and commutes with base change, such that at
every `ℂ`-point `φ` with `h⁰ = r + 1`, over `c`, there are invertible `𝒜_w`, `ℬ_w` on `C_c` with
`[𝒜_w] = [D]`, `[𝒜_w] + [ℬ_w] = [i^*L]` and linear isomorphisms `Φ₁ : ker D₁(φ) ≃ Γ(𝒜_w)`,
`Φ₂ : ker D₂(φ) ≃ Γ(ℬ_w)` under which `∑ Φ₁(vᵢ) Φ₂(wᵢ) = 0` in `Γ(𝒜_w ⊗ ℬ_w)` iff
`∑ μ φ vᵢ wᵢ = 0`.

(`D₁, D₂, D₃`: `FreeModel.kernelModel_at` for `𝒜`, `ℬ = 𝒜^∨ ⊗ pr_X^*L`, `𝒜 ⊗ ℬ` on one chart,
localised at the product of the three `g`; `μ φ v w = Φ₃⁻¹(Φ₁ v · Φ₂ w)`; naturality is the
naturality of the three `Φ` and of the multiplication of sections under pullback.) -/
def PetriKernelPairing : Prop :=
  ∀ (b : Fin n → Γ(L, ⊤)) (r d : ℕ) (A : PicardAtlas X L n b d) (x : A.W),
    ∃ (A' : Type) (_ : CommRing A') (U : Spec (.of A') ⟶ A.W) (_ : IsOpenImmersion U),
      x ∈ Set.range U.base ∧
      ∃ (a₁ β₁ a₂ β₂ a₃ : ℕ) (D₁ : Matrix (Fin β₁) (Fin a₁) A') (D₂ : Matrix (Fin β₂) (Fin a₂) A')
        (μ : ∀ {B : Type} [CommRing B], (A' →+* B) → (Fin a₁ → B) → (Fin a₂ → B) → (Fin a₃ → B)),
        (∀ {B : Type} [CommRing B] (φ : A' →+* B) (v : Fin a₁ → B) (w w' : Fin a₂ → B),
          D₁.map φ *ᵥ v = 0 → D₂.map φ *ᵥ w = 0 → D₂.map φ *ᵥ w' = 0 →
          μ φ v (w + w') = μ φ v w + μ φ v w') ∧
        (∀ {B : Type} [CommRing B] (φ : A' →+* B) (v : Fin a₁ → B) (c : B) (w : Fin a₂ → B),
          D₁.map φ *ᵥ v = 0 → D₂.map φ *ᵥ w = 0 → μ φ v (c • w) = c • μ φ v w) ∧
        (∀ {B B' : Type} [CommRing B] [CommRing B'] (φ : A' →+* B) (ψ : B →+* B')
          (v : Fin a₁ → B) (w : Fin a₂ → B), D₁.map φ *ᵥ v = 0 → D₂.map φ *ᵥ w = 0 →
          μ (ψ.comp φ) (ψ ∘ v) (ψ ∘ w) = ψ ∘ μ φ v w) ∧
        ∀ φ : A' →+* ℂ, Spec.map (CommRingCat.ofHom φ) ≫ U ≫ A.s = 𝟙 _ →
          Module.finrank ℂ (cohomologyOverField ℂ
            (pullback.snd (pullback.snd (univQ b) A.p) (Spec.map (CommRingCat.ofHom φ) ≫ U))
            ((Scheme.Modules.pullback (pullback.fst (pullback.snd (univQ b) A.p)
              (Spec.map (CommRingCat.ofHom φ) ≫ U))).obj A.𝒜) 0) = r + 1 →
          ∀ c : Fin n → ℂ, (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.p = evalPt c →
            ∀ [IsProper (curveOf X L (comb X L b c))] [Smooth (curveOf X L (comb X L b c))]
              [IsCurve ℂ (curveOf X L (comb X L b c))]
              [IsLocallyNoetherian
                (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme]
              (hM : Stacks.SheafOfModules.IsInvertible
                (Stacks.RegularSectionSequence.zeroScheme X.left L (comb X L b c)).subscheme.sheaf.obj
                (Stacks.RegularSectionSequence.zeroScheme X.left L
                  (comb X L b c)).subscheme.ringCatSheaf.property
                ((Scheme.Modules.pullback (curveι L (comb X L b c))).obj L)),
              ∃ (𝒜w ℬw : (Stacks.RegularSectionSequence.zeroScheme X.left L
                    (comb X L b c)).subscheme.Modules)
                (h𝒜 : Stacks.SheafOfModules.IsInvertible _ _ 𝒜w)
                (hℬ : Stacks.SheafOfModules.IsInvertible _ _ ℬw),
                (∀ D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L
                    (comb X L b c)).subscheme →₀ ℤ,
                  FibreIs X L n A.p A.𝒜 c (Spec.map (CommRingCat.ofHom φ) ≫ U) D →
                  Stacks.SheafOfModules.picardClass _ _ 𝒜w h𝒜 =
                    divisorClass (curveOf X L (comb X L b c)) D) ∧
                Stacks.SheafOfModules.picardClass _ _ 𝒜w h𝒜 +
                    Stacks.SheafOfModules.picardClass _ _ ℬw hℬ =
                  Stacks.SheafOfModules.picardClass _ _ _ hM ∧
                ∃ (Φ₁ : LinearMap.ker (D₁.map φ).mulVecLin ≃ₗ[ℂ]
                      (ModuleCat.restrictScalars
                        (globalAlgebraMap (curveOf X L (comb X L b c)))).obj
                        ((_root_.SheafOfModules.evaluation _ (op ⊤)).obj 𝒜w))
                  (Φ₂ : LinearMap.ker (D₂.map φ).mulVecLin ≃ₗ[ℂ]
                      (ModuleCat.restrictScalars
                        (globalAlgebraMap (curveOf X L (comb X L b c)))).obj
                        ((_root_.SheafOfModules.evaluation _ (op ⊤)).obj ℬw)),
                  ∀ (d' : ℕ) (v : Fin d' → LinearMap.ker (D₁.map φ).mulVecLin)
                    (w : Fin d' → LinearMap.ker (D₂.map φ).mulVecLin),
                    ∑ i, PetriPairing.mulSec 𝒜w ℬw (Φ₁ (v i)) (Φ₂ (w i)) = 0 ↔
                      ∑ i, μ φ (v i : Fin a₁ → ℂ) (w i : Fin a₂ → ℂ) = 0


/-- A choice of a `k × k` minor with injective columns. -/
abbrev MinorChoice (k β a : ℕ) : Type :=
  (Fin k → Fin β) × {σ : Fin k → Fin a // Function.Injective σ}

noncomputable instance (k β a : ℕ) : Fintype (MinorChoice k β a) := by
  classical exact inferInstance

/-- **`PetriTensorModel` from the multiplication in kernel coordinates** (proved). -/
theorem petriTensorModel_of_kernelPairing (X : Over (Spec (.of ℂ))) [GrpObj X]
    [IsAbelianVariety ℂ X] (hdim : topologicalKrullDim X.left = 2) (L : X.left.Modules)
    [Stacks.Ample.IsInvertibleModule X.left L] (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hG : PetriKernelPairing X L n) : PetriTensorModel X L n := by
  classical
  intro b r d A x
  obtain ⟨A', _, U, _, hx, a₁, β₁, a₂, β₂, a₃, D₁, D₂, μ, hadd, hsmul, hnat, hfib⟩ :=
    hG b r d A x
  let J : MinorChoice (a₁ - (r + 1)) β₁ a₁ × MinorChoice (a₂ - (r + 1 + n - d)) β₂ a₂ → Ideal A' :=
    fun _ => _root_.minorIdeal D₁ ((a₁ - (r + 1)) + 1) ⊔ _root_.minorIdeal D₂ ((a₂ - (r + 1 + n - d)) + 1)
  let h : MinorChoice (a₁ - (r + 1)) β₁ a₁ × MinorChoice (a₂ - (r + 1 + n - d)) β₂ a₂ → A' :=
    fun i => (D₁.submatrix i.1.1 i.1.2.1).det * (D₂.submatrix i.2.1 i.2.2.1).det
  have hb₁ := fun i : MinorChoice (a₁ - (r + 1)) β₁ a₁ × MinorChoice (a₂ - (r + 1 + n - d)) β₂ a₂ =>
    piece_kernel_basis (J i) (h i) D₁ i.1.1 i.1.2.1 i.1.2.2 le_sup_left ⟨_, rfl⟩
  have hb₂ := fun i : MinorChoice (a₁ - (r + 1)) β₁ a₁ × MinorChoice (a₂ - (r + 1 + n - d)) β₂ a₂ =>
    piece_kernel_basis (J i) (h i) D₂ i.2.1 i.2.2.1 i.2.2.2 le_sup_right ⟨_, mul_comm _ _⟩
  choose τ₁ vv₁ hv₁ using hb₁
  choose τ₂ vv₂ hv₂ using hb₂
  refine ⟨A', inferInstance, U, inferInstance, hx,
    MinorChoice (a₁ - (r + 1)) β₁ a₁ × MinorChoice (a₂ - (r + 1 + n - d)) β₂ a₂, inferInstance, J, h, fun _ => a₃,
    fun _ => (a₁ - (a₁ - (r + 1))) * (a₂ - (a₂ - (r + 1 + n - d))),
    fun i => Matrix.of fun l col => μ (Realize.pieceMap (J i) (h i))
      (vv₁ i (finProdFinEquiv.symm col).1) (vv₂ i (finProdFinEquiv.symm col).2) l, ?_, ?_⟩
  · intro φ hφ hh
    have hφ' : (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.s = 𝟙 _ := by
      rw [Category.assoc]; exact hφ
    obtain ⟨c, hc0⟩ := exists_evalPt (Spec.map (CommRingCat.ofHom φ) ≫ U ≫ A.p)
      (by rw [Category.assoc, Category.assoc, A.hover]; exact hφ)
    have hc : (Spec.map (CommRingCat.ofHom φ) ≫ U) ≫ A.p = evalPt c := by
      rw [Category.assoc]; exact hc0
    obtain ⟨hs, i1, i2, i3, i4, D₀, hdeg, hF⟩ := A.fibre c _ hφ' hc
    obtain ⟨hMinv, hdegN, hh1⟩ :=
      restriction_numericallyCanonical X hdim L hamp n hh0 (comb X L b c)
    obtain ⟨𝒜w, ℬw, h𝒜, hℬ, hcl, hsum, Φ₁, Φ₂, -⟩ := hfib φ hφ hh c hc hMinv
    obtain ⟨K₀, hK₀⟩ := exists_divisorClass_eq (curveOf X L (comb X L b c))
      (Stacks.SheafOfModules.picardClass _ _ _ hMinv)
    have hK₀c : IsCanonicalDivisor (curveOf X L (comb X L b c)) K₀ :=
      isCanonicalDivisor_of_class _ _ hMinv hK₀ hdegN hh1
    have hℬcls : Stacks.SheafOfModules.picardClass _ _ ℬw hℬ =
        divisorClass (curveOf X L (comb X L b c)) (K₀ - D₀) := by
      rw [map_sub, hK₀, ← hcl D₀ hF]
      exact eq_sub_of_add_eq' hsum
    obtain ⟨α, β, -⟩ := exists_coord_equivs (curveOf X L (comb X L b c)) 𝒜w ℬw h𝒜 hℬ D₀ K₀
      (hcl D₀ hF) hℬcls
    have hD : h0 (curveOf X L (comb X L b c)) D₀ = r + 1 :=
      (fibreH0EqH0 b A.W A.p A.𝒜 c _ hc D₀ hF).symm.trans hh
    have r1 : Module.finrank ℂ (LinearMap.ker (D₁.map φ).mulVecLin) = r + 1 := by
      rw [(Φ₁.trans α).finrank_eq]
      exact hD
    have r2 : Module.finrank ℂ (LinearMap.ker (D₂.map φ).mulVecLin) = r + 1 + n - d := by
      rw [(Φ₂.trans β).finrank_eq]
      have hrr := h0_canonical_sub (curveOf X L (comb X L b c)) (D := D₀) hK₀c
      have hg := hs.2
      change h0 (curveOf X L (comb X L b c)) (K₀ - D₀) = _
      omega
    obtain ⟨hv1, fg1, hne1⟩ := PetriPairing.minors_of_finrank_ker D₁ φ _ r1
    obtain ⟨hv2, fg2, hne2⟩ := PetriPairing.minors_of_finrank_ker D₂ φ _ r2
    refine ⟨((fg1.1, ⟨fg1.2, PetriPairing.injective_of_det_ne_zero D₁ _ _
        (fun h0 => hne1 (by rw [h0, map_zero]))⟩),
      (fg2.1, ⟨fg2.2, PetriPairing.injective_of_det_ne_zero D₂ _ _
        (fun h0 => hne2 (by rw [h0, map_zero]))⟩)), fun y hy => ?_, ?_⟩
    · obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add, hv1 y1 hy1, hv2 y2 hy2, add_zero]
    · change φ (_ * _) ≠ 0
      rw [map_mul]
      exact mul_ne_zero hne1 hne2
  · intro i ρ hφ hh c hc _ _ _ _ hM
    obtain ⟨𝒜w, ℬw, h𝒜, hℬ, hcl, hsum, Φ₁, Φ₂, hmul⟩ :=
      hfib (ρ.comp (Realize.pieceMap (J i) (h i))) hφ hh c hc hM
    refine ⟨𝒜w, ℬw, h𝒜, hℬ, hcl, hsum, ?_⟩
    have hφ' : (Spec.map (CommRingCat.ofHom (ρ.comp (Realize.pieceMap (J i) (h i)))) ≫ U) ≫
        A.s = 𝟙 _ := by
      rw [Category.assoc]; exact hφ
    obtain ⟨-, j1, j2, j3, j4, D₀, -, hF⟩ := A.fibre c _ hφ' hc
    obtain ⟨E, hE⟩ := exists_divisorClass_eq (curveOf X L (comb X L b c))
      (Stacks.SheafOfModules.picardClass _ _ ℬw hℬ)
    have hℬ' : Stacks.SheafOfModules.picardClass _ _ ℬw hℬ =
        divisorClass (curveOf X L (comb X L b c)) (D₀ + E - D₀) := by
      rw [add_sub_cancel_left]
      exact hE.symm
    obtain ⟨α, β, hαβ⟩ := exists_coord_equivs (curveOf X L (comb X L b c)) 𝒜w ℬw h𝒜 hℬ D₀
      (D₀ + E) (hcl D₀ hF) hℬ'
    obtain ⟨hk1, hδ1, hsp1⟩ := hv₁ i ρ
    obtain ⟨hk2, hδ2, hsp2⟩ := hv₂ i ρ
    rw [← petriMap_injective_iff_tensorPairing_of_class (curveOf X L (comb X L b c)) 𝒜w ℬw h𝒜 hℬ
      D₀ (D₀ + E) (hcl D₀ hF) hℬ']
    letI := ffAlg (curveOf X L (comb X L b c))
    refine (PetriPairing.injective_iff_pairing_basis
      (rrSpace (curveOf X L (comb X L b c)) D₀)
      (rrSpace (curveOf X L (comb X L b c)) (D₀ + E - D₀)) (Φ₁.trans α) (Φ₂.trans β)
      (fun v w => μ (ρ.comp (Realize.pieceMap (J i) (h i))) (v : Fin a₁ → ℂ) (w : Fin a₂ → ℂ))
      (fun d' v w => (hmul d' v w).symm.trans (hαβ d' _ _))
      (FreeModel.kerBasis (D₁.map (ρ.comp (Realize.pieceMap (J i) (h i)))) (τ₁ i)
        (fun j => ρ ∘ vv₁ i j) hk1 hδ1 hsp1)).trans ?_
    simp only [FreeModel.kerBasis_apply]
    refine (PetriPairing.pairingMatrix_injective_iff
      (μ (ρ.comp (Realize.pieceMap (J i) (h i))))
      (LinearMap.ker (D₂.map (ρ.comp (Realize.pieceMap (J i) (h i)))).mulVecLin)
      (fun j => ρ ∘ vv₁ i j) (fun j => ρ ∘ vv₂ i j) (τ₂ i)
      (fun j => by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hk2 j) hδ2
      (fun w hw => hsp2 w (by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw))
      (fun j w hw w' hw' => hadd _ _ _ _ (hk1 j)
        (by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw)
        (by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw'))
      (fun j c w hw => hsmul _ _ c w (hk1 j)
        (by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw))
      _ (fun l col => ?_)).symm
    have hv := (hv₁ i (RingHom.id _)).1 (finProdFinEquiv.symm col).1
    have hw := (hv₂ i (RingHom.id _)).1 (finProdFinEquiv.symm col).2
    simp only [RingHom.id_comp, RingHom.coe_id, Function.id_comp] at hv hw
    have hn := hnat (Realize.pieceMap (J i) (h i)) ρ _ _ hv hw
    rw [hn]
    rfl

end Sard

/-- The multiplication in kernel coordinates, on every setting (named, true). -/
def OpenPetriKernelPairing : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.PetriKernelPairing X L n

/-- **`PetriClosedOnStratum` on every setting from the multiplication in kernel coordinates** (proved). -/
theorem openPetriClosedOnStratum_of_kernelPairing (h : OpenPetriKernelPairing) :
    OpenPetriClosedOnStratum :=
  openPetriClosedOnStratum_of_tensorModel fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.petriTensorModel_of_kernelPairing X hdim L hamp n hh0 (h X hdim L hamp n hn hh0 hNS)


end AbelianPetri
