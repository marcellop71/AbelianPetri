/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Inputs

/-!
# M5, input (2b): the twist of an invertible pair is invertible

## Proved here

* `rMatHom`, …, `rTwCokerIso`: the cokernel calculus of `ReconstructM5TwistFibre` with scalars
  in a commutative ring (there in a field): for `A - y` with rank-one data `u`, `w`, `C`,
  `coker (twEnd A Y - y) ≅ coker (Y - y)`.
* `rankOne_data_of_unit`: a `2 × 2` matrix over a ring with `det = 0` and an invertible entry has
  rank-one data.
* `exists_point_of_isMaximal` (Nullstellensatz): every maximal ideal of `B = ℂ[l][y]/(y² - f)` is
  the kernel of a `ℂ`-point of the chart. Hence for `RankOneOn f N`, with `chartMat N = N - y`
  over `B`: `chartMat_det_eq_zero` (`det (N - y) = 0` in `B`, `B` reduced and Jacobson) and
  `span_chartMat_eq_top` (the entries of `N - y` generate `B`).
* `coverι`, `iSup_coverι`: the opens `X × D(h)` of `X × Spec B`, `h` an entry of `N - y`, cover
  the chart.
* `localTwistIso`: over `X × D(h)` the restriction of the eigen-quotient of the twist is that of
  the untwisted pair (`baseChangeIso`, `twPullIso`, `rTwCokerIso` over `B_h`).
* `isInvertible_chartQuot_twist`, `twistInvertible : TwistInvertible X` (2b): invertibility is
  local along open immersions (`isInvertibleModule_of_restrict_openImmersions`). The squares
  `Y² = f` are not used.
* `m5At_of_m5Normalisation`, `splitThinPoint_of_m5Normalisation`,
  `petri_pencils_degree_gMinusOne_of_m5Normalisation`: M5, `SplitThinPoint` and Petri in degree
  `g - 1` from `M5NormalisationAt` alone.

## Not proved here

`M5NormalisationAt X L n x` ((4) + (5)).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

/-! ### The cokernel calculus over a commutative ring of scalars -/

section CokerRing

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {K : Type*} [CommRing K] [Linear K 𝒞]

/-- A constant matrix acting on `G ⊞ G`: `inl i ≫ rMatHom M ≫ fst j = M j i`. -/
def rMatHom (M : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) : G ⊞ G ⟶ G ⊞ G :=
  Biprod.ofComponents (M 0 0 • 𝟙 G) (M 1 0 • 𝟙 G) (M 0 1 • 𝟙 G) (M 1 1 • 𝟙 G)

theorem rMatHom_comp (M M' : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    rMatHom M G ≫ rMatHom M' G = rMatHom (M' * M) G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [rMatHom, Biprod.ofComponents, Matrix.mul_apply, Fin.sum_univ_two, add_smul,
      smul_smul, Preadditive.add_comp, Preadditive.comp_add]

theorem rTwMat_eq (M : Matrix (Fin 2) (Fin 2) K) {G : 𝒞} (Y : G ⟶ G) :
    twMat M Y = rMatHom M G - biprod.map Y Y := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [twMat, rMatHom, Biprod.ofComponents, Preadditive.sub_comp, Preadditive.comp_sub]

theorem rMatHom_sub_smul (M : Matrix (Fin 2) (Fin 2) K) (y : K) (G : 𝒞) :
    rMatHom (M - y • 1) G = rMatHom M G - y • 𝟙 (G ⊞ G) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [rMatHom, Biprod.ofComponents, Preadditive.sub_comp, Preadditive.comp_sub, sub_smul]

/-- The functional `(g₀, g₁) ↦ u₀ g₀ + u₁ g₁`. -/
def rRowHom (u : Fin 2 → K) (G : 𝒞) : G ⊞ G ⟶ G := biprod.desc (u 0 • 𝟙 G) (u 1 • 𝟙 G)

/-- The vector `g ↦ (w₀ g, w₁ g)`. -/
def rColHom (w : Fin 2 → K) (G : 𝒞) : G ⟶ G ⊞ G := biprod.lift (w 0 • 𝟙 G) (w 1 • 𝟙 G)

theorem rColHom_rowHom (u w : Fin 2 → K) (G : 𝒞) :
    rColHom w G ≫ rRowHom u G = (u ⬝ᵥ w) • 𝟙 G := by
  simp [rColHom, rRowHom, dotProduct, Fin.sum_univ_two, add_smul, smul_smul]

theorem rRowHom_colHom (u w : Fin 2 → K) (G : 𝒞) :
    rRowHom u G ≫ rColHom w G = rMatHom (Matrix.vecMulVec w u) G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [rRowHom, rColHom, rMatHom, Biprod.ofComponents, Matrix.vecMulVec_apply, smul_smul,
      mul_comm]

theorem rMatHom_rowHom (M : Matrix (Fin 2) (Fin 2) K) (u : Fin 2 → K) (G : 𝒞) :
    rMatHom M G ≫ rRowHom u G = rRowHom (Matrix.vecMul u M) G := by
  apply biprod.hom_ext' <;>
    simp [rRowHom, rMatHom, Biprod.ofComponents, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      add_smul, smul_smul, mul_comm, Preadditive.add_comp]

theorem rMap_rowHom {G : 𝒞} (Y : G ⟶ G) (u : Fin 2 → K) :
    biprod.map Y Y ≫ rRowHom u G = rRowHom u G ≫ Y := by
  apply biprod.hom_ext' <;> simp [rRowHom]

theorem rColHom_map {G : 𝒞} (Y : G ⟶ G) (w : Fin 2 → K) :
    Y ≫ rColHom w G = rColHom w G ≫ biprod.map Y Y := by
  apply biprod.hom_ext <;> simp [rColHom]

theorem rMatHom_one (G : 𝒞) : rMatHom (1 : Matrix (Fin 2) (Fin 2) K) G = 𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [rMatHom, Biprod.ofComponents]

theorem rRowHom_zero (G : 𝒞) : rRowHom (0 : Fin 2 → K) G = 0 := by
  apply biprod.hom_ext' <;> simp [rRowHom]

theorem rTwMat_rowHom (A : Matrix (Fin 2) (Fin 2) K) {G : 𝒞} (Y : G ⟶ G) (y : K)
    (u : Fin 2 → K) (hu : Matrix.vecMul u (A - y • 1) = 0) :
    twMat A Y ≫ rRowHom u G = rRowHom u G ≫ (y • 𝟙 G - Y) := by
  have hA : rMatHom A G = rMatHom (A - y • 1) G + y • 𝟙 _ := by rw [rMatHom_sub_smul]; abel
  rw [rTwMat_eq, hA, Preadditive.sub_comp, Preadditive.add_comp, rMatHom_rowHom, hu, rRowHom_zero,
    rMap_rowHom, Linear.smul_comp, Category.id_comp, Preadditive.comp_sub, Linear.comp_smul,
    Category.comp_id, zero_add]

variable [HasCokernels 𝒞]
variable (A : Matrix (Fin 2) (Fin 2) K) {G : 𝒞} (Y : G ⟶ G) (y : K)
  (u w : Fin 2 → K) (C : Matrix (Fin 2) (Fin 2) K)
  (hu : Matrix.vecMul u (A - y • 1) = 0) (huw : u ⬝ᵥ w = 1)
  (hC : (A - y • 1) * C = Matrix.vecMulVec w u - 1)

/-- `coker (twMat A Y) → coker (Y - y)`, induced by `u`. -/
def rTwCokerHom₀ : cokernel (twMat A Y) ⟶ cokernel (Y - y • 𝟙 G) :=
  cokernel.desc _ (rRowHom u G ≫ cokernel.π _) (by
    rw [← Category.assoc, rTwMat_rowHom A Y y u hu, Category.assoc,
      show y • 𝟙 G - Y = -(Y - y • 𝟙 G) by abel, Preadditive.neg_comp, cokernel.condition,
      neg_zero, Limits.comp_zero])

@[reassoc]
theorem r_π_twCokerHom₀ : cokernel.π (twMat A Y) ≫ rTwCokerHom₀ A Y y u hu =
    rRowHom u G ≫ cokernel.π _ := cokernel.π_desc _ _ _

/-- `coker (twEnd A Y - y) → coker (Y - y)`, induced by `u`. -/
def rTwCokerHom : cokernel (twEnd A Y - y • 𝟙 _) ⟶ cokernel (Y - y • 𝟙 G) :=
  cokernel.desc _ (rTwCokerHom₀ A Y y u hu) (by
    refine coequalizer.hom_ext ?_
    change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
    rw [Preadditive.sub_comp, Preadditive.comp_sub, π_twEnd_assoc, r_π_twCokerHom₀,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, r_π_twCokerHom₀,
      ← Category.assoc, rMap_rowHom, Category.assoc, ← Linear.comp_smul, ← Preadditive.comp_sub]
    rw [show Y ≫ cokernel.π (Y - y • 𝟙 G) - y • cokernel.π (Y - y • 𝟙 G) =
        (Y - y • 𝟙 G) ≫ cokernel.π _ by
      rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp],
      cokernel.condition, Limits.comp_zero, Limits.comp_zero])

omit [HasCokernels 𝒞] in
@[reassoc]
theorem rMap_sub_π [HasCokernel (twMat A Y)] :
    (biprod.map Y Y - y • 𝟙 _) ≫ cokernel.π (twMat A Y) =
      cokernel.π (twMat A Y) ≫ (twEnd A Y - y • 𝟙 _) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, π_twEnd, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

omit [HasCokernels 𝒞] in
theorem rColHom_sub {G : 𝒞} (Y : G ⟶ G) (y : K) (w : Fin 2 → K) :
    (Y - y • 𝟙 G) ≫ rColHom w G = rColHom w G ≫ (biprod.map Y Y - y • 𝟙 _) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, rColHom_map, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- `coker (Y - y) → coker (twEnd A Y - y)`, induced by `w`. -/
def rTwCokerInv : cokernel (Y - y • 𝟙 G) ⟶ cokernel (twEnd A Y - y • 𝟙 _) :=
  cokernel.desc _ (rColHom w G ≫ cokernel.π (twMat A Y) ≫ cokernel.π _) (by
    rw [reassoc_of% (rColHom_sub Y y w), rMap_sub_π_assoc, cokernel.condition, Limits.comp_zero,
      Limits.comp_zero])

omit [HasCokernels 𝒞] in
theorem rMatHom_add (M M' : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    rMatHom (M + M') G = rMatHom M G + rMatHom M' G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [rMatHom, Biprod.ofComponents, add_smul, Preadditive.add_comp]

theorem rMatHom_sub_π_π :
    rMatHom (A - y • 1) G ≫ cokernel.π (twMat A Y) ≫ cokernel.π (twEnd A Y - y • 𝟙 _) = 0 := by
  rw [show rMatHom (A - y • 1) G = twMat A Y + (biprod.map Y Y - y • 𝟙 _) by
      rw [rTwMat_eq, rMatHom_sub_smul]; abel, Preadditive.add_comp, cokernel.condition_assoc,
    rMap_sub_π_assoc, cokernel.condition, Limits.comp_zero, Limits.zero_comp, zero_add]

include hu huw hC in
/-- **The fibrewise twist calculus.** For a constant matrix `A` with `A - y` of rank one,
`coker (twEnd A Y - y) ≅ coker (Y - y)`. -/
def rTwCokerIso : cokernel (twEnd A Y - y • 𝟙 _) ≅ cokernel (Y - y • 𝟙 G) where
  hom := rTwCokerHom A Y y u hu
  inv := rTwCokerInv A Y y w
  hom_inv_id := by
    refine coequalizer.hom_ext (coequalizer.hom_ext ?_)
    change cokernel.π _ ≫ cokernel.π _ ≫ _ = cokernel.π _ ≫ cokernel.π _ ≫ 𝟙 _
    have hv : Matrix.vecMulVec w u = (A - y • 1) * C + 1 := by rw [hC]; abel
    simp only [rTwCokerHom, rTwCokerInv, cokernel.π_desc_assoc, r_π_twCokerHom₀_assoc,
      cokernel.π_desc, Category.comp_id]
    rw [reassoc_of% (rRowHom_colHom u w G), hv, rMatHom_add, ← rMatHom_comp, rMatHom_one,
      Preadditive.add_comp, Category.assoc, rMatHom_sub_π_π, Limits.comp_zero, zero_add,
      Category.id_comp]
  inv_hom_id := by
    refine coequalizer.hom_ext ?_
    change cokernel.π _ ≫ _ = cokernel.π _ ≫ 𝟙 _
    simp only [rTwCokerHom, rTwCokerInv, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc,
      r_π_twCokerHom₀, Category.comp_id]
    rw [reassoc_of% (rColHom_rowHom u w G), huw, one_smul, Category.id_comp]

end CokerRing

/-! ### Rank one over a ring -/

section RankOneRing

variable {R : Type*} [CommRing R]

/-- **Rank-one data over a ring**: a `2 × 2` matrix with `det = 0` and an invertible entry. -/
theorem rankOne_data_of_unit (p q r s t : R) (hd : p * s - q * r = 0) (i j : Fin 2)
    (ht : !![p, q; r, s] i j * t = 1) :
    ∃ (u w : Fin 2 → R) (C : Matrix (Fin 2) (Fin 2) R), Matrix.vecMul u !![p, q; r, s] = 0 ∧
      u ⬝ᵥ w = 1 ∧ !![p, q; r, s] * C = Matrix.vecMulVec w u - 1 := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val'] at ht
  · refine ⟨![r, -p], ![0, -t], !![-t, 0; 0, 0], ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp only [Matrix.vecMul, dotProduct, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.sum_univ_two, neg_mul, Pi.zero_apply] <;>
        grind
    · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul, neg_neg, zero_add]
      grind
    · ext k l; fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_mul,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
          Matrix.smul_cons,
          smul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul,
          add_zero, Matrix.add_cons, Matrix.empty_add_empty, Matrix.empty_mul,
          Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.vecMulVec, Matrix.sub_apply,
          zero_mul,
          neg_mul, neg_neg, neg_zero, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Matrix.one_apply_ne, sub_self, sub_zero, zero_sub, neg_inj] <;>
        grind
  · refine ⟨![s, -q], ![0, -t], !![0, 0; -t, 0], ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp only [Matrix.vecMul, dotProduct, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.sum_univ_two, neg_mul, Pi.zero_apply] <;>
        grind
    · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul, neg_neg, zero_add]
      grind
    · ext k l; fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_mul,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
          Matrix.smul_cons,
          smul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul,
          add_zero, zero_add, Matrix.add_cons, Matrix.empty_add_empty, Matrix.empty_mul,
          Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.vecMulVec, Matrix.sub_apply,
          zero_mul,
          neg_mul, neg_neg, neg_zero, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Matrix.one_apply_ne, sub_self, sub_zero, zero_sub, neg_inj] <;>
        grind
  · refine ⟨![r, -p], ![t, 0], !![0, -t; 0, 0], ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp only [Matrix.vecMul, dotProduct, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.sum_univ_two, neg_mul, Pi.zero_apply] <;>
        grind
    · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      grind
    · ext k l; fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_mul,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
          Matrix.smul_cons,
          smul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul,
          add_zero, Matrix.add_cons, Matrix.empty_add_empty, Matrix.empty_mul,
          Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.vecMulVec, Matrix.sub_apply,
          zero_mul,
          neg_zero, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Matrix.one_apply_ne, sub_self, sub_zero, zero_sub, neg_inj] <;>
        grind
  · refine ⟨![s, -q], ![t, 0], !![0, 0; 0, -t], ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> simp only [Matrix.vecMul, dotProduct, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.sum_univ_two, neg_mul, Pi.zero_apply] <;>
        grind
    · simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      grind
    · ext k l; fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_mul,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
          Matrix.smul_cons,
          smul_eq_mul, mul_neg, mul_zero, Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul,
          add_zero, zero_add, Matrix.add_cons, Matrix.empty_add_empty, Matrix.empty_mul,
          Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.vecMulVec, Matrix.sub_apply,
          zero_mul,
          neg_zero, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Matrix.one_apply_ne, sub_self, sub_zero, zero_sub, neg_inj] <;>
        grind

end RankOneRing

/-! ### The `ℂ`-points of the chart (Nullstellensatz) -/

section Points

open MonoidalCategory EigenQuotient DoubleCover

variable {f : Polynomial ℂ}

instance : Algebra.FiniteType ℂ (Chart₀ f) :=
  Algebra.FiniteType.trans (S := Polynomial ℂ) inferInstance inferInstance

instance : IsJacobsonRing (Chart₀ f) := isJacobsonRing_of_finiteType (A := ℂ)

/-- Every maximal ideal of `B = ℂ[l][y]/(y² - f)` is the kernel of a `ℂ`-point of the chart. -/
theorem exists_point_of_isMaximal (𝔪 : Ideal (Chart₀ f)) [𝔪.IsMaximal] :
    ∃ τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f, ∀ b, ptHom τ b = 0 ↔ b ∈ 𝔪 := by
  let K := Chart₀ f ⧸ 𝔪
  let : Field K := Ideal.Quotient.field 𝔪
  have : Module.Finite ℂ K := finite_of_finite_type_of_isJacobsonRing ℂ K
  let e : ℂ ≃+* K := RingEquiv.ofBijective (algebraMap ℂ K)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := K))
  let φ : Chart₀ f →+* ℂ := e.symm.toRingHom.comp (Ideal.Quotient.mk 𝔪)
  have hφ : φ.comp (algebraMap ℂ (Chart₀ f)) = RingHom.id ℂ := by
    ext c
    change e.symm (algebraMap ℂ K c) = c
    exact e.symm_apply_apply c
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom φ)) ?_, fun b => ?_⟩
  · change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
    exact Spec.map_id _
  · change (Spec.preimage (Spec.map (CommRingCat.ofHom φ))).hom b = 0 ↔ _
    rw [Spec.preimage_map, CommRingCat.hom_ofHom]
    change e.symm (Ideal.Quotient.mk 𝔪 b) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- The matrix `N - y` over `B`. -/
def chartMat (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) : Matrix (Fin 2) (Fin 2) (Chart₀ f) :=
  N.map (algebraMap (Polynomial ℂ) (Chart₀ f)) -
    (QuadraticAlgebra.omega : Chart₀ f) • (1 : Matrix (Fin 2) (Fin 2) (Chart₀ f))

theorem chartMat_map_ptHom (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) :
    (chartMat N).map (ptHom τ) = N.map (Polynomial.eval (ptL τ)) - ptY τ • 1 := by
  have h : ∀ p, ptHom τ (algebraMap (Polynomial ℂ) (Chart₀ f) p) = p.eval (ptL τ) :=
    fun p => RingHom.congr_fun (ptHom_comp_algebraMap τ) p
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [chartMat, h, ptY]
  · simp [chartMat, h, Matrix.one_apply_ne hij]

theorem chartMat_det_eq_zero (hf : f ≠ 0) {N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)}
    (h : RankOneOn f N) : (chartMat (f := f) N).det = 0 := by
  have hmem : (chartMat (f := f) N).det ∈ (⊥ : Ideal (Chart₀ f)).jacobson := by
    refine Ideal.mem_sInf.2 fun 𝔪 ⟨_, h𝔪⟩ => ?_
    obtain ⟨τ, hτ⟩ := exists_point_of_isMaximal 𝔪
    rw [← hτ, RingHom.map_det, RingHom.mapMatrix_apply, chartMat_map_ptHom]
    exact (h τ).2
  have := isReduced_chart₀ (k := ℂ) two_ne_zero hf
  rwa [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced] at hmem

theorem span_chartMat_eq_top {N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)} (h : RankOneOn f N) :
    Ideal.span (Set.range fun ij : Fin 2 × Fin 2 => chartMat (f := f) N ij.1 ij.2) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨τ, hτ⟩ := exists_point_of_isMaximal 𝔪
  refine (h τ).1 (sub_eq_zero.1 ?_)
  rw [← chartMat_map_ptHom]
  ext i j
  exact (hτ _).2 (hle (Ideal.subset_span ⟨(i, j), rfl⟩))

end Points

/-! ### The twist on an open of the chart where `N - y` has an invertible entry -/

section Local

open MonoidalCategory EigenQuotient DoubleCover SpecLocus PencilFamily PencilChart PencilEnd
open PencilEndFibre ProductSigma
open Stacks.RegularSequence (globalSmulCenter)

attribute [local instance] famLinear
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {X : Over (Spec (.of ℂ))} {f : Polynomial ℂ} (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
  (G : (fam X).Modules) (Y : G ⟶ G) {P : Scheme.{0}} (ι : P ⟶ prodChart₀ X f) {R : Type}
  [CommRing R] (q : P ⟶ Spec (.of R)) (χ : Polynomial ℂ →+* R) (yR : R)
  (hy : ι.appTop.hom (chartY X f) = q.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom yR))
  (hw : (ι ≫ toFam₀ X (f := f)) ≫ famA X = q ≫ Spec.map (CommRingCat.ofHom χ))
  (u w : Fin 2 → R) (C : Matrix (Fin 2) (Fin 2) R)
  (hu : Matrix.vecMul u (N.map χ - yR • 1) = 0) (huw : u ⬝ᵥ w = 1)
  (hC : (N.map χ - yR • 1) * C = Matrix.vecMulVec w u - 1)

include hy hw hu huw hC in
/-- On `P`, over which `N - y` has rank-one data with coefficients in `R`, the restriction of the
eigen-quotient of the twist is that of the untwisted pair. -/
def localTwistIso :
    (Scheme.Modules.pullback ι).obj (chartQuot X f (cokernel (twMat N Y)) (twEnd N Y)) ≅
      (Scheme.Modules.pullback ι).obj (chartQuot X f G Y) :=
  letI := Scheme.Modules.linearOverBase q
  have hsc : ∀ M : P.Modules, (globalSmulCenter P (ι.appTop.hom (chartY X f))).app M =
      yR • 𝟙 M := fun M => by
    rw [hy, smul_eq_comp_globalSmulCenter q yR (𝟙 M), Category.id_comp]
  have hF : ∀ (a : Polynomial ℂ) {M M' : (fam X).Modules} (v : M ⟶ M'),
      (Scheme.Modules.pullback (ι ≫ toFam₀ X (f := f))).map (a • v) =
        χ a • (Scheme.Modules.pullback (ι ≫ toFam₀ X (f := f))).map v :=
    fun a _ _ v => pullback_map_smul (famA X) q _ χ hw a v
  baseChangeIso _ _ ι _ _ ≪≫
    cokernelIsoOfEq (by rw [eigenMap, hsc]) ≪≫
    cokernel.mapIso _ _
      (twPullIso (Scheme.Modules.pullback (ι ≫ toFam₀ X (f := f))) χ hF N Y)
      (twPullIso (Scheme.Modules.pullback (ι ≫ toFam₀ X (f := f))) χ hF N Y)
      (by rw [Preadditive.sub_comp, Preadditive.comp_sub, twPullIso_comm, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Category.comp_id]) ≪≫
    rTwCokerIso _ _ yR u w C hu huw hC ≪≫
    cokernelIsoOfEq (by rw [eigenMap, hsc]) ≪≫
    (baseChangeIso _ _ ι _ _).symm

end Local

/-! ### The cover of the chart by the opens `D(N_ij - δ_ij y)` -/

section Cover

open MonoidalCategory EigenQuotient DoubleCover SpecLocus PencilFamily PencilChart PencilEnd
open PencilEndFibre ProductSigma

variable (X : Over (Spec (.of ℂ))) {f : Polynomial ℂ} (h : Chart₀ f)

/-- `X × D(h) ⊆ X × Spec B`. -/
abbrev coverP : Scheme.{0} :=
  pullback (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f)))))
    (Spec.map (CommRingCat.ofHom (algebraMap (Chart₀ f) (Localization.Away h))))

/-- The open immersion `X × D(h) ⟶ X × Spec B`. -/
abbrev coverι : coverP X h ⟶ prodChart₀ X f := pullback.fst _ _

/-- The projection `X × D(h) ⟶ Spec B_h`. -/
abbrev coverq : coverP X h ⟶ Spec (.of (Localization.Away h)) := pullback.snd _ _

theorem coverι_chartY : (coverι X h).appTop.hom (chartY X f) =
    (coverq X h).appTop.hom ((Scheme.ΓSpecIso (.of (Localization.Away h))).inv.hom
      (algebraMap (Chart₀ f) (Localization.Away h) QuadraticAlgebra.omega)) := by
  rw [chartY, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.condition,
    comp_specMap_appTop]

theorem coverι_famA : (coverι X h ≫ toFam₀ X (f := f)) ≫ famA X = coverq X h ≫
    Spec.map (CommRingCat.ofHom ((algebraMap (Chart₀ f) (Localization.Away h)).comp
      (algebraMap (Polynomial ℂ) (Chart₀ f)))) := by
  rw [Category.assoc, famA, toFam₀, baseMap_snd, ← Category.assoc, pullback.condition,
    Category.assoc, chartMap₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem iSup_coverι {ι : Type*} (g : ι → Chart₀ f) (hg : Ideal.span (Set.range g) = ⊤) :
    ⨆ i, (coverι X (g i)).opensRange = ⊤ := by
  rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff] at hg
  refine eq_top_iff.2 fun x _ => ?_
  have hz : (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Chart₀ f))))).base x
      ∈ (⨆ i, PrimeSpectrum.basicOpen (g i) : TopologicalSpace.Opens (PrimeSpectrum (Chart₀ f))) :=
    hg ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨i, ?_⟩
  rw [Scheme.Hom.mem_opensRange]
  change x ∈ Set.range ⇑(coverι X (g i))
  rw [Scheme.Pullback.range_fst, Set.mem_preimage, Spec.map_base]
  have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away (g i)) (g i)
  have hi' : _ ∈ (PrimeSpectrum.basicOpen (g i) : Set (PrimeSpectrum (Chart₀ f))) := hi
  rw [← hr] at hi'
  exact hi'

end Cover

/-! ### Invertibility of the twist -/

section Invertible

open MonoidalCategory EigenQuotient DoubleCover SpecLocus PencilFamily PencilChart PencilEnd
open PencilEndFibre ProductSigma

attribute [local instance] famLinear

variable {X : Over (Spec (.of ℂ))} {f : Polynomial ℂ}

theorem chartMat_map {S : Type*} [CommRing S] (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (σ : Chart₀ f →+* S) : (chartMat (f := f) N).map σ =
      N.map (σ.comp (algebraMap (Polynomial ℂ) (Chart₀ f))) - σ QuadraticAlgebra.omega • 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [chartMat]
  · simp [chartMat, Matrix.one_apply_ne hab]

/-- Rank-one data for `N - y` over `B_h`, `h` an entry of `N - y`. -/
theorem exists_rankOne_away (hf : f ≠ 0) {N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)}
    (hN : RankOneOn f N) (i j : Fin 2) :
    let σ := algebraMap (Chart₀ f) (Localization.Away (chartMat (f := f) N i j))
    ∃ (u w : Fin 2 → Localization.Away (chartMat (f := f) N i j))
      (C : Matrix (Fin 2) (Fin 2) (Localization.Away (chartMat (f := f) N i j))),
      Matrix.vecMul u (N.map (σ.comp (algebraMap (Polynomial ℂ) (Chart₀ f))) -
          σ QuadraticAlgebra.omega • 1) = 0 ∧ u ⬝ᵥ w = 1 ∧
        (N.map (σ.comp (algebraMap (Polynomial ℂ) (Chart₀ f))) - σ QuadraticAlgebra.omega • 1) *
          C = Matrix.vecMulVec w u - 1 := by
  intro σ
  set M := (chartMat (f := f) N).map σ with hMdef
  have hM : N.map (σ.comp (algebraMap (Polynomial ℂ) (Chart₀ f))) -
      σ QuadraticAlgebra.omega • 1 = M := (chartMat_map N σ).symm
  have hd : M.det = 0 := by
    rw [hMdef, ← RingHom.mapMatrix_apply, ← RingHom.map_det, chartMat_det_eq_zero hf hN,
      map_zero]
  obtain ⟨t, ht⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
    (chartMat (f := f) N i j)) (chartMat (f := f) N i j)).exists_right_inv
  have he := Matrix.eta_fin_two M
  rw [Matrix.det_fin_two] at hd
  obtain ⟨u, w, C, h1, h2, h3⟩ := rankOne_data_of_unit (M 0 0) (M 0 1) (M 1 0) (M 1 1) t hd i j
    (by rw [← he]; exact ht)
  rw [← he, ← hM] at h1 h3
  exact ⟨u, w, C, h1, h2, h3⟩

/-- **The twist of an invertible eigen-quotient by a matrix of rank one at every `ℂ`-point is
invertible**, on one chart. -/
theorem isInvertible_chartQuot_twist (hf : f ≠ 0) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (hN : RankOneOn f N) (G : (fam X).Modules) (Y : G ⟶ G)
    (hinv : Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f G Y)) :
    Stacks.SheafOfModules.IsInvertible (X ⊗ chartBase f).left.presheaf
      (X ⊗ chartBase f).left.ringCatIsSheaf (chartQuot X f (cokernel (twMat N Y)) (twEnd N Y)) := by
  refine (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 ?_
  refine Stacks.SheafOfModules.isInvertibleModule_of_restrict_openImmersions
    (fun ij : Fin 2 × Fin 2 => coverι X (chartMat (f := f) N ij.1 ij.2)) _
    (iSup_coverι X _ (span_chartMat_eq_top hN)) fun ij => ?_
  obtain ⟨u, w, C, hu, huw, hC⟩ := exists_rankOne_away hf hN ij.1 ij.2
  let h := chartMat (f := f) N ij.1 ij.2
  have : Stacks.SheafOfModules.IsInvertible (prodChart₀ X f).presheaf
      (structureSheafRing (prodChart₀ X f).toRingedSpace).property (chartQuot X f G Y) := hinv
  have hP := Stacks.Modules.isInvertible_pullback (coverι X h) (chartQuot X f G Y)
  have e := ((Scheme.Modules.restrictFunctorIsoPullback (coverι X h)).app _ ≪≫
    localTwistIso N G Y (coverι X h) (coverq X h)
      ((algebraMap (Chart₀ f) (Localization.Away h)).comp (algebraMap (Polynomial ℂ) (Chart₀ f)))
      _ (coverι_chartY X h) (coverι_famA X h) u w C hu huw hC).symm
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.SheafOfModules.isInvertible_of_iso _ _ e)

variable (X) in
/-- **(2b)** `TwistInvertible X`. -/
theorem twistInvertible : TwistInvertible X := by
  intro C c f f₁ hf hf₁ _ _ h₀ h₁ ⟨i₀, i₁⟩
  exact ⟨isInvertible_chartQuot_twist hf _ h₀ C.G₀ C.Y₀ i₀,
    isInvertible_chartQuot_twist hf₁ _ h₁ C.G₁ C.Y₁ i₁⟩

end Invertible

/-! ### M5 from the normalisation alone -/

section Target

open Stacks.AlgebraicGeometry.ReflexiveModules KLVanish DegDiv ExceptionalCurveContraction
open SpectralTypesAssembly DegreeGMinusOne IncidenceRational Rigidity

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- **M5 at `x` from the normalisation data alone.** -/
theorem m5At_of_m5Normalisation (x : X.left) (hNorm : M5NormalisationAt X L n x) :
    M5At X L n x :=
  m5At_of_twistInvertible hdim hamp hn hh0 hNS (twistInvertible X) x hNorm

/-- **`SplitThinPoint` from the normalisation data** at every non-rational point. -/
theorem splitThinPoint_of_m5Normalisation
    (hNorm : ∀ x : X.left, IsNonRationalPoint X x → M5NormalisationAt X L n x) :
    SplitThinPoint X L n :=
  splitThinPoint_of_twistInvertible hdim hamp hn hh0 hNS (twistInvertible X) hNorm

/-- **Petri for pencils in degree `g - 1` from the normalisation data** at every non-rational
point. -/
theorem petri_pencils_degree_gMinusOne_of_m5Normalisation
    (hNorm : ∀ x : X.left, IsNonRationalPoint X x → M5NormalisationAt X L n x) :
    Generically X L n (fun t =>
      IsSmoothCurveOfGenus X L t (n + 1) ∧ ∀ d : ℕ, PetriCondition' (curveOf X L t) 1 d) :=
  petri_pencils_degree_gMinusOne_of_m5At hdim hamp hn hh0 hNS fun x hx =>
    m5At_of_m5Normalisation hdim hamp hn hh0 hNS x (hNorm x hx)

end Target

end AbelianPetri.Spectral.Reconstruct
