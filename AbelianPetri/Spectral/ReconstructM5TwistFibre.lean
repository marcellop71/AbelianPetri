/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5Plan

/-!
# M5, input (3c): the fibrewise twist calculus

## Proved here

* `rankOne_data`: a nonzero `2 × 2` complex matrix `B` with `det B = 0` has a row `u` with
  `u B = 0`, a column `w` with `u · w = 1` and a matrix `C` with `B C = w u - 1`.
* `rMatHom`, …, `rTwCokerIso` (abstract, any `K`-linear preadditive category with biproducts and
  cokernels, `K` a commutative ring): for an endomorphism `Y` of `M`, a scalar `y` and a constant
  matrix `A` such that `A - y` has rank-one data `u`, `w`, `C`,
  `coker (twEnd A Y - y) ≅ coker (Y - y)`. This is
  `(M ⊗ K²) / (A ⊗ 1 - 1 ⊗ Y, Y - y) = (M / (Y - y)) ⊗ coker (A - y) ≅ M / (Y - y)`
  (`rTwCokerIso`: `u` gives the map, `w` its inverse, `C` the relation `w u - 1 = (A - y) C`).
  Used here over `ℂ`, in `ReconstructM5TwistInv` over localisations of the chart ring.
* `twPullIso`, `twPullIso_comm`: an additive functor preserving the cokernel carries the twist
  by `N` to the twist by `χ N`.
* `twistFibreIso`: on a chart, the fibre over `τ = (l, y)` of the eigen-quotient of the twist is
  that of the untwisted pair, when `N(l) - y` has rank one (`chartFibreIso`, restriction to the
  fibre evaluates the polynomial scalars, `rTwCokerIso`).
* `twistFibre : TwistFibre X` (3c).

## Not proved here

The global twist (`ℒ ⊗ P_N` on `X × B`) and the invertibility of its eigen-quotients (2b).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

/-! ### Linear algebra -/

section LinAlg

/-- **Rank-one data.** -/
theorem rankOne_data (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B ≠ 0) (hd : B.det = 0) :
    ∃ (u w : Fin 2 → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ), Matrix.vecMul u B = 0 ∧
      u ⬝ᵥ w = 1 ∧ B * C = Matrix.vecMulVec w u - 1 := by
  rw [Matrix.det_fin_two] at hd
  set p := B 0 0
  set q := B 0 1
  set r := B 1 0
  set s := B 1 1
  have hBe : B = !![p, q; r, s] := Matrix.eta_fin_two B
  by_cases hr : r = 0
  · by_cases hp : p = 0
    · by_cases hs : s = 0
      · have hq : q ≠ 0 := by
          intro hq
          exact hB (by rw [hBe, hp, hq, hr, hs]; ext i j; fin_cases i <;> fin_cases j <;> rfl)
        refine ⟨![0, -q], ![0, -q⁻¹], !![0, 0; -q⁻¹, 0], ?_, ?_, ?_⟩
        · rw [hBe]; ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, hr, hs]
        · norm_num [dotProduct, hq]
        · rw [hBe]; ext i j; fin_cases i <;> fin_cases j <;>
            norm_num [Matrix.vecMulVec, hs, hp, hr, hq, mul_inv_cancel₀ hq]
      · refine ⟨![s, -q], ![s⁻¹, 0], !![0, 0; 0, -s⁻¹], ?_, ?_, ?_⟩
        · rw [hBe]; ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, hr, hp, mul_comm]
        · norm_num [dotProduct, hs]
        · rw [hBe]; ext i j; fin_cases i <;> fin_cases j <;>
            norm_num [Matrix.vecMulVec, hp, hr, hs, mul_inv_cancel₀ hs, mul_comm]
    · have hs : s = 0 := by
        have : p * s = 0 := by rw [hr] at hd; linear_combination hd
        exact (mul_eq_zero.1 this).resolve_left hp
      refine ⟨![0, 1], ![0, 1], !![-p⁻¹, 0; 0, 0], ?_, ?_, ?_⟩
      · rw [hBe]; ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, hr, hs]
      · norm_num [dotProduct]
      · rw [hBe]; ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.vecMulVec, hs, hr, hp, mul_inv_cancel₀ hp]
  · have hqr : r * q = p * s := by linear_combination -hd
    refine ⟨![r, -p], ![r⁻¹, 0], !![0, -r⁻¹; 0, 0], ?_, ?_, ?_⟩
    · rw [hBe]; ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, hqr, mul_comm]
    · norm_num [dotProduct, hr]
    · rw [hBe]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.vecMulVec, hr, mul_inv_cancel₀ hr, mul_comm]

end LinAlg

/-! ### The cokernel calculus (scalars in a commutative ring) -/

section Coker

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

end Coker

/-! ### The twist under an additive functor -/

section Functor

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {A : Type*} [CommRing A] [Linear A 𝒞]
  {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [HasBinaryBiproducts 𝒟]
  {B : Type*} [CommRing B] [Linear B 𝒟]
  (F : 𝒞 ⥤ 𝒟) [F.Additive] (χ : A →+* B)
  (hF : ∀ (a : A) {M N : 𝒞} (u : M ⟶ N), F.map (a • u) = χ a • F.map u)
  (N : Matrix (Fin 2) (Fin 2) A) {G : 𝒞} (Y : G ⟶ G) [HasCokernel (twMat N Y)]
  [HasCokernel (twMat (N.map χ) (F.map Y))] [HasCokernel (F.map (twMat N Y))]
  [PreservesColimit (parallelPair (twMat N Y) 0) F] [PreservesBinaryBiproducts F]

/-- `F (coker (N ⊗ 1 - 1 ⊗ Y)) ≅ coker (χ N ⊗ 1 - 1 ⊗ F Y)`. -/
def twPullIso : F.obj (cokernel (twMat N Y)) ≅ cokernel (twMat (N.map χ) (F.map Y)) :=
  PreservesCokernel.iso F (twMat N Y) ≪≫
    cokernel.mapIso _ _ (F.mapBiprod G G) (F.mapBiprod G G) (map_twMat F χ hF N Y)

@[reassoc]
theorem map_π_twPullIso : F.map (cokernel.π (twMat N Y)) ≫ (twPullIso F χ hF N Y).hom =
    (F.mapBiprod G G).hom ≫ cokernel.π _ := by
  rw [twPullIso, Iso.trans_hom, map_π_preservesCokernel_iso_assoc]
  exact cokernel.π_desc _ _ _

theorem twPullIso_comm : F.map (twEnd N Y) ≫ (twPullIso F χ hF N Y).hom =
    (twPullIso F χ hF N Y).hom ≫ twEnd (N.map χ) (F.map Y) := by
  have : Epi (F.map (cokernel.π (twMat N Y))) := by
    have h := map_π_preservesCokernel_iso F (twMat N Y)
    rw [← Iso.eq_comp_inv] at h
    rw [h]
    infer_instance
  rw [← cancel_epi (F.map (cokernel.π (twMat N Y))), ← Functor.map_comp_assoc, π_twEnd,
    Functor.map_comp, Category.assoc, map_π_twPullIso, map_π_twPullIso_assoc, π_twEnd,
    map_biprod_map_mapBiprod_assoc]

end Functor

/-! ### On the fibres of the chart -/

section Fibre

open MonoidalCategory CartesianMonoidalCategory
open Stacks.RegularSequence (globalSmulCenter)
open SpecLocus PencilFamily PencilChart PencilEnd EigenQuotient PencilEndFibre

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {X : Over (Spec (.of ℂ))}

/-- Multiplication by the constant `y` is `y • 𝟙`. -/
theorem globalSmulCenter_const (y : ℂ) (M : X.left.Modules) :
    (globalSmulCenter X.left (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom y))).app M =
      y • 𝟙 M := by
  rw [const_smul_eq y (𝟙 M), Category.id_comp]

/-- Restriction to the fibre over `l` evaluates the polynomial scalars at `l`. -/
theorem fibreSection_map_smul (l : ℂ) (a : Polynomial ℂ) {M N : (fam X).Modules} (u : M ⟶ N) :
    (Scheme.Modules.pullback (fibreSection X l)).map (a • u) =
      Polynomial.evalRingHom l a • (Scheme.Modules.pullback (fibreSection X l)).map u := by
  have h := pullback_fibreSection_map_smul l a u
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear] at h
  exact h

variable (f : Polynomial ℂ) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (G : (fam X).Modules)
  (Y : G ⟶ G) (τ : 𝟙_ (Over (Spec (.of ℂ))) ⟶ chartBase f) (u w : Fin 2 → ℂ)
  (C : Matrix (Fin 2) (Fin 2) ℂ)
  (hu : Matrix.vecMul u (N.map (Polynomial.evalRingHom (ptL τ)) - ptY τ • 1) = 0)
  (huw : u ⬝ᵥ w = 1)
  (hC : (N.map (Polynomial.evalRingHom (ptL τ)) - ptY τ • 1) * C = Matrix.vecMulVec w u - 1)

include hu huw hC in
/-- **The fibrewise twist calculus on a chart.** -/
def twistFibreIso :
    fibreQuot f (cokernel (twMat N Y)) (twEnd N Y) τ ≅ fibreQuot f G Y τ :=
  chartFibreIso X τ _ _ ≪≫
    cokernelIsoOfEq (by rw [eigenMap, globalSmulCenter_const]) ≪≫
    cokernel.mapIso _ _
      (twPullIso (Scheme.Modules.pullback (fibreSection X (ptL τ)))
        (Polynomial.evalRingHom (ptL τ)) (fibreSection_map_smul (ptL τ)) N Y)
      (twPullIso (Scheme.Modules.pullback (fibreSection X (ptL τ)))
        (Polynomial.evalRingHom (ptL τ)) (fibreSection_map_smul (ptL τ)) N Y)
      (by rw [Preadditive.sub_comp, Preadditive.comp_sub, twPullIso_comm, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Category.comp_id]) ≪≫
    rTwCokerIso _ _ (ptY τ) u w C hu huw hC ≪≫
    cokernelIsoOfEq (by rw [eigenMap, globalSmulCenter_const]) ≪≫
    (chartFibreIso X τ G Y).symm

variable (X) in
/-- **(3c) The fibrewise twist calculus**: twisting by a matrix of rank one on the fibres does
not change the fibres of the eigen-quotients. -/
theorem twistFibre : TwistFibre X := by
  intro C c f f₁ h₀ h₁
  refine ⟨fun τ => ?_, fun τ => ?_⟩
  · obtain ⟨hne, hdet⟩ := h₀ τ
    obtain ⟨u, w, D, hu, huw, hD⟩ := rankOne_data _ (sub_ne_zero.2 hne) hdet
    exact ⟨twistFibreIso f (mat C.m c) C.G₀ C.Y₀ τ u w D hu huw hD⟩
  · obtain ⟨hne, hdet⟩ := h₁ τ
    obtain ⟨u, w, D, hu, huw, hD⟩ := rankOne_data _ (sub_ne_zero.2 hne) hdet
    exact ⟨twistFibreIso f₁ (matInf C.m c) C.G₁ C.Y₁ τ u w D hu huw hD⟩

end Fibre

end AbelianPetri.Spectral.Reconstruct
