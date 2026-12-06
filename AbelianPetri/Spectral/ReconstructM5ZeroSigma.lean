/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5ZeroPlan
import AbelianPetri.Spectral.ReconstructM5LineMatrix

/-!
# The `N`-twist of the double-cover configuration `σ` (step R4a of `MatTwist`)

On the double cover `Σ : y² = f`, `σ` (`sigmaConfig`) is the configuration of `𝒜 = 𝒪 ⊕ 𝒪 y`
with `y` acting by `[[0, f], [1, 0]]` on chart `0`, by `[[0, f₁], [1, 0]]` (`f₁` the reflection
of `f` in degree `2m`) on chart `∞`, glued by `famO2Glue` followed by `diag (1, T^m)`.

Proved here:
* generic block-matrix calculus on `(G ⊞ G) ⊞ (G ⊞ G)` in a `K`-linear preadditive category
  (`qMat`, `dMat`, `lMat`, `twMat_rMatHom`, `biprod_map_rMatHom`) and `splitCokerIso`: a
  cokernel computed from a retraction and a homotopy;
* `sigmaChartIso`: on one chart, `coker (N ⊗ 1 - 1 ⊗ y) ≅ 𝒪²` for `N` traceless with
  `N² = g = y²`, intertwining `N ⊗ 1` with `N`;
* gluings given by matrices of Laurent polynomials (`glue2M`, `glue4M`, `glue4M_dMat`);
* `twistSigmaIso` (**R4a**): for `N² = f`, `tr N = 0`, entries of degree `≤ m`,
  `twistConfig σ N ≅ matConfig N`.

Not proved here: step R4b and `MatTwist` itself (`ReconstructM5ZeroBeta.lean`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

section Blocks

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {K : Type*} [CommRing K] [Linear K 𝒞]

/-- The index set of `(G ⊞ G) ⊞ (G ⊞ G)`: (outer, inner). -/
abbrev I4 : Type := Fin 2 × Fin 2

/-- A `4 × 4` matrix acting on `(G ⊞ G) ⊞ (G ⊞ G)` (columns = images of the summands). -/
def qMat (M : Matrix I4 I4 K) (G : 𝒞) : (G ⊞ G) ⊞ (G ⊞ G) ⟶ (G ⊞ G) ⊞ (G ⊞ G) :=
  biprod.desc (biprod.lift (rMatHom (Matrix.of fun j l => M (0, j) (0, l)) G)
      (rMatHom (Matrix.of fun j l => M (1, j) (0, l)) G))
    (biprod.lift (rMatHom (Matrix.of fun j l => M (0, j) (1, l)) G)
      (rMatHom (Matrix.of fun j l => M (1, j) (1, l)) G))

/-- A `2 × 4` matrix `(G ⊞ G) ⊞ (G ⊞ G) ⟶ G ⊞ G`. -/
def dMat (M : Matrix (Fin 2) I4 K) (G : 𝒞) : (G ⊞ G) ⊞ (G ⊞ G) ⟶ G ⊞ G :=
  biprod.desc (rMatHom (Matrix.of fun j l => M j (0, l)) G)
    (rMatHom (Matrix.of fun j l => M j (1, l)) G)

/-- A `4 × 2` matrix `G ⊞ G ⟶ (G ⊞ G) ⊞ (G ⊞ G)`. -/
def lMat (M : Matrix I4 (Fin 2) K) (G : 𝒞) : G ⊞ G ⟶ (G ⊞ G) ⊞ (G ⊞ G) :=
  biprod.lift (rMatHom (Matrix.of fun j l => M (0, j) l) G)
    (rMatHom (Matrix.of fun j l => M (1, j) l) G)

theorem rMatHom_congr {M M' : Matrix (Fin 2) (Fin 2) K} (h : M = M') (G : 𝒞) :
    rMatHom M G = rMatHom M' G := by rw [h]

theorem rMatHom_sub (M M' : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    rMatHom (M - M') G = rMatHom M G - rMatHom M' G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [rMatHom, Biprod.ofComponents, sub_smul]

theorem rMatHom_zero' (G : 𝒞) : rMatHom (0 : Matrix (Fin 2) (Fin 2) K) G = 0 := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [rMatHom, Biprod.ofComponents]

theorem smul_id_eq_rMatHom (c : K) (G : 𝒞) :
    c • 𝟙 (G ⊞ G) = rMatHom (c • (1 : Matrix (Fin 2) (Fin 2) K)) G := by
  rw [rMatHom_smul, rMatHom_one]

@[reassoc]
theorem qMat_comp (M M' : Matrix I4 I4 K) (G : 𝒞) :
    qMat M G ≫ qMat M' G = qMat (M' * M) G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
  simp only [qMat, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_desc_assoc,
    biprod.inl_desc, biprod.inr_desc, Preadditive.add_comp, Category.assoc, biprod.lift_fst,
    biprod.lift_snd, rMatHom_comp, ← rMatHom_add] <;>
  refine rMatHom_congr (K := K) ?_ G <;> ext j l <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

@[reassoc]
theorem qMat_dMat (M : Matrix I4 I4 K) (D : Matrix (Fin 2) I4 K) (G : 𝒞) :
    qMat M G ≫ dMat D G = dMat (D * M) G := by
  apply biprod.hom_ext' <;>
  simp only [qMat, dMat, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_desc,
    biprod.inr_desc, biprod.lift_desc, rMatHom_comp, ← rMatHom_add] <;>
  refine rMatHom_congr (K := K) ?_ G <;> ext j l <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

@[reassoc]
theorem lMat_dMat (L : Matrix I4 (Fin 2) K) (D : Matrix (Fin 2) I4 K) (G : 𝒞) :
    lMat L G ≫ dMat D G = rMatHom (D * L) G := by
  simp only [lMat, dMat, biprod.lift_desc, rMatHom_comp, ← rMatHom_add]
  refine rMatHom_congr (K := K) ?_ G
  ext j l
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

@[reassoc]
theorem dMat_lMat (D : Matrix (Fin 2) I4 K) (L : Matrix I4 (Fin 2) K) (G : 𝒞) :
    dMat D G ≫ lMat L G = qMat (L * D) G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
  simp only [qMat, dMat, lMat, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_desc,
    biprod.inr_desc, Category.assoc, biprod.lift_fst, biprod.lift_snd, rMatHom_comp] <;>
  refine rMatHom_congr (K := K) ?_ G <;> ext j l <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

@[reassoc]
theorem dMat_rMatHom (D : Matrix (Fin 2) I4 K) (R : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    dMat D G ≫ rMatHom R G = dMat (R * D) G := by
  apply biprod.hom_ext' <;>
  simp only [dMat, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_desc,
    biprod.inr_desc, rMatHom_comp] <;>
  refine rMatHom_congr (K := K) ?_ G <;> ext j l <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem qMat_one (G : 𝒞) : qMat (1 : Matrix I4 I4 K) G = 𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
  simp only [qMat, Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
    biprod.lift_snd, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
    biprod.inr_snd] <;>
  first
  | (rw [← rMatHom_one (K := K)]; refine rMatHom_congr (K := K) ?_ G; ext j l
     fin_cases j <;> fin_cases l <;> simp)
  | (rw [← rMatHom_zero' (K := K)]; refine rMatHom_congr (K := K) ?_ G; ext j l; simp)

theorem qMat_sub (M M' : Matrix I4 I4 K) (G : 𝒞) :
    qMat (M - M') G = qMat M G - qMat M' G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
  simp only [qMat, Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
    biprod.lift_snd, Preadditive.sub_comp, Preadditive.comp_sub, ← rMatHom_sub] <;>
  refine rMatHom_congr (K := K) ?_ G <;> ext j l <;> simp

theorem qMat_smul (u : K) (M : Matrix I4 I4 K) (G : 𝒞) : qMat (u • M) G = u • qMat M G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
  simp only [qMat, Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
    biprod.lift_snd, Linear.smul_comp, Linear.comp_smul, ← rMatHom_smul] <;>
  refine rMatHom_congr (K := K) ?_ G <;> ext j l <;> simp

/-- `N ⊗ 1 - 1 ⊗ Y` as a `4 × 4` matrix. -/
def tw4 (N Y : Matrix (Fin 2) (Fin 2) K) : Matrix I4 I4 K :=
  Matrix.of fun p q => N p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) K) p.2 q.2 -
    (1 : Matrix (Fin 2) (Fin 2) K) p.1 q.1 * Y p.2 q.2

/-- `1 ⊗ Y` as a `4 × 4` matrix. -/
def dg4 (Y : Matrix (Fin 2) (Fin 2) K) : Matrix I4 I4 K :=
  Matrix.of fun p q => (1 : Matrix (Fin 2) (Fin 2) K) p.1 q.1 * Y p.2 q.2

theorem twMat_rMatHom (N Y : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    twMat N (rMatHom Y G) = qMat (tw4 N Y) G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
  simp only [twMat, qMat, Biprod.ofComponents, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
    biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
    Limits.comp_zero, Limits.zero_comp, add_zero, zero_add, Category.comp_id,
    biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd,
    smul_id_eq_rMatHom, ← rMatHom_sub] <;>
  refine rMatHom_congr (K := K) ?_ G <;> ext j l <;>
    fin_cases j <;> fin_cases l <;> simp [tw4]

theorem biprod_map_rMatHom (Y : Matrix (Fin 2) (Fin 2) K) (G : 𝒞) :
    biprod.map (rMatHom Y G) (rMatHom Y G) = qMat (dg4 Y) G := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
  simp only [qMat, biprod.inl_map_assoc, biprod.inr_map_assoc, Category.assoc,
    biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, Limits.comp_zero,
    Category.comp_id, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
    biprod.lift_snd] <;>
  first
  | (refine rMatHom_congr (K := K) ?_ G; ext j l; simp [dg4])
  | (rw [← rMatHom_zero' (K := K)]; refine rMatHom_congr (K := K) ?_ G; ext j l; simp [dg4])

end Blocks

/-! ### A cokernel split by a retraction -/

section Split

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]

/-- **A split cokernel**: if `Φ` kills `S`, `Ψ` is a section of `Φ` and `𝟙 - Φ ≫ Ψ` factors
through `S`, then `coker S ≅ B`. -/
def splitCokerIso {A B : 𝒞} (S : A ⟶ A) [HasCokernel S] (Φ : A ⟶ B) (Ψ : B ⟶ A) (H : A ⟶ A)
    (h0 : S ≫ Φ = 0) (h1 : Ψ ≫ Φ = 𝟙 B) (h2 : 𝟙 A - Φ ≫ Ψ = H ≫ S) : cokernel S ≅ B where
  hom := cokernel.desc S Φ h0
  inv := Ψ ≫ cokernel.π S
  hom_inv_id := by
    refine coequalizer.hom_ext ?_
    change cokernel.π S ≫ _ = cokernel.π S ≫ 𝟙 _
    rw [cokernel.π_desc_assoc, Category.comp_id, ← Category.assoc]
    have h : Φ ≫ Ψ = 𝟙 A - H ≫ S := by rw [← h2]; abel
    rw [h, Preadditive.sub_comp, Category.id_comp, Category.assoc, cokernel.condition,
      Limits.comp_zero, sub_zero]
  inv_hom_id := by rw [Category.assoc, cokernel.π_desc, h1]

@[reassoc]
theorem π_splitCokerIso_hom {A B : 𝒞} (S : A ⟶ A) [HasCokernel S] (Φ : A ⟶ B) (Ψ : B ⟶ A)
    (H : A ⟶ A) (h0 : S ≫ Φ = 0) (h1 : Ψ ≫ Φ = 𝟙 B) (h2 : 𝟙 A - Φ ≫ Ψ = H ≫ S) :
    cokernel.π S ≫ (splitCokerIso S Φ Ψ H h0 h1 h2).hom = Φ :=
  cokernel.π_desc _ _ _

end Split

/-! ### The `N`-twist of `(𝒪², y)` on one chart -/

section SigmaChart

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {K : Type*} [CommRing K] [Linear K 𝒞]

/-- The multiplication by `y` on `𝒜 = 𝒪 ⊕ 𝒪 y`, `y² = g`, in the basis `(1, y)`. -/
def yMat (g : K) : Matrix (Fin 2) (Fin 2) K := !![0, g; 1, 0]

/-- `v ⊗ (p + q y) ↦ p v + q N v`. -/
def sD (B : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) I4 K :=
  Matrix.of fun j q => ![![![1, B 0 0], ![0, B 0 1]], ![![0, B 1 0], ![1, B 1 1]]] j q.1 q.2

/-- `v ↦ v ⊗ 1`. -/
def sL : Matrix I4 (Fin 2) K :=
  Matrix.of fun p r => ![![![1, 0], ![0, 0]], ![![0, 1], ![0, 0]]] p.1 p.2 r

/-- The homotopy `v ⊗ y ↦ - v ⊗ 1`. -/
def sS : Matrix I4 I4 K :=
  Matrix.of fun p q => ![![![![0, -1], ![0, 0]], ![![0, 0], ![0, 0]]],
    ![![![0, 0], ![0, -1]], ![![0, 0], ![0, 0]]]] p.1 p.2 q.1 q.2

variable (p q r : K)

theorem sD_tw4 : sD !![p, q; r, -p] * tw4 !![p, q; r, -p] (yMat (p * p + q * r)) = 0 := by
  ext j ⟨k, l⟩
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [sD, tw4, yMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem sD_sL (B : Matrix (Fin 2) (Fin 2) K) : sD B * (sL : Matrix I4 (Fin 2) K) = 1 := by
  ext j l
  fin_cases j <;> fin_cases l <;>
    simp [sD, sL, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem tw4_sS (B : Matrix (Fin 2) (Fin 2) K) (g : K) :
    1 - (sL : Matrix I4 (Fin 2) K) * sD B = tw4 B (yMat g) * (sS : Matrix I4 I4 K) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    simp [sD, sL, sS, tw4, yMat, Matrix.one_apply]

theorem sD_dg4 :
    sD !![p, q; r, -p] * dg4 (yMat (p * p + q * r)) = !![p, q; r, -p] * sD !![p, q; r, -p] := by
  ext j ⟨k, l⟩
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [sD, dg4, yMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

end SigmaChart


section SigmaChartIso

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {K : Type*} [CommRing K] [Linear K 𝒞]

theorem dMat_zero (G : 𝒞) : dMat (0 : Matrix (Fin 2) I4 K) G = 0 := by
  apply biprod.hom_ext' <;>
  simp only [dMat, biprod.inl_desc, biprod.inr_desc, Limits.comp_zero] <;>
  rw [← rMatHom_zero' (K := K)] <;> refine rMatHom_congr (K := K) ?_ G <;> ext j l <;> simp

variable (B : Matrix (Fin 2) (Fin 2) K) (g p q r : K) (hB : B = !![p, q; r, -p])
  (hg : p * p + q * r = g) (G : 𝒞) [HasCokernel (twMat B (rMatHom (yMat g) G))]

/-- **(R4a) on one chart**: `coker (N ⊗ 1 - 1 ⊗ y) ≅ 𝒪²` on `𝒪² ⊗ 𝒜`, `𝒜 = (𝒪², y)`,
`y² = g`, `N² = g`, `tr N = 0`: `v ⊗ (p + q y) ↦ p v + q N v`, inverse `v ↦ v ⊗ 1`. -/
def sigmaChartIso : cokernel (twMat B (rMatHom (yMat g) G)) ≅ G ⊞ G :=
  splitCokerIso _ (dMat (sD B) G) (lMat sL G) (qMat sS G)
    (by subst hB hg; rw [twMat_rMatHom, qMat_dMat, sD_tw4, dMat_zero])
    (by rw [lMat_dMat, sD_sL, rMatHom_one])
    (by rw [dMat_lMat, twMat_rMatHom, qMat_comp, ← tw4_sS, qMat_sub, qMat_one])

@[reassoc]
theorem π_sigmaChartIso :
    cokernel.π _ ≫ (sigmaChartIso B g p q r hB hg G).hom = dMat (sD B) G :=
  π_splitCokerIso_hom _ _ _ _ _ _ _

theorem sigmaChartIso_twEnd :
    twEnd B (rMatHom (yMat g) G) ≫ (sigmaChartIso B g p q r hB hg G).hom =
      (sigmaChartIso B g p q r hB hg G).hom ≫ rMatHom B G := by
  refine coequalizer.hom_ext ?_
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  rw [π_twEnd_assoc, π_sigmaChartIso, π_sigmaChartIso_assoc, biprod_map_rMatHom, qMat_dMat,
    dMat_rMatHom]
  subst hB hg
  rw [sD_dg4]

theorem sD_map {L : Type*} [CommRing L] (χ : K →+* L) (B : Matrix (Fin 2) (Fin 2) K) :
    (sD B).map χ = sD (B.map χ) := by
  refine Matrix.ext fun j q => ?_
  obtain ⟨k, l⟩ := q
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [sD]

theorem sD_mul_dg4 (B₀ B₁ : Matrix (Fin 2) (Fin 2) K) (t : K) (h : ∀ i j, B₁ i j * t = B₀ i j) :
    sD B₁ * dg4 !![1, 0; 0, t] = (1 : Matrix (Fin 2) (Fin 2) K) * sD B₀ := by
  rw [Matrix.one_mul]
  refine Matrix.ext fun j q => ?_
  obtain ⟨k, l⟩ := q
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [sD, dg4, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h]

end SigmaChartIso

/-! ### Gluings given by matrices -/

section GlueGeneric

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {K : Type*} [CommRing K] [Linear K 𝒞]
  {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [HasBinaryBiproducts 𝒟]
  {L : Type*} [CommRing L] [Linear L 𝒟]

/-- `F ((O ⊞ O) ⊞ (O ⊞ O)) ≅ (F O ⊞ F O) ⊞ (F O ⊞ F O)`. -/
def mapBiprod4 (F : 𝒞 ⥤ 𝒟) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] (O : 𝒞) :
    F.obj ((O ⊞ O) ⊞ (O ⊞ O)) ≅ (F.obj O ⊞ F.obj O) ⊞ (F.obj O ⊞ F.obj O) :=
  F.mapBiprod _ _ ≪≫ biprod.mapIso (F.mapBiprod O O) (F.mapBiprod O O)

variable (F : 𝒞 ⥤ 𝒟) [F.Additive] [PreservesBinaryBiproducts F] (χ : K →+* L)
  (hF : ∀ (a : K) {M N : 𝒞} (u : M ⟶ N), F.map (a • u) = χ a • F.map u)

include hF in
theorem map_rMatHom_mapBiprod (M : Matrix (Fin 2) (Fin 2) K) (O : 𝒞) :
    F.map (rMatHom M O) ≫ (F.mapBiprod O O).hom =
      (F.mapBiprod O O).hom ≫ rMatHom (M.map χ) (F.obj O) :=
  map_rMatHom F χ hF M O

include hF in
theorem map_dMat (D : Matrix (Fin 2) I4 K) (O : 𝒞) :
    F.map (dMat D O) ≫ (F.mapBiprod O O).hom =
      (mapBiprod4 F O).hom ≫ dMat (D.map χ) (F.obj O) := by
  rw [← cancel_epi (mapBiprod4 F O).inv, Iso.inv_hom_id_assoc]
  apply biprod.hom_ext' <;>
  simp only [mapBiprod4, Iso.trans_inv, biprod.mapIso_inv, Category.assoc, biprod.inl_map_assoc,
    biprod.inr_map_assoc, Functor.mapBiprod_inv, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
    ← F.map_comp_assoc, dMat, biprod.inl_desc, biprod.inr_desc, map_rMatHom_mapBiprod F χ hF] <;>
    rw [← Functor.mapBiprod_inv, Iso.inv_hom_id_assoc] <;> rfl

theorem dMat_naturality (D : Matrix (Fin 2) I4 L) {G G' : 𝒟} (h : G ⟶ G') :
    biprod.map (biprod.map h h) (biprod.map h h) ≫ dMat D G' = dMat D G ≫ biprod.map h h := by
  apply biprod.hom_ext' <;>
  simp only [dMat, biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_desc,
    biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, rMatHom_naturality]

variable (Fp Fm : 𝒞 ⥤ 𝒟) [Fp.Additive] [Fm.Additive] [PreservesBinaryBiproducts Fp]
  [PreservesBinaryBiproducts Fm] {O : 𝒞} (γ : Fp.obj O ≅ Fm.obj O)

/-- The gluing of `O ⊞ O` given by `γ ⊞ γ` and a `2 × 2` matrix. -/
def glue2M (Lm : Matrix (Fin 2) (Fin 2) L) : Fp.obj (O ⊞ O) ⟶ Fm.obj (O ⊞ O) :=
  (Fp.mapBiprod O O).hom ≫ biprod.map γ.hom γ.hom ≫ rMatHom Lm (Fm.obj O) ≫
    (Fm.mapBiprod O O).inv

/-- The gluing of `(O ⊞ O) ⊞ (O ⊞ O)` given by `γ` and a `4 × 4` matrix. -/
def glue4M (Lm : Matrix I4 I4 L) :
    Fp.obj ((O ⊞ O) ⊞ (O ⊞ O)) ⟶ Fm.obj ((O ⊞ O) ⊞ (O ⊞ O)) :=
  (mapBiprod4 Fp O).hom ≫ biprod.map (biprod.map γ.hom γ.hom) (biprod.map γ.hom γ.hom) ≫
    qMat Lm (Fm.obj O) ≫ (mapBiprod4 Fm O).inv

theorem glue2M_smul (u : L) (Lm : Matrix (Fin 2) (Fin 2) L) :
    glue2M Fp Fm γ (u • Lm) = u • glue2M Fp Fm γ Lm := by
  rw [glue2M, glue2M, rMatHom_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]

theorem glue4M_smul (u : L) (Lm : Matrix I4 I4 L) :
    glue4M Fp Fm γ (u • Lm) = u • glue4M Fp Fm γ Lm := by
  rw [glue4M, glue4M, qMat_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]

variable (χp χm : K →+* L)
  (hp : ∀ (a : K) {M N : 𝒞} (u : M ⟶ N), Fp.map (a • u) = χp a • Fp.map u)
  (hm : ∀ (a : K) {M N : 𝒞} (u : M ⟶ N), Fm.map (a • u) = χm a • Fm.map u)

include hp hm in
theorem glue4M_dMat (D₀ D₁ : Matrix (Fin 2) I4 K) (Lm : Matrix I4 I4 L)
    (Lm' : Matrix (Fin 2) (Fin 2) L) (h : D₁.map χm * Lm = Lm' * D₀.map χp) :
    glue4M Fp Fm γ Lm ≫ Fm.map (dMat D₁ O) = Fp.map (dMat D₀ O) ≫ glue2M Fp Fm γ Lm' := by
  have em : Fm.map (dMat D₁ O) =
      (mapBiprod4 Fm O).hom ≫ dMat (D₁.map χm) _ ≫ (Fm.mapBiprod O O).inv := by
    rw [← reassoc_of% (map_dMat Fm χm hm D₁ O), Iso.hom_inv_id, Category.comp_id]
  have ep : Fp.map (dMat D₀ O) =
      (mapBiprod4 Fp O).hom ≫ dMat (D₀.map χp) _ ≫ (Fp.mapBiprod O O).inv := by
    rw [← reassoc_of% (map_dMat Fp χp hp D₀ O), Iso.hom_inv_id, Category.comp_id]
  rw [em, ep]
  simp only [glue4M, glue2M, Category.assoc, Iso.inv_hom_id_assoc]
  rw [qMat_dMat_assoc, h, ← reassoc_of% (dMat_naturality (D₀.map χp) γ.hom), dMat_rMatHom_assoc]

include hp hm in
theorem glue2M_rMatHom (M₀ M₁ : Matrix (Fin 2) (Fin 2) K) (Lm Lm' : Matrix (Fin 2) (Fin 2) L)
    (h : M₁.map χm * Lm = Lm' * M₀.map χp) :
    glue2M Fp Fm γ Lm ≫ Fm.map (rMatHom M₁ O) = Fp.map (rMatHom M₀ O) ≫ glue2M Fp Fm γ Lm' := by
  have em : Fm.map (rMatHom M₁ O) =
      (Fm.mapBiprod O O).hom ≫ rMatHom (M₁.map χm) _ ≫ (Fm.mapBiprod O O).inv := by
    rw [← reassoc_of% (map_rMatHom_mapBiprod Fm χm hm M₁ O), Iso.hom_inv_id, Category.comp_id]
  have ep : Fp.map (rMatHom M₀ O) =
      (Fp.mapBiprod O O).hom ≫ rMatHom (M₀.map χp) _ ≫ (Fp.mapBiprod O O).inv := by
    rw [← reassoc_of% (map_rMatHom_mapBiprod Fp χp hp M₀ O), Iso.hom_inv_id, Category.comp_id]
  rw [em, ep]
  simp only [glue2M, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (rMatHom_comp Lm (M₁.map χm) (Fm.obj O)), h,
    ← reassoc_of% (rMatHom_comp (M₀.map χp) Lm' (Fm.obj O)),
    reassoc_of% (rMatHom_naturality (M₀.map χp) γ.hom)]

/-- `glue2` of a configuration glued by `glue2M Lm` is `glue4M (1 ⊗ Lm)`. -/
theorem glue4M_dg4 (Lm : Matrix (Fin 2) (Fin 2) L) :
    (Fp.mapBiprod (O ⊞ O) (O ⊞ O)).hom ≫
        biprod.map (glue2M Fp Fm γ Lm) (glue2M Fp Fm γ Lm) ≫
          (Fm.mapBiprod (O ⊞ O) (O ⊞ O)).inv = glue4M Fp Fm γ (dg4 Lm) := by
  simp only [glue2M, glue4M, mapBiprod4, Iso.trans_hom, Iso.trans_inv, biprod.mapIso_hom,
    biprod.mapIso_inv, ← biprod_map_rMatHom, biprod_map_comp_map_assoc,
    Category.assoc]

end GlueGeneric


/-! ### The configuration `σ = (𝒪 ⊕ 𝒪 y, y)` and (R4a) -/

section SigmaConfig

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable (X : Over (Spec (.of ℂ)))

/-- `glue2M` over `X × 𝔾_m`, from the identity gluing of `famO`. -/
abbrev glue2X (Lm : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    (Scheme.Modules.pullback (chart X (T 1))).obj (famO X ⊞ famO X) ⟶
      (Scheme.Modules.pullback (chart X (T (-1)))).obj (famO X ⊞ famO X) :=
  glue2M (Scheme.Modules.pullback (chart X (T 1))) (Scheme.Modules.pullback (chart X (T (-1))))
    (famOGlue X) Lm

/-- `glue4M` over `X × 𝔾_m`, from the identity gluing of `famO`. -/
abbrev glue4X (Lm : Matrix I4 I4 (LaurentPolynomial ℂ)) :
    (Scheme.Modules.pullback (chart X (T 1))).obj ((famO X ⊞ famO X) ⊞ (famO X ⊞ famO X)) ⟶
      (Scheme.Modules.pullback (chart X (T (-1)))).obj
        ((famO X ⊞ famO X) ⊞ (famO X ⊞ famO X)) :=
  glue4M (Scheme.Modules.pullback (chart X (T 1))) (Scheme.Modules.pullback (chart X (T (-1))))
    (famOGlue X) Lm

theorem famO2Glue_hom : (famO2Glue X).hom =
    glue2M (Scheme.Modules.pullback (chart X (T 1))) (Scheme.Modules.pullback (chart X (T (-1))))
      (famOGlue X) (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) := by
  simp only [famO2Glue, glue2M, Iso.trans_hom, biprod.mapIso_hom, Iso.symm_hom, rMatHom_one,
    Category.id_comp]

/-- `diag (1, T^m)`: the gluing of `𝒪 ⊕ 𝒪(-m) y` in the bases `(1, y)`, `(1, y')`. -/
def gσ (m : ℕ) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) := !![1, 0; 0, T (m : ℤ)]

/-- `diag (1, T^{-m})`. -/
def gσInv (m : ℕ) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) := !![1, 0; 0, T (-(m : ℤ))]

theorem T_neg_mul_T (m : ℕ) : (T (-(m : ℤ)) : LaurentPolynomial ℂ) * T (m : ℤ) = 1 := by
  rw [← T_add, neg_add_cancel, T_zero]

theorem gσ_mul_gσInv (m : ℕ) : gσ m * gσInv m = 1 := by
  rw [gσ, gσInv, Matrix.mul_fin_two, Matrix.one_fin_two, T_mul_T_neg]
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]

theorem gσInv_mul_gσ (m : ℕ) : gσInv m * gσ m = 1 := by
  rw [gσ, gσInv, Matrix.mul_fin_two, Matrix.one_fin_two, T_neg_mul_T]
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]

/-- **The gluing of `σ`**: `diag (1, T^m)` after the identity gluing of `𝒪²`. -/
def sigmaGlue (m : ℕ) : (Scheme.Modules.pullback (chart X (T 1))).obj (famO X ⊞ famO X) ≅
    (Scheme.Modules.pullback (chart X (T (-1)))).obj (famO X ⊞ famO X) :=
  famO2Glue X ≪≫ ((Scheme.Modules.pullback (chart X (T (-1)))).mapBiprod _ _ ≪≫
    { hom := rMatHom (gσ m) _
      inv := rMatHom (gσInv m) _
      hom_inv_id := by rw [rMatHom_comp, gσInv_mul_gσ, rMatHom_one]
      inv_hom_id := by rw [rMatHom_comp, gσ_mul_gσInv, rMatHom_one] } ≪≫
    ((Scheme.Modules.pullback (chart X (T (-1)))).mapBiprod _ _).symm)

theorem sigmaGlue_hom (m : ℕ) : (sigmaGlue X m).hom =
    glue2M (Scheme.Modules.pullback (chart X (T 1))) (Scheme.Modules.pullback (chart X (T (-1))))
      (famOGlue X) (gσ m) := by
  simp only [sigmaGlue, Iso.trans_hom, famO2Glue_hom, glue2M, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, rMatHom_one, Category.id_comp]

theorem T_neg_two_mul (m : ℕ) :
    (T (-((2 * m : ℕ) : ℤ)) : LaurentPolynomial ℂ) * T (m : ℤ) = T (-(m : ℤ)) := by
  rw [← T_add]
  congr 1
  push_cast
  ring

theorem sigma_rel_mat (f : Polynomial ℂ) (m : ℕ) (hf : f.natDegree ≤ 2 * m) :
    (yMat (f.reflect (2 * m))).map (chartInf ℂ) * gσ m =
      ((T (-(m : ℤ)) : LaurentPolynomial ℂ) • gσ m) * (yMat f).map (chartZero ℂ) := by
  have h1 := T_neg_two_mul m
  have h2 := T_neg_mul_T m
  have h3 := DoubleCover.invert_toLaurent_reflect hf
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.smul_apply, yMat, gσ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, map_zero, map_one,
      smul_eq_mul, chartInf_apply, chartZero_apply, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, h3] <;>
    (first | linear_combination h2 | linear_combination -h2 |
      linear_combination (Polynomial.toLaurent f) * h1)

/-- **The configuration `σ`**: `𝒜 = 𝒪 ⊕ 𝒪(-m) y` with the multiplication by `y`, `y² = f`, on
`X × ℙ¹` (pulled back from `ℙ¹`): `(𝒪², [[0, f], [1, 0]])` on the chart `l`,
`(𝒪², [[0, f₁], [1, 0]])`, `f₁ = f.reflect (2 m)`, on the chart `l'`, glued by `diag (1, T^m)`. -/
def sigmaConfig (f : Polynomial ℂ) (m : ℕ) (hf : f.natDegree ≤ 2 * m) : Config X where
  G₀ := famO X ⊞ famO X
  G₁ := famO X ⊞ famO X
  Y₀ := rMatHom (yMat f) (famO X)
  Y₁ := rMatHom (yMat (f.reflect (2 * m))) (famO X)
  glue := sigmaGlue X m
  m := m
  rel := by
    have key := glue2M_rMatHom (Scheme.Modules.pullback (chart X (T 1)))
      (Scheme.Modules.pullback (chart X (T (-1)))) (famOGlue X) (chartZero ℂ) (chartInf ℂ)
      (fun a _ _ u => pullback_chart_one_smul a u)
      (fun a _ _ u => pullback_chart_neg_one_smul a u) (yMat f) (yMat (f.reflect (2 * m)))
      (gσ m) ((T (-(m : ℤ)) : LaurentPolynomial ℂ) • gσ m) (sigma_rel_mat f m hf)
    rw [← Category.assoc, sigmaGlue_hom, key, glue2M_smul, ← sigmaGlue_hom, Linear.comp_smul,
      Linear.smul_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  qc₀ := inferInstance
  qc₁ := inferInstance
  ft₀ :=
    have : (famO X).IsFiniteType := Stacks.Modules.isFiniteType_pullback _ _ inferInstance
    finiteType_biprod _ _

theorem glue2_sigmaConfig (f : Polynomial ℂ) (m : ℕ) (hf : f.natDegree ≤ 2 * m) :
    (glue2 (sigmaConfig X f m hf)).hom = glue4X X (dg4 (gσ m)) := by
  simp only [glue2, Iso.trans_hom, biprod.mapIso_hom, Iso.symm_hom]
  change _ ≫ biprod.map (sigmaGlue X m).hom (sigmaGlue X m).hom ≫ _ = _
  rw [sigmaGlue_hom]
  exact glue4M_dg4 _ _ _ _

theorem glue2_matConfig (m : ℕ) (c : Fin (dim m) → ℂ) :
    (glue2 (matConfig X m c)).hom =
      glue4X X (dg4 (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ))) := by
  simp only [glue2, Iso.trans_hom, biprod.mapIso_hom, Iso.symm_hom]
  change _ ≫ biprod.map (famO2Glue X).hom (famO2Glue X).hom ≫ _ = _
  rw [famO2Glue_hom]
  exact glue4M_dg4 _ _ _ _

theorem sq_entries {R : Type*} [CommRing R] {B : Matrix (Fin 2) (Fin 2) R} {g : R}
    (h : B * B = Matrix.scalar (Fin 2) g) :
    B 0 0 * B 0 0 + B 0 1 * B 1 0 = g ∧ B 0 0 * B 0 1 + B 0 1 * B 1 1 = 0 ∧
      B 1 0 * B 0 0 + B 1 1 * B 1 0 = 0 ∧ B 1 0 * B 0 1 + B 1 1 * B 1 1 = g := by
  have e := fun i j => congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply]
    at e
  exact ⟨by simpa using e 0 0, by simpa using e 0 1, by simpa using e 1 0, by simpa using e 1 1⟩

theorem eq_traceless {R : Type*} [CommRing R] {B : Matrix (Fin 2) (Fin 2) R} (h : B.trace = 0) :
    B = !![B 0 0, B 0 1; B 1 0, -B 0 0] := by
  rw [Matrix.trace_fin_two] at h
  refine (Matrix.eta_fin_two B).trans ?_
  rw [show B 1 1 = -B 0 0 by linear_combination h]

theorem mat_coeffs_trace {m : ℕ} {N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)} (htr : N.trace = 0)
    (hdeg : ∀ i j, (N i j).natDegree ≤ m) : (mat m (coeffs m N)).trace = 0 := by
  rw [mat_coeffs m N hdeg, htr]

theorem matInf_coeffs_trace {m : ℕ} {N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)}
    (htr : N.trace = 0) (hdeg : ∀ i j, (N i j).natDegree ≤ m) :
    (matInf m (coeffs m N)).trace = 0 := by
  rw [matInf_eq_reflect, mat_coeffs m N hdeg, reflect_trace htr]

theorem mat_coeffs_sq {f : Polynomial ℂ} {m : ℕ} {N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)}
    (hsq : N * N = Matrix.scalar (Fin 2) f) (hdeg : ∀ i j, (N i j).natDegree ≤ m) :
    mat m (coeffs m N) * mat m (coeffs m N) = Matrix.scalar (Fin 2) f := by
  rw [mat_coeffs m N hdeg, hsq]

theorem matInf_coeffs_sq {f : Polynomial ℂ} {m : ℕ} {N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)}
    (hsq : N * N = Matrix.scalar (Fin 2) f) (hdeg : ∀ i j, (N i j).natDegree ≤ m) :
    matInf m (coeffs m N) * matInf m (coeffs m N) =
      Matrix.scalar (Fin 2) (f.reflect (2 * m)) := by
  rw [matInf_eq_reflect, mat_coeffs m N hdeg, reflect_mul_self hsq hdeg]

end SigmaConfig


/-! ### (R4a) The `N`-twist of `σ` is the matrix configuration of `N` -/

section R4a

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable (X : Over (Spec (.of ℂ)))

theorem matInf_mul_T (m : ℕ) (c : Fin (dim m) → ℂ) (i j : Fin 2) :
    (matInf m c).map (chartInf ℂ) i j * T (m : ℤ) = (mat m c).map (chartZero ℂ) i j := by
  rw [Matrix.map_apply, Matrix.map_apply, chartInf_matInf, chartZero_mat, one_mul, mul_comm,
    ← mul_assoc, mul_comm (T (m : ℤ)), T_neg_mul_T, one_mul]

/-- **(R4a)** For `N` with `N² = f` and entries of degree `≤ m`, the `N`-twist of `σ` is the
matrix configuration of `N`: `π_* (P_N ⊗ 𝒪_Σ) = π_* P_N`. -/
def twistSigmaIso (f : Polynomial ℂ) (m : ℕ) (hf : f.natDegree ≤ 2 * m)
    (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (hsq : N * N = Matrix.scalar (Fin 2) f)
    (hdeg : ∀ i j, (N i j).natDegree ≤ m) (htr : N.trace = 0) :
    Config.Iso (twistConfig (sigmaConfig X f m hf) (coeffs (sigmaConfig X f m hf).m N))
      (matConfig X m (coeffs m N)) :=
  { e₀ := sigmaChartIso _ f _ _ _ (eq_traceless (mat_coeffs_trace htr hdeg))
      (sq_entries (mat_coeffs_sq hsq hdeg)).1 (famO X)
    e₁ := sigmaChartIso _ (f.reflect (2 * m)) _ _ _ (eq_traceless (matInf_coeffs_trace htr hdeg))
      (sq_entries (matInf_coeffs_sq hsq hdeg)).1 (famO X)
    hY₀ := sigmaChartIso_twEnd _ _ _ _ _ _ _ _
    hY₁ := sigmaChartIso_twEnd _ _ _ _ _ _ _ _
    hglue := by
      change (twGlue _ _).hom ≫ _ = _ ≫ (famO2Glue X).hom
      rw [← cancel_epi ((Scheme.Modules.pullback (chart X (T 1))).map
        (cokernel.π (tw₀ (sigmaConfig X f m hf) (coeffs (sigmaConfig X f m hf).m N))))]
      erw [map_π_twGlue_hom_assoc]
      erw [← Functor.map_comp, ← Functor.map_comp_assoc]
      erw [π_sigmaChartIso, π_sigmaChartIso]
      rw [glue2_sigmaConfig, famO2Glue_hom]
      refine glue4M_dMat _ _ (famOGlue X) (chartZero ℂ) (chartInf ℂ)
        (fun a _ _ u => pullback_chart_one_smul a u)
        (fun a _ _ u => pullback_chart_neg_one_smul a u) _ _ _ _ ?_
      rw [sD_map, sD_map]
      exact sD_mul_dg4 _ _ _ (matInf_mul_T m (coeffs m N)) }

end R4a

end AbelianPetri.Spectral.Reconstruct
