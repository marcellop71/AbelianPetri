/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.ReconstructM5ZeroSigma

/-!
# `MatTwist` (steps R4b and the assembly)

Proved here:
* `betaChartIso`: on one chart, for `N₀ = [[a, b], [c, -a]]` with a Bezout identity
  `-c x0 + 2 a t + b x3 = 1`, `coker (-N₀ ⊗ 1 - 1 ⊗ N₀) ≅ 𝒜 = 𝒪 ⊕ 𝒪 y` through
  `β (w ⊗ x) = det (N₀ w, x) - y det (w, x)`, intertwining `-N₀ ⊗ 1` with `y`;
* `exists_bezout`: the entries of a traceless polynomial matrix vanishing nowhere on `ℂ` generate
  the unit ideal of `ℂ[l]` (applied at `0` and, through `reflect_ne_zero_at`, at `∞`);
* `foldTwistIso` (**R4b**): `foldConfig (twistConfig (matConfig N₀) (-N₀)) m ≅ σ`;
* `matTwist : MatTwist X`, as `(R4b).twist N` followed by `twistSigmaIso` (R4a).

Not proved here: anything about `MatTwist`'s use in the plan; only the `Inputs` field
`MatTwist` is discharged.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AbelianPetri.Spectral.Reconstruct

/-! ### (R4b) on one chart: `P_{N₀} ⊗ P_{-N₀} ≅ 𝒜` through `β` -/

section BetaChart

variable {K : Type*} [CommRing K] (a b c x0 t x3 : K)

/-- `β (w ⊗ x) = det (N₀ w, x) - y det (w, x)` in the basis `(1, y)` of `𝒜`, `w` the outer index
(acted on by `-N₀`), `x` the inner one (acted on by `N₀`), `N₀ = [[a, b], [c, -a]]`. -/
def bD : Matrix (Fin 2) I4 K :=
  Matrix.of fun j q => ![![![-c, a], ![a, b]], ![![0, -1], ![1, 0]]] j q.1 q.2

/-- The section of `β`: `1 ↦ ξ = x0 e₀ ⊗ e₀ + t (e₀ ⊗ e₁ + e₁ ⊗ e₀) + x3 e₁ ⊗ e₁`,
`y ↦ (1 ⊗ N₀) ξ` (`β ξ = 1` is the Bezout identity `-c x0 + 2 a t + b x3 = 1`). -/
def bL : Matrix I4 (Fin 2) K :=
  Matrix.of fun p r => ![![![x0, a * x0 + b * t], ![t, c * x0 - a * t]],
    ![![t, a * t + b * x3], ![x3, c * t - a * x3]]] p.1 p.2 r

/-- The homotopy: `1 - ξ β = S ∘ bS` on `𝒪² ⊗ 𝒪²` (the cross-product identity
`λ × (μ × v) = μ (λ · v) - v (λ · μ)` on the symmetric part). -/
def bS : Matrix I4 I4 K :=
  Matrix.of fun p q => ![![![![-t, -2 * a * t * x0 - b * t ^ 2 + c * x0 ^ 2 + x0],
      ![2 * a * t * x0 + b * t ^ 2 - c * x0 ^ 2, 0]],
    ![![-x3, -2 * a * x0 * x3 - b * t * x3 + c * t * x0],
      ![2 * a * x0 * x3 + b * t * x3 - c * t * x0, x0]]],
    ![![![0, 0], ![0, 0]],
    ![![0, c * t ^ 2 - c * x0 * x3 - x3], ![-c * t ^ 2 + c * x0 * x3, t]]]] p.1 p.2 q.1 q.2

theorem bD_tw4 : bD a b c * tw4 !![-a, -b; -c, a] !![a, b; c, -a] = 0 := by
  ext j ⟨k, l⟩
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bD, tw4, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem bD_dg4 : bD a b c * dg4 !![a, b; c, -a] = yMat (a * a + b * c) * bD a b c := by
  ext j ⟨k, l⟩
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bD, dg4, yMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

variable (hB : -c * x0 + 2 * a * t + b * x3 = 1)

include hB in
theorem bD_bL : bD a b c * bL a b c x0 t x3 = 1 := by
  ext j l
  fin_cases j <;> fin_cases l <;>
    simp only [bD, bL, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val', Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true] <;>
    (first | ring1 | linear_combination hB)

include hB in
theorem tw4_bS : 1 - bL a b c x0 t x3 * bD a b c =
    tw4 !![-a, -b; -c, a] !![a, b; c, -a] * bS a b c x0 t x3 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    simp only [bD, bL, bS, tw4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val', Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Prod.mk.injEq, and_false, and_true, and_self] <;>
    (first | ring1 | linear_combination -hB | linear_combination (2 * a * x0 + b * t) * hB |
      linear_combination (-2 * a * x0 - b * t) * hB | linear_combination (-c * x0 - 1) * hB |
      linear_combination (-c * x0) * hB | linear_combination (c * x0) * hB |
      linear_combination (c * x0 - 1) * hB | linear_combination (c * t) * hB |
      linear_combination (-c * t) * hB)

theorem bD_map {L : Type*} [CommRing L] (χ : K →+* L) :
    (bD a b c).map χ = bD (χ a) (χ b) (χ c) := by
  refine Matrix.ext fun j q => ?_
  obtain ⟨k, l⟩ := q
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [bD]

theorem bD_mul_smul_dg4 (a₀ b₀ c₀ : K) (ha : a * t = a₀) (hb : b * t = b₀) (hc : c * t = c₀) :
    bD a b c * (t • dg4 (1 : Matrix (Fin 2) (Fin 2) K)) = !![1, 0; 0, t] * bD a₀ b₀ c₀ := by
  refine Matrix.ext fun j q => ?_
  obtain ⟨k, l⟩ := q
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bD, dg4, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      ← ha, ← hb, ← hc]

end BetaChart

section BetaChartIso

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]
  {K : Type*} [CommRing K] [Linear K 𝒞]
  (A A' : Matrix (Fin 2) (Fin 2) K) (g a b c x0 t x3 : K) (hA : A = !![a, b; c, -a])
  (hA' : A' = !![-a, -b; -c, a]) (hg : a * a + b * c = g)
  (hB : -c * x0 + 2 * a * t + b * x3 = 1) (G : 𝒞) [HasCokernel (twMat A' (rMatHom A G))]

/-- **(R4b) on one chart**: `coker (-N₀ ⊗ 1 - 1 ⊗ N₀) ≅ 𝒜` through `β`, inverse
`1 ↦ ξ`, `y ↦ (1 ⊗ N₀) ξ`. -/
def betaChartIso : cokernel (twMat A' (rMatHom A G)) ≅ G ⊞ G :=
  splitCokerIso _ (dMat (bD a b c) G) (lMat (bL a b c x0 t x3) G) (qMat (bS a b c x0 t x3) G)
    (by subst hA hA'; rw [twMat_rMatHom, qMat_dMat, bD_tw4, dMat_zero])
    (by rw [lMat_dMat, bD_bL a b c x0 t x3 hB, rMatHom_one])
    (by
      subst hA hA'
      rw [dMat_lMat, twMat_rMatHom, qMat_comp, ← tw4_bS a b c x0 t x3 hB, qMat_sub, qMat_one])

@[reassoc]
theorem π_betaChartIso :
    cokernel.π _ ≫ (betaChartIso A A' a b c x0 t x3 hA hA' hB G).hom = dMat (bD a b c) G :=
  π_splitCokerIso_hom _ _ _ _ _ _ _

include hg in
theorem betaChartIso_twEnd :
    twEnd A' (rMatHom A G) ≫ (betaChartIso A A' a b c x0 t x3 hA hA' hB G).hom =
      (betaChartIso A A' a b c x0 t x3 hA hA' hB G).hom ≫ rMatHom (yMat g) G := by
  refine coequalizer.hom_ext ?_
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  rw [π_twEnd_assoc, π_betaChartIso, π_betaChartIso_assoc, biprod_map_rMatHom, qMat_dMat,
    dMat_rMatHom]
  subst hA hg
  rw [bD_dg4]

end BetaChartIso


/-! ### Bezout for the entries of a line matrix -/

section Bezout

open Polynomial in
/-- The entries `a, b, c` of a traceless `2 × 2` polynomial matrix vanishing at no point of `ℂ`
generate the unit ideal of `ℂ[l]`. -/
theorem exists_bezout (M : Matrix (Fin 2) (Fin 2) ℂ[X]) (htr : M 1 1 = -M 0 0)
    (hev : ∀ l : ℂ, M.map (eval l) ≠ 0) :
    ∃ u v w : ℂ[X], M 0 0 * u + M 0 1 * v + M 1 0 * w = 1 := by
  by_contra hne
  push Not at hne
  set I : Ideal ℂ[X] := Ideal.span {M 0 0, M 0 1, M 1 0} with hIdef
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : ℂ[X]) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨u, z, hz, hzeq⟩ := Submodule.mem_span_insert.1 h1
    obtain ⟨v, w, hvw⟩ := Submodule.mem_span_pair.1 hz
    refine hne u v w ?_
    rw [hzeq, ← hvw, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal I
  have hmem : ∀ e ∈ ({M 0 0, M 0 1, M 1 0} : Set ℂ[X]), p ∣ e := fun e he => by
    have : e ∈ I := Ideal.subset_span he
    rw [hp] at this
    exact Ideal.mem_span_singleton.1 this
  have hpu : ¬ IsUnit p := fun hu => hI (by rw [hp]; exact Ideal.span_singleton_eq_top.2 hu)
  have hp0 : p ≠ 0 := by
    rintro rfl
    refine hev 0 ?_
    have hz : ∀ e ∈ ({M 0 0, M 0 1, M 1 0} : Set ℂ[X]), e = 0 := fun e he =>
      zero_dvd_iff.1 (hmem e he)
    have e00 := hz (M 0 0) (by simp)
    have e01 := hz (M 0 1) (by simp)
    have e10 := hz (M 1 0) (by simp)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, htr]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (degree_pos_of_ne_zero_of_nonunit hp0 hpu).ne'
  have hz : ∀ e ∈ ({M 0 0, M 0 1, M 1 0} : Set ℂ[X]), e.eval x = 0 := fun e he =>
    eval_eq_zero_of_dvd_of_eval_eq_zero (hmem e he) hx
  have e00 := hz (M 0 0) (by simp)
  have e01 := hz (M 0 1) (by simp)
  have e10 := hz (M 1 0) (by simp)
  refine hev x ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, htr]

/-- The Bezout identity in the form used by `bL`: `-c x0 + 2 a t + b x3 = 1`. -/
theorem exists_bezout' (M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (htr : M 1 1 = -M 0 0)
    (hev : ∀ l : ℂ, M.map (Polynomial.eval l) ≠ 0) :
    ∃ x0 t x3 : Polynomial ℂ, -M 1 0 * x0 + 2 * M 0 0 * t + M 0 1 * x3 = 1 := by
  obtain ⟨u, v, w, h⟩ := exists_bezout M htr hev
  have h2 : (2 : Polynomial ℂ) * Polynomial.C (1 / 2 : ℂ) = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
    norm_num
  exact ⟨-w, Polynomial.C (1 / 2 : ℂ) * u, v, by linear_combination h + (M 0 0 * u) * h2⟩

end Bezout

/-! ### (R4b) The `m`-fold of the `(-N₀)`-twist of `N₀` is `σ`, and `MatTwist` -/

section R4b

open SpecLocus PencilFamily PencilChart PencilEnd LaurentPolynomial

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower
attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable (X : Over (Spec (.of ℂ)))

theorem coeffs_neg (m : ℕ) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) :
    coeffs m (-N) = -coeffs m N := by
  funext k
  simp [coeffs]

theorem mat_neg (m : ℕ) (c : Fin (dim m) → ℂ) : mat m (-c) = -mat m c := by
  ext1 i j
  simp [mat, Finset.sum_neg_distrib]

theorem matInf_neg (m : ℕ) (c : Fin (dim m) → ℂ) : matInf m (-c) = -matInf m c := by
  ext1 i j
  simp [matInf, Finset.sum_neg_distrib]

theorem neg_eq_traceless {R : Type*} [CommRing R] {B : Matrix (Fin 2) (Fin 2) R}
    (h : B = !![B 0 0, B 0 1; B 1 0, -B 0 0]) :
    -B = !![-B 0 0, -B 0 1; -B 1 0, B 0 0] := by
  conv_lhs => rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The data of `N₀` on both charts: traceless, `N₀² = f`, Bezout. -/
structure LineData (A : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (g : Polynomial ℂ) where
  x0 : Polynomial ℂ
  t : Polynomial ℂ
  x3 : Polynomial ℂ
  hA : A = !![A 0 0, A 0 1; A 1 0, -A 0 0]
  hg : A 0 0 * A 0 0 + A 0 1 * A 1 0 = g
  hB : -A 1 0 * x0 + 2 * A 0 0 * t + A 0 1 * x3 = 1

theorem nonempty_lineData {A : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)} {g : Polynomial ℂ}
    (htr : A.trace = 0) (hsq : A * A = Matrix.scalar (Fin 2) g)
    (hev : ∀ l : ℂ, A.map (Polynomial.eval l) ≠ 0) : Nonempty (LineData A g) := by
  have hA := eq_traceless htr
  have h11 : A 1 1 = -A 0 0 := by
    rw [Matrix.trace_fin_two] at htr
    linear_combination htr
  obtain ⟨x0, t, x3, hB⟩ := exists_bezout' A h11 hev
  exact ⟨⟨x0, t, x3, hA, (sq_entries hsq).1, hB⟩⟩

variable {X} in
/-- **(R4b)** For a line matrix `N₀` of type `(f, m)`: the `m`-fold of the `(-N₀)`-twist of the
matrix configuration of `N₀` is `σ`: `P_{N₀} ⊗ P_{-N₀} ⊗ π^* 𝒪(-m) ≅ 𝒪_Σ`, through `β` on
both charts. -/
def foldTwistIso (f : Polynomial ℂ) (m : ℕ) (hf : f.natDegree ≤ 2 * m)
    (N₀ : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (d₀ : LineData (mat m (coeffs m N₀)) f)
    (d₁ : LineData (matInf m (coeffs m N₀)) (f.reflect (2 * m))) :
    Config.Iso (foldConfig (twistConfig (matConfig X m (coeffs m N₀))
        (coeffs (matConfig X m (coeffs m N₀)).m (-N₀))) m) (sigmaConfig X f m hf) where
  e₀ := betaChartIso _ _ _ _ _ d₀.x0 d₀.t d₀.x3 d₀.hA
    (by rw [coeffs_neg, mat_neg]; exact neg_eq_traceless d₀.hA) d₀.hB (famO X)
  e₁ := betaChartIso _ _ _ _ _ d₁.x0 d₁.t d₁.x3 d₁.hA
    (by rw [coeffs_neg, matInf_neg]; exact neg_eq_traceless d₁.hA) d₁.hB (famO X)
  hY₀ := betaChartIso_twEnd _ _ _ _ _ _ _ _ _ _ _ d₀.hg _ _
  hY₁ := betaChartIso_twEnd _ _ _ _ _ _ _ _ _ _ _ d₁.hg _ _
  hglue := by
    change ((twGlue _ _) ≪≫ unitSmulIso _ _ _ _).hom ≫ _ = _ ≫ (sigmaGlue X m).hom
    erw [Iso.trans_hom, unitSmulIso_hom, Category.assoc, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul]
    rw [← cancel_epi ((Scheme.Modules.pullback (chart X (T 1))).map
        (cokernel.π (tw₀ (matConfig X m (coeffs m N₀))
          (coeffs (matConfig X m (coeffs m N₀)).m (-N₀)))))]
    erw [Linear.comp_smul]
    erw [map_π_twGlue_hom_assoc]
    erw [← Functor.map_comp, ← Functor.map_comp_assoc]
    erw [π_betaChartIso, π_betaChartIso]
    rw [glue2_matConfig, sigmaGlue_hom]
    have key := glue4M_dMat _ _ (famOGlue X) (chartZero ℂ) (chartInf ℂ)
      (fun a _ _ u => pullback_chart_one_smul a u)
      (fun a _ _ u => pullback_chart_neg_one_smul a u)
      (bD (mat m (coeffs m N₀) 0 0) (mat m (coeffs m N₀) 0 1) (mat m (coeffs m N₀) 1 0))
      (bD (matInf m (coeffs m N₀) 0 0) (matInf m (coeffs m N₀) 0 1)
        (matInf m (coeffs m N₀) 1 0))
      ((T (m : ℤ) : LaurentPolynomial ℂ) • dg4 (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)))
      (gσ m) (by
        rw [bD_map, bD_map]
        exact bD_mul_smul_dg4 _ _ _ _ _ _ _ (matInf_mul_T m _ 0 0) (matInf_mul_T m _ 0 1)
          (matInf_mul_T m _ 1 0))
    rw [glue4M_smul, Linear.smul_comp] at key
    exact key

/-- **`MatTwist` holds**: for line matrices `N₀`, `N` of type `(f, m)`,
`twist_N (fold_m (twist_{-N₀} (matConfig N₀))) ≅ matConfig N`. -/
theorem matTwist : MatTwist X := by
  intro f m N₀ N hN₀ hN
  obtain ⟨-, hsq₀, hdeg₀, htr₀, -, hev₀, hco₀⟩ := hN₀
  obtain ⟨-, hsq, hdeg, htr, -, -, -⟩ := hN
  have hf : f.natDegree ≤ 2 * m := by
    rw [← (sq_entries hsq₀).1]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
      refine Polynomial.natDegree_mul_le.trans ?_ <;> linarith [hdeg₀ 0 0, hdeg₀ 0 1, hdeg₀ 1 0]
  obtain ⟨d₀⟩ := nonempty_lineData (mat_coeffs_trace htr₀ hdeg₀) (mat_coeffs_sq hsq₀ hdeg₀)
    (by rw [mat_coeffs m N₀ hdeg₀]; exact hev₀)
  obtain ⟨d₁⟩ := nonempty_lineData (matInf_coeffs_trace htr₀ hdeg₀)
    (matInf_coeffs_sq hsq₀ hdeg₀)
    (by rw [matInf_eq_reflect, mat_coeffs m N₀ hdeg₀]; exact reflect_ne_zero_at hdeg₀ hev₀ hco₀)
  exact ⟨((foldTwistIso f m hf N₀ d₀ d₁).twist (coeffs m N)
    (coeffs (sigmaConfig X f m hf).m N) rfl rfl).trans (twistSigmaIso X f m hf N hsq hdeg htr)⟩

end R4b

end AbelianPetri.Spectral.Reconstruct
