/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.FibreLineOff
import AbelianPetri.Spectral.PencilEnd
import AbelianPetri.Spectral.NotSquareLM

/-!
# The matrix of the spectral endomorphism on the line through a point off the curve (H2)

For a `ℂ`-point `x` of `X` off the curve (hypothesis: `Q` restricts to zero on an open
neighbourhood `U` of `x`), `FibreLineOff.constIsoFibreGluing` trivialises the two families of
kernels along `{x} × ℙ¹` by the fibre `E(x)`. An endomorphism `Y` of the family of kernels on
the chart `l` therefore has, in a basis `b` of `E(x)`, a matrix over `ℂ[l]`:
`lineMatrix φ q x hx U hxU hU hQ h h' b Y` (`lineMatrixInf` on the chart at infinity).

## Proved

* `lineMatrix_mul_self`: `Y ≫ Y = f • 𝟙` gives `N * N = Matrix.scalar _ f`.
* `lineMatrix_natDegree_le_and_reflect`: if `Y₁ = T^{-m} Y₀` over `X × 𝔾_m` through `glueIso`
  (the relation of `PencilEnd.exists_normalForms_lmE`), the entries of `N` have degree `≤ m`
  and the matrix of `Y₁` is the entrywise reflection `reflect m` of `N`.
* `trace_eq_zero_of_mul_self`, `one_le_of_mul_self`: a `2 × 2` matrix over a domain with
  `N * N = f`, `f` not a square, has trace zero; over `ℂ[l]` with entries of degree `≤ m`,
  `1 ≤ m`.
* `vanishesAt_of_matOf_map_eval`, `lineMatrix_map_eval_ne_zero`,
  `lineMatrixInf_map_eval_ne_zero`: if `N(l₀) = 0` then the restriction of `Y` to `X × {l₀}`
  vanishes at `x` in the sense of `SpectralLine.VanishesAt`; so `N(l) ≠ 0` as soon as `Y(l)`
  does not vanish at `x`.
* `lineMatrix_spec`: all of the above together, for general `φ q`, `Y₀`, `Y₁`: `N * N = f`,
  degrees `≤ m`, `N.trace = 0`, `1 ≤ m`, `N.map (eval l) ≠ 0` for every `l` (the hypothesis
  `hpt` of the matrix leaf lemma) and `N.map (coeff m) ≠ 0` (its hypothesis `hlead`, the point
  at infinity).
* `lineMatrix_lmE`: the same for the Lazarsfeld–Mukai bundle, for any normal forms `b₀`, `b₁`
  as given by `PencilEnd.exists_normalForms_lmE`, with the nonvanishing supplied by
  `SpectralLine.not_vanishesAt_fibre_lmE(_infty)` and `¬ IsSquare f` by `NotSquareLM`. The
  shape is that of `MumfordMatrixFull.exists_conj_coeff_isAlgebraic`.
* The dictionary: `pointMap x hx u l : E(x) → Γ(x^* (F|_{X × {l}}))` is a `ℂ`-linear bijection
  (`pointMap_bijective`), the endomorphism `x^* (Y|_{X × {l}})` has matrix `N(l)` through it
  (`pointMap_toLin`), and `N(l) v = y • v` iff `pointMap v` is an eigenvector of
  `x^* (Y|_{X × {l}})` with eigenvalue `y` (`toLin_eq_smul_iff`,
  `lineMatrix_toLin_eq_smul_iff`).
* `finrank_fibreAt`: the fibre at `x` of a sheaf that is finite locally free of rank `r` has
  dimension `r`.

## Not proved

* That `lmE` is `SheafOfModules.IsFiniteLocallyFreeOfRank … 2` as a standalone statement (it
  is established inside the proof of `KernelsDet`, as rank `h0 (curveOf X L t) D`); the basis
  `b : Basis (Fin 2) ℂ (fibreAt x (lmE _ s))` is therefore a hypothesis of `lineMatrix_lmE`,
  and `finrank_fibreAt` produces it from such a statement.
* The identification of `x^* (F|_{X × {l}})`, `F` the family of kernels, with the fibre at `x`
  of the kernel `K_l` of `φ - l q` (through `kerFibreIso`): the dictionary is stated on
  `x^* ((fibreSection X l)^* F)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AbelianPetri.Spectral.FibreMatrix

open LaurentPolynomial PencilEndAlgebra PencilFamily PencilChart PencilEndFibre FibreLine
open PencilEnd PencilEndRestrict Module
open Stacks.RegularSequence Scheme.Modules

section Algebra

/-- A `2 × 2` matrix over a domain whose square is a scalar that is not a square is
traceless. -/
theorem trace_eq_zero_of_mul_self {R : Type*} [CommRing R] [IsDomain R]
    (N : Matrix (Fin 2) (Fin 2) R) (f : R) (hsq : N * N = Matrix.scalar (Fin 2) f)
    (hns : ¬ IsSquare f) : N.trace = 0 := by
  by_contra ht
  rw [Matrix.trace_fin_two] at ht
  have h00 := congrFun (congrFun hsq 0) 0
  have h01 := congrFun (congrFun hsq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide)] at h00 h01
  have hb : N 0 1 = 0 := by
    have : N 0 1 * (N 0 0 + N 1 1) = 0 := by rw [← h01]; ring
    exact (mul_eq_zero.1 this).resolve_right ht
  exact hns ⟨N 0 0, by rw [← h00, hb, zero_mul, add_zero]⟩

/-- Over `ℂ[l]`, a matrix of constants has a square scalar square. -/
theorem one_le_of_mul_self (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (f : Polynomial ℂ)
    (m : ℕ) (hsq : N * N = Matrix.scalar (Fin 2) f) (hns : ¬ IsSquare f)
    (hdeg : ∀ i j, (N i j).natDegree ≤ m) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have hc : ∀ i j, N i j = Polynomial.C ((N i j).coeff 0) := fun i j =>
    Polynomial.eq_C_of_natDegree_le_zero (hdeg i j)
  have h00 := congrFun (congrFun hsq 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at h00
  obtain ⟨a, ha⟩ : ∃ a, N 0 0 = Polynomial.C a := ⟨_, hc 0 0⟩
  obtain ⟨b, hb⟩ : ∃ b, N 0 1 = Polynomial.C b := ⟨_, hc 0 1⟩
  obtain ⟨c, hc'⟩ : ∃ c, N 1 0 = Polynomial.C c := ⟨_, hc 1 0⟩
  rw [ha, hb, hc', ← map_mul, ← map_mul, ← map_add] at h00
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a * a + b * c) (n := 2) (by norm_num)
  exact hns ⟨Polynomial.C z, by rw [← h00, ← hz, pow_two, map_mul]⟩

/-- If `p₁(T⁻¹) = T^{-m} p(T)` then `deg p ≤ m` and `p₁` is the reflection of `p`. -/
theorem natDegree_le_and_eq_reflect (p p₁ : Polynomial ℂ) (m : ℕ)
    (h : chartInf ℂ p₁ = T (-(m : ℤ)) * chartZero ℂ p) :
    p.natDegree ≤ m ∧ p₁ = p.reflect m := by
  have hK : ∀ j : ℤ, (Polynomial.toLaurent p₁).coeff j =
      (Polynomial.toLaurent p).coeff (m - j) := by
    intro j
    have h3 := congrArg (fun g => g.coeff (-j)) h
    simp only [chartInf_apply, chartZero_apply, invert_apply, neg_neg] at h3
    rw [h3, ← one_mul (T (-(m : ℤ))), ← map_one C, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    congr 1
    ring
  have hdeg : p.natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [← coeff_toLaurent_natCast]
    have := hK ((m : ℤ) - i)
    rw [coeff_toLaurent_of_neg p₁ (by omega), sub_sub_cancel] at this
    exact this.symm
  refine ⟨hdeg, ?_⟩
  ext i
  rw [Polynomial.coeff_reflect]
  rcases le_or_gt i m with hi | hi
  · rw [Polynomial.revAt_le hi, ← coeff_toLaurent_natCast, hK, ← coeff_toLaurent_natCast p]
    congr 1
    omega
  · rw [Polynomial.revAt_eq_self_of_lt hi, ← coeff_toLaurent_natCast, hK,
      coeff_toLaurent_of_neg p (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

end Algebra

section MatOf

variable {A : Type*} [CommRing A] [Algebra ℂ A] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {M : Type*} [AddCommGroup M] [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix, in the basis `1 ⊗ b i` of `A ⊗ V`, of an endomorphism of a module trivialised
by `e`. -/
noncomputable def matOf (b : Basis ι ℂ V) (e : A ⊗[ℂ] V ≃ₗ[A] M) (w : M →ₗ[A] M) :
    Matrix ι ι A :=
  LinearMap.toMatrix (Algebra.TensorProduct.basis A b) (Algebra.TensorProduct.basis A b)
    ((e.symm.toLinearMap ∘ₗ w) ∘ₗ e.toLinearMap)

theorem matOf_apply (b : Basis ι ℂ V) (e : A ⊗[ℂ] V ≃ₗ[A] M) (w : M →ₗ[A] M) (j i : ι) :
    matOf b e w j i =
      (Algebra.TensorProduct.basis A b).repr (e.symm (w (e (1 ⊗ₜ[ℂ] b i)))) j := by
  rw [matOf, LinearMap.toMatrix_apply, Algebra.TensorProduct.basis_apply]
  rfl

theorem matOf_comp (b : Basis ι ℂ V) (e : A ⊗[ℂ] V ≃ₗ[A] M) (w w' : M →ₗ[A] M) :
    matOf b e (w ∘ₗ w') = matOf b e w * matOf b e w' := by
  rw [matOf, matOf, matOf, ← LinearMap.toMatrix_comp]
  congr 1
  ext x
  simp

theorem matOf_smul_id (b : Basis ι ℂ V) (e : A ⊗[ℂ] V ≃ₗ[A] M) (a : A) :
    matOf b e (a • LinearMap.id) = Matrix.scalar ι a := by
  ext j i
  rw [matOf_apply, LinearMap.smul_apply, LinearMap.id_apply, _root_.map_smul,
    LinearEquiv.symm_apply_apply, _root_.map_smul, ← Algebra.TensorProduct.basis_apply,
    Basis.repr_self, Matrix.scalar_apply, Matrix.diagonal_apply]
  simp [Finsupp.single_apply, eq_comm]

end MatOf

section Charts

open LineGluing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {M₀ M₁ M₀₁ : Type*} [AddCommGroup M₀] [Module (Polynomial ℂ) M₀]
  [AddCommGroup M₁] [Module (Polynomial ℂ) M₁] [AddCommGroup M₀₁]
  [Module (LaurentPolynomial ℂ) M₀₁] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The two charts of an endomorphism of a trivial sheaf on the line.** If `w₁ = T^{-m} w₀`
on the overlap, the matrices in a constant basis satisfy `N₁(T⁻¹) = T^{-m} N₀(T)`. -/
theorem chartInf_matOf (G : LineGluing ℂ M₀ M₁ M₀₁) (e : LineGluing.Iso (const ℂ V) G)
    (b : Basis ι ℂ V) (w₀ : M₀ →ₗ[Polynomial ℂ] M₀) (w₁ : M₁ →ₗ[Polynomial ℂ] M₁)
    (W : M₀₁ →ₗ[LaurentPolynomial ℂ] M₀₁) (m : ℕ)
    (hw₀ : ∀ s, G.res₀ (w₀ s) = W (G.res₀ s))
    (hw₁ : ∀ s, G.res₁ (w₁ s) = (T (-(m : ℤ)) : LaurentPolynomial ℂ) • W (G.res₁ s))
    (j i : ι) :
    chartInf ℂ (matOf b e.e₁ w₁ j i) = T (-(m : ℤ)) * chartZero ℂ (matOf b e.e₀ w₀ j i) := by
  have h0 : ∀ y : M₀, (const ℂ V).res₀ (e.e₀.symm y) = e.e₀₁.symm (G.res₀ y) := fun y => by
    rw [LinearEquiv.eq_symm_apply, e.comm₀, LinearEquiv.apply_symm_apply]
  have h1 : ∀ y : M₁, (const ℂ V).res₁ (e.e₁.symm y) = e.e₀₁.symm (G.res₁ y) := fun y => by
    rw [LinearEquiv.eq_symm_apply, e.comm₁, LinearEquiv.apply_symm_apply]
  have e0 : G.res₀ (e.e₀ (1 ⊗ₜ[ℂ] b i)) = e.e₀₁ (1 ⊗ₜ[ℂ] b i) := by
    rw [← e.comm₀, const_res₀_tmul, map_one]
  have e1 : G.res₁ (e.e₁ (1 ⊗ₜ[ℂ] b i)) = e.e₀₁ (1 ⊗ₜ[ℂ] b i) := by
    rw [← e.comm₁, const_res₁_tmul, map_one]
  rw [matOf_apply, matOf_apply, ← basis_repr_tensorRes b (chartInf ℂ) chartInf_algebraMap,
    ← basis_repr_tensorRes b (chartZero ℂ) chartZero_algebraMap]
  change (Algebra.TensorProduct.basis _ b).repr ((const ℂ V).res₁ _) j =
    _ * (Algebra.TensorProduct.basis _ b).repr ((const ℂ V).res₀ _) j
  rw [h0, h1, hw₀, hw₁, e0, e1, _root_.map_smul, _root_.map_smul, Finsupp.smul_apply, smul_eq_mul]

end Charts

section Smul

variable {A S : Type} [CommRing A] [CommRing S] {P : Scheme.{0}} (f : P ⟶ Spec (.of A))
  (g : Spec (.of S) ⟶ P) (χ : A →+* S)

/-- Sections over `Spec S` of the pull-back of `a • u` are `χ a` times those of `u`. -/
theorem pullback_smul_app_top (w : g ≫ f = Spec.map (CommRingCat.ofHom χ)) (a : A)
    {M N : P.Modules} (u : M ⟶ N) (y : Γ((Scheme.Modules.pullback g).obj M, ⊤)) :
    letI := Scheme.Modules.linearOverBase f
    letI := specModule S ((Scheme.Modules.pullback g).obj N) ⊤
    ((Scheme.Modules.pullback g).map (a • u)).app ⊤ y =
      χ a • ((Scheme.Modules.pullback g).map u).app ⊤ y := by
  let := Scheme.Modules.linearOverBase f
  let := specModule S ((Scheme.Modules.pullback g).obj N) ⊤
  have h1 := pullback_map_smul f (𝟙 (Spec (.of S))) g χ (by rw [w, Category.id_comp]) a u
  rw [smul_eq_comp_globalSmulCenter (𝟙 (Spec (.of S)))] at h1
  rw [h1]
  refine (globalSmulCenter_app_app _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (smul_Spec_def (R := .of S) _ _).symm
  simp
  rfl

end Smul

section Conj

variable {S : Type} [CommRing S] {A₁ B₁ B₀ A₀ : (Spec (.of S)).Modules}

/-- Transport of a relation `y₁' = t z₀` (up to conjugation by `γ`) through two isomorphisms,
on global sections. -/
theorem conj_app_top (s₁ : A₁ ≅ B₁) (γ : B₁ ≅ B₀) (s₀ : A₀ ≅ B₀) (y₁ : A₁ ⟶ A₁)
    (y₁' : B₁ ⟶ B₁) (z z₀ : B₀ ⟶ B₀) (y₀ : A₀ ⟶ A₀) (t : S)
    (h1 : y₁ ≫ s₁.hom = s₁.hom ≫ y₁') (h2 : y₁' ≫ γ.hom = γ.hom ≫ z)
    (hz : ∀ w : Γ(B₀, ⊤), letI := specModule S B₀ ⊤; z.app ⊤ w = t • z₀.app ⊤ w)
    (h3 : z₀ ≫ s₀.inv = s₀.inv ≫ y₀) (y : Γ(A₁, ⊤)) :
    letI := specModule S A₀ ⊤
    (s₁ ≪≫ γ ≪≫ s₀.symm).hom.app ⊤ (y₁.app ⊤ y) =
      t • y₀.app ⊤ ((s₁ ≪≫ γ ≪≫ s₀.symm).hom.app ⊤ y) := by
  let := specModule S A₀ ⊤
  let := specModule S B₀ ⊤
  have e1 : y₁ ≫ (s₁ ≪≫ γ ≪≫ s₀.symm).hom = s₁.hom ≫ γ.hom ≫ z ≫ s₀.inv := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [reassoc_of% h1, reassoc_of% h2]
  have e2 := ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) e1) y
  refine (show _ = s₀.inv.app ⊤ (z.app ⊤ (γ.hom.app ⊤ (s₁.hom.app ⊤ y))) from e2).trans ?_
  rw [hz]
  refine ((gammaMap s₀.inv).map_smul t _).trans ?_
  congr 1
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k ⊤) h3) (γ.hom.app ⊤ (s₁.hom.app ⊤ y))

end Conj

section Line

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

theorem lineAt_famA_eq :
    lineAt x hx ≫ famA X = Spec.map (CommRingCat.ofHom (RingHom.id (Polynomial ℂ))) := by
  rw [lineAt_famA]
  exact (Spec.map_id _).symm

/-- The sections over the line `{x} × 𝔸¹` of the restriction of a morphism of sheaves on
`X × 𝔸¹`. -/
noncomputable def lineSec {F G : (fam X).Modules} (Y : F ⟶ G) :
    Γ((Scheme.Modules.pullback (lineAt x hx)).obj F, ⊤) →ₗ[Polynomial ℂ]
      Γ((Scheme.Modules.pullback (lineAt x hx)).obj G, ⊤) :=
  gammaMap ((Scheme.Modules.pullback (lineAt x hx)).map Y)

theorem lineSec_comp {F G H : (fam X).Modules} (Y : F ⟶ G) (Y' : G ⟶ H) :
    lineSec x hx (Y ≫ Y') = lineSec x hx Y' ∘ₗ lineSec x hx Y := by
  ext s
  exact congrArg (fun k => Scheme.Modules.Hom.app k ⊤ s)
    ((Scheme.Modules.pullback (lineAt x hx)).map_comp Y Y')

theorem lineSec_id (F : (fam X).Modules) : lineSec x hx (𝟙 F) = LinearMap.id := by
  ext s
  exact congrArg (fun k => Scheme.Modules.Hom.app k ⊤ s)
    ((Scheme.Modules.pullback (lineAt x hx)).map_id F)

theorem lineSec_smul {F G : (fam X).Modules} (a : Polynomial ℂ) (Y : F ⟶ G) :
    lineSec x hx (a • Y) = a • lineSec x hx Y := by
  ext s
  exact pullback_smul_app_top (famA X) (lineAt x hx) (RingHom.id _) (lineAt_famA_eq x hx) a Y s

theorem lineGmAt_famGmA_eq : lineGmAt x hx ≫ famGmA X =
    Spec.map (CommRingCat.ofHom (RingHom.id (LaurentPolynomial ℂ))) := by
  rw [lineGmAt_famGmA]
  exact (Spec.map_id _).symm

end Line

section Glue

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _)

/-- The sections over `{x} × 𝔾_m` of the restriction of an endomorphism of the family of
kernels (chart `l`). -/
noncomputable def overlapSec (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) :
    Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))).obj
        (lineKerZero φ q x hx), ⊤) →ₗ[LaurentPolynomial ℂ]
      Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (chartZero ℂ)))).obj
        (lineKerZero φ q x hx), ⊤) :=
  gammaMap ((Scheme.Modules.pullback specZero).map
    ((Scheme.Modules.pullback (lineAt x hx)).map Y))

theorem res₀_lineSec (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (s : Γ(lineKerZero φ q x hx, ⊤)) :
    (fibreGluing φ q x hx hQ h h').res₀ (lineSec x hx Y s) =
      overlapSec φ q x hx Y ((fibreGluing φ q x hx hQ h h').res₀ s) := by
  rw [fibreGluing_res₀_apply, fibreGluing_res₀_apply]
  exact unitTop_naturality specZero _ s

theorem res₁_lineSec (hQ : Q.IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (m : ℕ)
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    (s : Γ(lineKerInf φ q x hx, ⊤)) :
    (fibreGluing φ q x hx hQ h h').res₁ (lineSec x hx Y₁ s) =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) •
        overlapSec φ q x hx Y₀ ((fibreGluing φ q x hx hQ h h').res₁ s) := by
  have h2 : (Scheme.Modules.pullback (lineGmAt x hx)).map
        ((Scheme.Modules.pullback (chart X (T (-1)))).map Y₁) ≫
      ((Scheme.Modules.pullback (lineGmAt x hx)).mapIso (glueIso hQ φ q h h').symm).hom =
      ((Scheme.Modules.pullback (lineGmAt x hx)).mapIso (glueIso hQ φ q h h').symm).hom ≫
        (Scheme.Modules.pullback (lineGmAt x hx)).map ((T (-(m : ℤ)) : LaurentPolynomial ℂ) •
          (Scheme.Modules.pullback (chart X (T 1))).map Y₀) := by
    rw [Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp, ← Functor.map_comp, ← hrel,
      Iso.inv_hom_id_assoc]
  rw [fibreGluing_res₁_apply, fibreGluing_res₁_apply]
  refine (congrArg _ (unitTop_naturality specInf
    ((Scheme.Modules.pullback (lineAt x hx)).map Y₁) s)).trans ?_
  exact conj_app_top (squareIso (lineGmAt_chartInf x hx) _)
    ((Scheme.Modules.pullback (lineGmAt x hx)).mapIso (glueIso hQ φ q h h').symm)
    (squareIso (lineGmAt_chartZero x hx) _) _ _ _ _ _ _
    (squareIso_hom_naturality (lineGmAt_chartInf x hx) Y₁) h2
    (pullback_smul_app_top (famGmA X) (lineGmAt x hx) (RingHom.id _) (lineGmAt_famGmA_eq x hx)
      (T (-(m : ℤ))) ((Scheme.Modules.pullback (chart X (T 1))).map Y₀))
    (squareIso_inv_naturality (lineGmAt_chartZero x hx) Y₀).symm _

end Glue

section Affine

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- The module of global sections of a sheaf on `Spec R`. -/
noncomputable abbrev gammaModule (K : (Spec (.of R)).Modules) : ModuleCat.{0} (CommRingCat.of R) :=
  (modulesSpecToSheaf.obj K).presheaf.obj (.op ⊤)

noncomputable instance (K : (Spec (.of R)).Modules) : Module R (gammaModule K) :=
  (gammaModule K).isModule

variable (K : (Spec (.of R)).Modules) [K.IsQuasicoherent]

variable (S) in
/-- `S ⊗_R Γ(K) ≃ Γ(Spec S, K|_{Spec S})` for `K` quasi-coherent on `Spec R`. -/
noncomputable def tensorGammaEquiv :
    letI := specModule S
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj K) ⊤
    S ⊗[R] (gammaModule K) ≃ₗ[S]
      Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj K, ⊤) :=
  (pullbackTildeΓTensorEquiv (R := R) (S := S) (gammaModule K)).symm.trans
    (gammaEquiv ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapIso
      (asIso K.fromTildeΓ)))

omit [K.IsQuasicoherent] in
theorem fromTildeΓ_app_toOpen' (v : gammaModule K) :
    K.fromTildeΓ.app ⊤ ((tilde.toOpen (gammaModule K) ⊤).hom v) = v := by
  have h := Scheme.Modules.toOpen_fromTildeΓ_app K ⊤
  have h2 := congrArg (fun k => k.hom v) h
  refine (show _ = _ from h2).trans ?_
  have e : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ ⊤)).op = 𝟙 _ := rfl
  rw [e, CategoryTheory.Functor.map_id]
  rfl

theorem tensorGammaEquiv_one_tmul (v : gammaModule K) :
    tensorGammaEquiv S K (1 ⊗ₜ[R] v) =
      unitTop (Spec.map (CommRingCat.ofHom (algebraMap R S))) K v := by
  have h1 : tensorGammaEquiv S K (1 ⊗ₜ[R] v) =
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
        K.fromTildeΓ).app ⊤
        ((pullbackTildeΓTensorEquiv (R := R) (S := S) (gammaModule K)).symm (1 ⊗ₜ[R] v)) := rfl
  refine h1.trans ?_
  refine (congrArg _ (pullbackTildeΓTensorEquiv_symm_one_tmul (S := S) (gammaModule K) v)).trans ?_
  exact (unitTop_naturality _ K.fromTildeΓ _).symm.trans
    (congrArg _ (fromTildeΓ_app_toOpen' K v))

/-- A morphism from a quasi-coherent sheaf on an affine scheme that vanishes on global sections
is zero. -/
theorem eq_zero_of_app_top {K' : (Spec (.of R)).Modules} (f : K ⟶ K')
    (hf : ∀ s : Γ(K, ⊤), f.app ⊤ s = 0) : f = 0 := by
  have hΓ : moduleSpecΓFunctor.map f = 0 := by
    ext s
    exact hf s
  have n := (Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).naturality f
  simp only [Functor.comp_map, Functor.id_map] at n
  rw [hΓ, Functor.map_zero, zero_comp] at n
  exact (cancel_epi (K.fromTildeΓ)).1 (n.symm.trans comp_zero.symm)

variable (S) in
/-- If every global section of the image of `v` is a multiple of an element of the kernel of
`R → S`, the pull-back of `v` to `Spec S` is zero. -/
theorem pullback_map_eq_zero_of_app_top {K' : (Spec (.of R)).Modules} (v : K ⟶ K')
    (hv : ∀ s : Γ(K, ⊤), ∃ (t : R) (s' : Γ(K', ⊤)), algebraMap R S t = 0 ∧
      letI := specModule R K' ⊤; v.app ⊤ s = t • s') :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map v = 0 := by
  have : ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
      K).IsQuasicoherent := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
  refine eq_zero_of_app_top _ _ fun y => ?_
  obtain ⟨z, rfl⟩ := (tensorGammaEquiv S K).surjective y
  let := specModule S
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj K) ⊤
  let := specModule S
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj K') ⊤
  let := specModule R K' ⊤
  induction z with
  | tmul c s =>
    have hp : c ⊗ₜ[R] s = c • ((1 : S) ⊗ₜ[R] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hp, LinearEquiv.map_smul, tensorGammaEquiv_one_tmul]
    refine ((gammaMap ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map v)).map_smul c _).trans ?_
    obtain ⟨t, s', ht, hs⟩ := hv s
    have h1 : ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
        v).app ⊤ (unitTop (Spec.map (CommRingCat.ofHom (algebraMap R S))) K s) =
        unitTop (Spec.map (CommRingCat.ofHom (algebraMap R S))) K' (v.app ⊤ s) :=
      (unitTop_naturality _ v s).symm
    have h2 : unitTop (Spec.map (CommRingCat.ofHom (algebraMap R S))) K' (t • s') =
        algebraMap R S t • unitTop (Spec.map (CommRingCat.ofHom (algebraMap R S))) K' s' :=
      (gammaPullback (algebraMap R S) K').map_smulₛₗ t s'
    refine (congrArg (fun w => c • w) (h1.trans ((congrArg _ hs).trans h2))).trans ?_
    rw [ht, zero_smul, smul_zero]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, add_zero]

end Affine

section Point

open SpectralLine Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

theorem mem_ker_smul_top_of_one_tmul_eq_zero {A C : Type*} [CommRing A] [CommRing C]
    [Algebra A C] (hsurj : Function.Surjective (algebraMap A C)) {M : Type*} [AddCommGroup M]
    [Module A M] (m : M) (h : (1 : C) ⊗ₜ[A] m = 0) :
    m ∈ RingHom.ker (algebraMap A C) • (⊤ : Submodule A M) := by
  have h1 : Stacks.Divisors.baseChangeQuotEquiv hsurj M ((1 : C) ⊗ₜ[A] m) =
      Submodule.Quotient.mk m := by
    change TensorProduct.quotTensorEquivQuotSMul M _
      (((Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A C) hsurj).symm 1) ⊗ₜ[A] m) = _
    rw [map_one]
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ m
  rw [h, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm

/-- The pull-back along a composite vanishes if it does along another factorisation. -/
theorem pullback_pullback_eq_zero {A B C D : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C}
    {g' : C ⟶ D} (e : f ≫ g = f' ≫ g') {F G : D.Modules} (Y : F ⟶ G)
    (h : (Scheme.Modules.pullback f').map ((Scheme.Modules.pullback g').map Y) = 0) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map Y) = 0 := by
  have n := squareIso_hom_naturality e Y
  rw [h, zero_comp] at n
  exact (cancel_epi (squareIso e F).hom).1 (n.symm.trans comp_zero.symm)

/-- **From the fibre to the stalk at a rational point**: if the pull-back of `Y` to a point
`x` with a retraction vanishes, `Y` vanishes at `x`. -/
theorem vanishesAt_of_pullback_eq_zero {W P : Scheme.{0}} (x : P ⟶ W) (r : W ⟶ P)
    (hx : x ≫ r = 𝟙 P) {F G : W.Modules} (Y : F ⟶ G)
    (hY : (Scheme.Modules.pullback x).map Y = 0) (p : P) : VanishesAt Y (x p) := by
  intro m
  let : Algebra (ringStalk W.sheaf (x p)) (P.presheaf.stalk p) := (x.stalkMap p).hom.toAlgebra
  have hsurj : Function.Surjective (algebraMap (ringStalk W.sheaf (x p)) (P.presheaf.stalk p)) := by
    have h1 : Function.Surjective ((x ≫ r).stalkMap p) := by
      have : SurjectiveOnStalks (x ≫ r) := by rw [hx]; infer_instance
      exact (x ≫ r).stalkMap_surjective p
    rw [Scheme.Hom.stalkMap_comp] at h1
    exact Function.Surjective.of_comp h1
  have h2 := mem_ker_smul_top_of_one_tmul_eq_zero hsurj _ (one_tmul_stalkHom_eq_zero x Y hY p m)
  refine Submodule.smul_mono_left (IsLocalRing.le_maximalIdeal ?_) h2
  exact RingHom.ker_ne_top _

end Point

section Eval

variable {V M P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
  [Module (Polynomial ℂ) M] [AddCommGroup P] [Module ℂ P] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (b : Basis ι ℂ V) (e : Polynomial ℂ ⊗[ℂ] V ≃ₗ[Polynomial ℂ] M)
  (w : M →ₗ[Polynomial ℂ] M) (l : ℂ) (π : M →ₛₗ[Polynomial.evalRingHom l] P)

theorem apply_one_tmul_eq_sum (i : ι) :
    w (e (1 ⊗ₜ[ℂ] b i)) = ∑ j, matOf b e w j i • e (1 ⊗ₜ[ℂ] b j) := by
  have h := (Algebra.TensorProduct.basis (Polynomial ℂ) b).sum_repr
    (e.symm (w (e (1 ⊗ₜ[ℂ] b i))))
  have h2 := congrArg e h
  rw [LinearEquiv.apply_symm_apply, map_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.map_smul, matOf_apply, Algebra.TensorProduct.basis_apply]

/-- The value at the point `l` of the sections `1 ⊗ v`. -/
noncomputable def ptMap : V →ₗ[ℂ] P where
  toFun v := π (e (1 ⊗ₜ[ℂ] v))
  map_add' v v' := by rw [TensorProduct.tmul_add, map_add, map_add]
  map_smul' c v := by
    have h1 : (1 : Polynomial ℂ) ⊗ₜ[ℂ] (c • v) = (c • (1 : Polynomial ℂ)) ⊗ₜ[ℂ] v :=
      (TensorProduct.smul_tmul c 1 v).symm
    have h2 : Polynomial.C c • ((1 : Polynomial ℂ) ⊗ₜ[ℂ] v) =
        (Polynomial.C c • (1 : Polynomial ℂ)) ⊗ₜ[ℂ] v := TensorProduct.smul_tmul' _ _ _
    have h3 : (1 : Polynomial ℂ) ⊗ₜ[ℂ] (c • v) = Polynomial.C c • ((1 : Polynomial ℂ) ⊗ₜ[ℂ] v) := by
      rw [h1, h2, smul_eq_mul, Polynomial.C_mul']
    rw [h3, _root_.map_smul, map_smulₛₗ, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      RingHom.id_apply]

theorem ptMap_apply (v : V) : ptMap e l π v = π (e (1 ⊗ₜ[ℂ] v)) := rfl

/-- **The matrix at a point**: the endomorphism induced at the point `l` has matrix `N(l)`. -/
theorem ptMap_toLin (wP : P →ₗ[ℂ] P) (hπ : ∀ s, π (w s) = wP (π s)) (v : V) :
    wP (ptMap e l π v) =
      ptMap e l π (Matrix.toLin b b ((matOf b e w).map (Polynomial.eval l)) v) := by
  suffices h : wP ∘ₗ ptMap e l π =
      ptMap e l π ∘ₗ Matrix.toLin b b ((matOf b e w).map (Polynomial.eval l)) from
    LinearMap.congr_fun h v
  refine b.ext fun i => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin_self, map_sum, ptMap_apply,
    ← hπ, apply_one_tmul_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ, LinearMap.map_smul, ptMap_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]

omit [Fintype ι] [DecidableEq ι] in
theorem bijective_one_tmul :
    letI : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom l).toAlgebra
    Function.Bijective (fun v : V => (1 : ℂ) ⊗ₜ[Polynomial ℂ] e (1 ⊗ₜ[ℂ] v)) := by
  let : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom l).toAlgebra
  have : IsScalarTower ℂ (Polynomial ℂ) ℂ :=
    IsScalarTower.of_algebraMap_eq fun c => by simp [RingHom.algebraMap_toAlgebra]
  have h : (fun v : V => (1 : ℂ) ⊗ₜ[Polynomial ℂ] e (1 ⊗ₜ[ℂ] v)) =
      (LinearEquiv.lTensor ℂ e) ∘
        (TensorProduct.AlgebraTensorModule.cancelBaseChange ℂ (Polynomial ℂ) ℂ ℂ V).symm ∘
          (TensorProduct.lid ℂ V).symm := by
    funext v
    simp
  rw [h]
  exact (LinearEquiv.bijective _).comp ((LinearEquiv.bijective _).comp (LinearEquiv.bijective _))

end Eval

section NonVanish

open SpectralLine

theorem exists_smul_of_matOf_map_eval {V M : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module (Polynomial ℂ) M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ V) (e : Polynomial ℂ ⊗[ℂ] V ≃ₗ[Polynomial ℂ] M)
    (w : M →ₗ[Polynomial ℂ] M) (l₀ : ℂ)
    (hN : (matOf b e w).map (Polynomial.eval l₀) = 0) (s : M) :
    ∃ s' : M, w s = (Polynomial.X - Polynomial.C l₀ : Polynomial ℂ) • s' := by
  have hNN : matOf b e w = (Polynomial.X - Polynomial.C l₀ : Polynomial ℂ) •
      (matOf b e w).map (· /ₘ (Polynomial.X - Polynomial.C l₀)) := by
    ext j i : 1
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine (Polynomial.mul_divByMonic_eq_iff_isRoot.2 ?_).symm
    exact congrFun (congrFun hN j) i
  have hw : w s = e (Matrix.toLin (Algebra.TensorProduct.basis _ b)
      (Algebra.TensorProduct.basis _ b) (matOf b e w) (e.symm s)) := by
    rw [matOf, Matrix.toLin_toMatrix]
    simp
  refine ⟨e (Matrix.toLin (Algebra.TensorProduct.basis _ b) (Algebra.TensorProduct.basis _ b)
    ((matOf b e w).map (· /ₘ (Polynomial.X - Polynomial.C l₀))) (e.symm s)), ?_⟩
  rw [hw]
  conv_lhs => rw [hNN]
  rw [_root_.map_smul, LinearMap.smul_apply, _root_.map_smul]

theorem isQuasicoherent_of_iso {R : Type} [CommRing R] {K P : (Spec (.of R)).Modules}
    (e : K ≅ P) [P.IsQuasicoherent] : K.IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ]
  have n := (Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).naturality e.hom
  have hP : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).app P) :=
    (inferInstance : IsIso P.fromTildeΓ)
  have h2 : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).app K ≫
      (𝟭 _).map e.hom) := by
    rw [← n]
    infer_instance
  exact IsIso.of_isIso_comp_right
    ((Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).app K) ((𝟭 _).map e.hom)

variable {X : Over (Spec (.of ℂ))} {E : X.left.Modules} [E.IsQuasicoherent]
  (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)

theorem comp_fibreSection (l₀ : ℂ) :
    x ≫ fibreSection X l₀ = aff1Pt l₀ ≫ lineAt x hx := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    erw [fibreSection_famX, lineAt_famX]
    rw [Category.comp_id, ← Category.assoc, aff1Pt_aff1Str, Category.id_comp]
  · rw [Category.assoc, Category.assoc]
    erw [fibreSection_famA, lineAt_famA]
    rw [Category.comp_id, ← Category.assoc, hx, Category.id_comp]

/-- **A zero of the matrix is a zero of the endomorphism**: if the matrix on the line
`{x} × 𝔸¹` of `Y`, in a trivialisation `u`, vanishes at `l₀`, then the restriction of `Y` to
`X × {l₀}` vanishes at `x`. -/
theorem vanishesAt_of_matOf_map_eval {F : (fam X).Modules} (Y : F ⟶ F)
    (u : (Scheme.Modules.pullback (lineAt x hx)).obj F ⟶
      (Scheme.Modules.pullback aff1Str).obj ((Scheme.Modules.pullback x).obj E)) [IsIso u]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ (fibreAt x E)) (l₀ : ℂ)
    (hN : (matOf b (chartEquiv _ u) (lineSec x hx Y)).map (Polynomial.eval l₀) = 0)
    (p : Spec (.of ℂ)) :
    VanishesAt ((Scheme.Modules.pullback (fibreSection X l₀)).map Y) (x p) := by
  have hqc : ((Scheme.Modules.pullback (lineAt x hx)).obj F).IsQuasicoherent :=
    isQuasicoherent_of_iso (asIso u)
  let : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom l₀).toAlgebra
  have h0 : (Scheme.Modules.pullback (aff1Pt l₀)).map
      ((Scheme.Modules.pullback (lineAt x hx)).map Y) = 0 := by
    refine pullback_map_eq_zero_of_app_top ℂ _ _ fun s => ?_
    obtain ⟨s', hs'⟩ := exists_smul_of_matOf_map_eval b (chartEquiv _ u) (lineSec x hx Y) l₀ hN s
    exact ⟨_, s', by simp [RingHom.algebraMap_toAlgebra], hs'⟩
  exact vanishesAt_of_pullback_eq_zero x X.hom hx _
    (pullback_pullback_eq_zero (comp_fibreSection x hx l₀) Y h0) p

/-- **The point `(x, l)`**: the value at `l` of the constant section `1 ⊗ v` of a sheaf on the
line trivialised by `u`, as an element of the fibre at `x` of the restriction to `X × {l}`. -/
noncomputable def pointMap {F : (fam X).Modules}
    (u : (Scheme.Modules.pullback (lineAt x hx)).obj F ⟶
      (Scheme.Modules.pullback aff1Str).obj ((Scheme.Modules.pullback x).obj E)) [IsIso u]
    (l : ℂ) :
    letI := specModule ℂ ((Scheme.Modules.pullback x).obj
      ((Scheme.Modules.pullback (fibreSection X l)).obj F)) ⊤
    fibreAt x E →ₗ[ℂ] Γ((Scheme.Modules.pullback x).obj
      ((Scheme.Modules.pullback (fibreSection X l)).obj F), ⊤) :=
  letI := specModule ℂ ((Scheme.Modules.pullback x).obj
    ((Scheme.Modules.pullback (fibreSection X l)).obj F)) ⊤
  letI := specModule ℂ ((Scheme.Modules.pullback (aff1Pt l)).obj
    ((Scheme.Modules.pullback (lineAt x hx)).obj F)) ⊤
  (gammaMap (squareIso (comp_fibreSection x hx l) F).hom) ∘ₗ
    ptMap (chartEquiv _ u) l (gammaPullback (Polynomial.evalRingHom l) _)

/-- **The dictionary**: the endomorphism of the fibre at `x` of the restriction of `F` to
`X × {l}` induced by `Y` has matrix `N(l)`. -/
theorem pointMap_toLin {F : (fam X).Modules} (Y : F ⟶ F)
    (u : (Scheme.Modules.pullback (lineAt x hx)).obj F ⟶
      (Scheme.Modules.pullback aff1Str).obj ((Scheme.Modules.pullback x).obj E)) [IsIso u]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ (fibreAt x E)) (l : ℂ)
    (v : fibreAt x E) :
    ((Scheme.Modules.pullback x).map ((Scheme.Modules.pullback (fibreSection X l)).map Y)).app ⊤
        (pointMap x hx u l v) =
      pointMap x hx u l (Matrix.toLin b b
        ((matOf b (chartEquiv _ u) (lineSec x hx Y)).map (Polynomial.eval l)) v) := by
  let := specModule ℂ ((Scheme.Modules.pullback (aff1Pt l)).obj
    ((Scheme.Modules.pullback (lineAt x hx)).obj F)) ⊤
  have h1 := ptMap_toLin b (chartEquiv _ u) (lineSec x hx Y) l
    (gammaPullback (Polynomial.evalRingHom l) _)
    (gammaMap ((Scheme.Modules.pullback (aff1Pt l)).map
      ((Scheme.Modules.pullback (lineAt x hx)).map Y)))
    (fun s => unitTop_naturality (aff1Pt l) _ s) v
  have h2 := congrArg (fun k => Scheme.Modules.Hom.app k ⊤)
    (squareIso_hom_naturality (comp_fibreSection x hx l) Y)
  have h3 := ConcreteCategory.congr_hom h2
    (ptMap (chartEquiv _ u) l (gammaPullback (Polynomial.evalRingHom l) _) v)
  have h4 : ((Scheme.Modules.pullback x).map
      ((Scheme.Modules.pullback (fibreSection X l)).map Y)).app ⊤
        ((squareIso (comp_fibreSection x hx l) F).hom.app ⊤
          (ptMap (chartEquiv _ u) l (gammaPullback (Polynomial.evalRingHom l) _) v)) =
      (squareIso (comp_fibreSection x hx l) F).hom.app ⊤
        (((Scheme.Modules.pullback (aff1Pt l)).map
          ((Scheme.Modules.pullback (lineAt x hx)).map Y)).app ⊤
          (ptMap (chartEquiv _ u) l (gammaPullback (Polynomial.evalRingHom l) _) v)) := h3.symm
  have h5 : (squareIso (comp_fibreSection x hx l) F).hom.app ⊤
        (((Scheme.Modules.pullback (aff1Pt l)).map
          ((Scheme.Modules.pullback (lineAt x hx)).map Y)).app ⊤
          (ptMap (chartEquiv _ u) l (gammaPullback (Polynomial.evalRingHom l) _) v)) =
      (squareIso (comp_fibreSection x hx l) F).hom.app ⊤
        (ptMap (chartEquiv _ u) l (gammaPullback (Polynomial.evalRingHom l) _)
          (Matrix.toLin b b
            ((matOf b (chartEquiv _ u) (lineSec x hx Y)).map (Polynomial.eval l)) v)) :=
    congrArg ((squareIso (comp_fibreSection x hx l) F).hom.app ⊤) h1
  exact h4.trans h5

theorem pointMap_bijective {F : (fam X).Modules}
    (u : (Scheme.Modules.pullback (lineAt x hx)).obj F ⟶
      (Scheme.Modules.pullback aff1Str).obj ((Scheme.Modules.pullback x).obj E)) [IsIso u]
    (l : ℂ) : Function.Bijective (pointMap x hx u l) := by
  have hqc : ((Scheme.Modules.pullback (lineAt x hx)).obj F).IsQuasicoherent :=
    isQuasicoherent_of_iso (asIso u)
  let : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom l).toAlgebra
  have h : (pointMap x hx u l : fibreAt x E → _) =
      (gammaEquiv (squareIso (comp_fibreSection x hx l) F)) ∘
        (tensorGammaEquiv ℂ ((Scheme.Modules.pullback (lineAt x hx)).obj F)) ∘
          (fun v : fibreAt x E => (1 : ℂ) ⊗ₜ[Polynomial ℂ] chartEquiv _ u (1 ⊗ₜ[ℂ] v)) := by
    funext v
    exact congrArg ((squareIso (comp_fibreSection x hx l) F).hom.app ⊤)
      (tensorGammaEquiv_one_tmul _ _).symm
  rw [h]
  exact (LinearEquiv.bijective _).comp ((LinearEquiv.bijective _).comp
    (bijective_one_tmul (chartEquiv _ u) l))

/-- **The dictionary, eigenvectors**: `N(l) v = y v` exactly when the point of the fibre at
`x` of `F|_{X × {l}}` attached to `v` is an eigenvector of `Y(l)` with eigenvalue `y`. -/
theorem toLin_eq_smul_iff {F : (fam X).Modules} (Y : F ⟶ F)
    (u : (Scheme.Modules.pullback (lineAt x hx)).obj F ⟶
      (Scheme.Modules.pullback aff1Str).obj ((Scheme.Modules.pullback x).obj E)) [IsIso u]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ (fibreAt x E)) (l y : ℂ)
    (v : fibreAt x E) :
    letI := specModule ℂ ((Scheme.Modules.pullback x).obj
      ((Scheme.Modules.pullback (fibreSection X l)).obj F)) ⊤
    Matrix.toLin b b ((matOf b (chartEquiv _ u) (lineSec x hx Y)).map (Polynomial.eval l)) v =
        y • v ↔
      ((Scheme.Modules.pullback x).map ((Scheme.Modules.pullback (fibreSection X l)).map
        Y)).app ⊤ (pointMap x hx u l v) = y • pointMap x hx u l v := by
  let := specModule ℂ ((Scheme.Modules.pullback x).obj
    ((Scheme.Modules.pullback (fibreSection X l)).obj F)) ⊤
  rw [pointMap_toLin x hx Y u b l v, ← LinearMap.map_smul]
  exact ((pointMap_bijective x hx u l).1.eq_iff).symm

end NonVanish

section Matrix

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
  (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q)) (hQ : Q.IsFiniteType)
  (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ (fibreAt x E))

/-- **The matrix on the line `{x} × 𝔸¹`** (chart `l`) of an endomorphism of the family of
kernels, in a basis of `E(x)`, for `x` off the curve. -/
noncomputable def lineMatrix (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) :
    Matrix ι ι (Polynomial ℂ) :=
  matOf b (constIsoFibreGluing φ q x hx U hxU hU hQ h h').e₀ (lineSec x hx Y)

/-- The matrix on the line `{x} × 𝔸¹` of the chart `l'` at infinity. -/
noncomputable def lineMatrixInf
    (Y : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) :
    Matrix ι ι (Polynomial ℂ) :=
  matOf b (constIsoFibreGluing φ q x hx U hxU hU hQ h h').e₁ (lineSec x hx Y)

theorem lineMatrix_comp (Y Y' : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) :
    lineMatrix φ q x hx U hxU hU hQ h h' b (Y ≫ Y') =
      lineMatrix φ q x hx U hxU hU hQ h h' b Y' * lineMatrix φ q x hx U hxU hU hQ h h' b Y := by
  rw [lineMatrix, lineSec_comp, matOf_comp]
  rfl

theorem lineMatrix_smul_id (a : Polynomial ℂ) :
    lineMatrix φ q x hx U hxU hU hQ h h' b (a • 𝟙 _) = Matrix.scalar ι a := by
  rw [lineMatrix, lineSec_smul, lineSec_id, matOf_smul_id]

/-- `N * N = f`. -/
theorem lineMatrix_mul_self (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (f : Polynomial ℂ) (hY : Y ≫ Y = f • 𝟙 _) :
    lineMatrix φ q x hx U hxU hU hQ h h' b Y * lineMatrix φ q x hx U hxU hU hQ h h' b Y =
      Matrix.scalar ι f := by
  rw [← lineMatrix_comp, hY, lineMatrix_smul_id]

/-- **The chart at infinity**: if `Y₁ = T^{-m} Y₀` over `X × 𝔾_m` through `glueIso`, the entries
of the matrix of `Y₀` have degree `≤ m` and the matrix of `Y₁` is its reflection. -/
theorem lineMatrix_natDegree_le_and_reflect
    (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (m : ℕ)
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    (j i : ι) :
    (lineMatrix φ q x hx U hxU hU hQ h h' b Y₀ j i).natDegree ≤ m ∧
      lineMatrixInf φ q x hx U hxU hU hQ h h' b Y₁ j i =
        (lineMatrix φ q x hx U hxU hU hQ h h' b Y₀ j i).reflect m :=
  natDegree_le_and_eq_reflect _ _ m
    (chartInf_matOf (fibreGluing φ q x hx hQ h h')
      (constIsoFibreGluing φ q x hx U hxU hU hQ h h') b (lineSec x hx Y₀) (lineSec x hx Y₁)
      (overlapSec φ q x hx Y₀) m (res₀_lineSec φ q x hx hQ h h' Y₀)
      (res₁_lineSec φ q x hx hQ h h' Y₀ Y₁ m hrel) j i)

/-- **The dictionary for `lineMatrix`.** -/
theorem lineMatrix_toLin_eq_smul_iff
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) (l y : ℂ) (v : fibreAt x E) :
    haveI := isIso_lineTrivZero φ q x hx U hxU hU
    letI := specModule ℂ ((Scheme.Modules.pullback x).obj
      ((Scheme.Modules.pullback (fibreSection X l)).obj (kernel (pencilFamily φ q)))) ⊤
    Matrix.toLin b b ((lineMatrix φ q x hx U hxU hU hQ h h' b Y).map (Polynomial.eval l)) v =
        y • v ↔
      ((Scheme.Modules.pullback x).map ((Scheme.Modules.pullback (fibreSection X l)).map
        Y)).app ⊤ (pointMap x hx (lineTrivZero φ q x hx) l v) =
        y • pointMap x hx (lineTrivZero φ q x hx) l v :=
  haveI := isIso_lineTrivZero φ q x hx U hxU hU
  toLin_eq_smul_iff x hx Y (lineTrivZero φ q x hx) b l y v

open SpectralLine in
include hxU hU in
/-- **The matrix does not vanish at `l`** if the restriction of `Y` to `X × {l}` does not vanish
at `x`. -/
theorem lineMatrix_map_eval_ne_zero
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) (l : ℂ) (p : Spec (.of ℂ))
    (hnv : ¬ VanishesAt ((Scheme.Modules.pullback (fibreSection X l)).map Y) (x p)) :
    (lineMatrix φ q x hx U hxU hU hQ h h' b Y).map (Polynomial.eval l) ≠ 0 := fun hN =>
  have := isIso_lineTrivZero φ q x hx U hxU hU
  hnv (vanishesAt_of_matOf_map_eval x hx Y (lineTrivZero φ q x hx) b l hN p)

open SpectralLine in
include hxU hU in
theorem lineMatrixInf_map_eval_ne_zero
    (Y : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q)) (l : ℂ)
    (p : Spec (.of ℂ))
    (hnv : ¬ VanishesAt ((Scheme.Modules.pullback (fibreSection X l)).map Y) (x p)) :
    (lineMatrixInf φ q x hx U hxU hU hQ h h' b Y).map (Polynomial.eval l) ≠ 0 := fun hN =>
  have := isIso_lineTrivInf φ q x hx U hxU hU
  hnv (vanishesAt_of_matOf_map_eval x hx Y (lineTrivInf φ q x hx) b l hN p)

end Matrix

section Main

open SpectralLine

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
  (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q)) (hQ : Q.IsFiniteType)
  (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ))
  (b : Basis (Fin 2) ℂ (fibreAt x E))

/-- **H2, the matrix on the line through a point off the curve.** For `x ∉ C`, a basis of
`E(x)`, endomorphisms `Y₀`, `Y₁` of the two families of kernels with `Y₀² = f`, `f` not a
square, `Y₁ = T^{-m} Y₀` through `glueIso`, and `Y₀(l)`, `Y₁(0)` not vanishing at `x`: the
matrix `N` of `Y₀` on `{x} × 𝔸¹` satisfies `N * N = f`, has entries of degree `≤ m`, trace
zero, `1 ≤ m`, vanishes at no `l`, and its coefficient of degree `m` is not zero. -/
theorem lineMatrix_spec
    (Y₀ : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q))
    (Y₁ : kernel (pencilFamilyInfty φ q) ⟶ kernel (pencilFamilyInfty φ q))
    (f : Polynomial ℂ) (m : ℕ) (hY : Y₀ ≫ Y₀ = f • 𝟙 _) (hns : ¬ IsSquare f)
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map Y₁ ≫
        (glueIso hQ φ q h h').inv =
      (T (-(m : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map Y₀)
    (p : Spec (.of ℂ))
    (hnv₀ : ∀ l : ℂ, ¬ VanishesAt ((Scheme.Modules.pullback (fibreSection X l)).map Y₀) (x p))
    (hnv₁ : ¬ VanishesAt ((Scheme.Modules.pullback (fibreSection X 0)).map Y₁) (x p)) :
    lineMatrix φ q x hx U hxU hU hQ h h' b Y₀ * lineMatrix φ q x hx U hxU hU hQ h h' b Y₀ =
        Matrix.scalar (Fin 2) f ∧
      (∀ i j, (lineMatrix φ q x hx U hxU hU hQ h h' b Y₀ i j).natDegree ≤ m) ∧
      (lineMatrix φ q x hx U hxU hU hQ h h' b Y₀).trace = 0 ∧ 1 ≤ m ∧
      (∀ l : ℂ, (lineMatrix φ q x hx U hxU hU hQ h h' b Y₀).map (Polynomial.eval l) ≠ 0) ∧
      (lineMatrix φ q x hx U hxU hU hQ h h' b Y₀).map (fun r => r.coeff m) ≠ 0 := by
  have hsq := lineMatrix_mul_self φ q x hx U hxU hU hQ h h' b Y₀ f hY
  have hd := lineMatrix_natDegree_le_and_reflect φ q x hx U hxU hU hQ h h' b Y₀ Y₁ m hrel
  refine ⟨hsq, fun i j => (hd i j).1, trace_eq_zero_of_mul_self _ f hsq hns,
    one_le_of_mul_self _ f m hsq hns fun i j => (hd i j).1,
    fun l => lineMatrix_map_eval_ne_zero φ q x hx U hxU hU hQ h h' b Y₀ l p (hnv₀ l), ?_⟩
  intro h0
  refine lineMatrixInf_map_eval_ne_zero φ q x hx U hxU hU hQ h h' b Y₁ 0 p hnv₁ ?_
  ext i j
  have h1 := congrFun (congrFun h0 i) j
  rw [Matrix.map_apply, Matrix.zero_apply] at h1 ⊢
  rw [(hd i j).2, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect,
    Polynomial.revAt_le (Nat.zero_le m)]
  exact h1

end Main

/-- **The fibre of a locally free sheaf of rank `r` has dimension `r`.** -/
theorem finrank_fibreAt {X : Over (Spec (.of ℂ))} (x : Spec (.of ℂ) ⟶ X.left)
    (E : X.left.Modules) [E.IsQuasicoherent] (r : ℕ)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} E r) :
    finrank ℂ (fibreAt x E) = r := by
  have h1 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback x).obj E) r :=
    @AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback _ _ x E r hE
  have h2 := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
    (asIso ((Scheme.Modules.pullback x).obj E).fromTildeΓ).symm h1
  exact ((Stacks.Modules.tilde_isFiniteLocallyFreeOfRank_iff_module ℂ
    (fibreAt x E) r).1 h2).finrank_eq


section LM

open SpectralLine NotSquare
open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **H2 for the Lazarsfeld–Mukai bundle.** For normal forms `(1, Y₀)`, `(1, Y₁)` as in
`PencilEnd.exists_normalForms_lmE`, a `ℂ`-point `x` off the curve and a basis of `E(x)`, the
matrix `N` of `Y₀` on `{x} × 𝔸¹` satisfies `N * N = f`, has entries of degree `≤ d`, trace
zero, `1 ≤ d`, `N(l) ≠ 0` for every `l`, and its coefficient of degree `d` is not zero. -/
theorem lineMatrix_lmE (hdim : topologicalKrullDim X.left = 2)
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
    [(lmE _ s).IsQuasicoherent] [(pushedLineBundle L t (K - D)).IsQuasicoherent]
    (hQ : (pushedLineBundle L t (K - D)).IsFiniteType) (h : ∀ l : ℂ, Epi (φ - l • q))
    (h' : ∀ l : ℂ, Epi (q - l • φ))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ)
    (b₁ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamilyInfty φ q))))
    (f₁ : Polynomial ℂ) (d : ℕ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (h₁ : b₁ 0 = 1) (hf₁ : b₁ 1 * b₁ 1 = f₁ • (1 : End _))
    (hrel : (glueIso hQ φ q h h').hom ≫ (Scheme.Modules.pullback (chart X (T (-1)))).map
          (endLin (R := Polynomial ℂ) _ (b₁ 1)) ≫ (glueIso hQ φ q h h').inv =
        (T (-(d : ℤ)) : LaurentPolynomial ℂ) • (Scheme.Modules.pullback (chart X (T 1))).map
          (endLin (R := Polynomial ℂ) _ (b₀ 1)))
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
    (b : Basis (Fin 2) ℂ (fibreAt x (lmE _ s))) :
    ¬ IsSquare f ∧
      lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1)) *
          lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1)) =
        Matrix.scalar (Fin 2) f ∧
      (∀ i j, (lineMatrix φ q x hx U hxU hU hQ h h' b
        (endLin (R := Polynomial ℂ) _ (b₀ 1)) i j).natDegree ≤ d) ∧
      (lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1))).trace = 0 ∧
      1 ≤ d ∧
      (∀ l : ℂ, (lineMatrix φ q x hx U hxU hU hQ h h' b
        (endLin (R := Polynomial ℂ) _ (b₀ 1))).map (Polynomial.eval l) ≠ 0) ∧
      (lineMatrix φ q x hx U hxU hU hQ h h' b
        (endLin (R := Polynomial ℂ) _ (b₀ 1))).map (fun r => r.coeff d) ≠ 0 := by
  obtain ⟨-, hns⟩ := ne_zero_and_not_isSquare hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w
    hS φ hq hφ hdeg hg b₀ f h₀ hf
  have p : Spec (.of ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨hns, lineMatrix_spec φ q x hx U hxU hU hQ h h' b _ _ f d ?_ hns hrel p (fun l => ?_) ?_⟩
  · rw [← endLin_mul, hf, LinearEquiv.map_smul, endLin_one]
  · simpa using not_vanishesAt_fibre_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ
      b₀ f h₀ hf l 0 (x p)
  · simpa using not_vanishesAt_fibre_lmE_infty hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ
      hq hφ b₁ f₁ h₁ hf₁ 0 0 (x p)

end LM

end AbelianPetri.Spectral.FibreMatrix

