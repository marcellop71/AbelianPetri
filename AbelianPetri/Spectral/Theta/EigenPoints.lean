/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.FibreMatrixLM
import AbelianPetri.Spectral.EigenFibreClass
import AbelianPetri.Spectral.Theta.GenericPoint
import AbelianPetri.Spectral.MatrixRoots

/-!
# Points of the spectral curve over a line, as maps `P_a ⟶ E` (route T: T5 (iii), (iv), count)

Setting of `FibreMatrixLM.exists_normalForms_lineMatrix_lmE`: `E = E_{C,A}` (`lmE`),
`0 → 𝒪^m → E → Q → 0` exact (`j`, `q`), a second map `φ : E ⟶ Q`, `K_l = ker (φ - l q)`, a
`ℂ`-point `x`, a basis `b` of the fibre `E(x)` (`fibreAt x E`, the global sections of `x^* E`),
`N = lineMatrix … b Y` the matrix of the spectral endomorphism `Y` on the line `{x} × 𝔸¹`,
`N² = f`, entries of degree `≤ d` (`IsLineMatrix f d N`). `P_a = fibreBundle L a`,
`[P_a] = φ_L(a)`.

## What is proved

* **E1 (T5 (iii))**, `exists_picZero_hom_of_eigen`: an eigenvector `v ≠ 0`, `N(l) v = y₀ v`,
  gives `P` invertible with `[P] ∈ Pic⁰`, `[P] ≠ 0`, and `u : P ⟶ K_l`, `u ≠ 0`,
  `u ≫ (Y(l) - y₀) = 0`, such that every global section of `x^* P` is sent by
  `x^*(u ≫ ι)` into the line `ℂ v ⊂ E(x)` (`pullback_comp_ι_mem_span`, `mem_span_of_eigen`).
  No hypothesis `f(l) ≠ 0`. `exists_class_of_eigen`: the same for every `P_a` with
  `φ_L(a) = [P]`.
* **E2 (T5 (iv))**, `linearIndependent_of_two_eigen`, `two_le_finrank_hom_of_two_eigen`:
  nonzero `ψ, ψ' : P ⟶ E` with `φ ψ = l q ψ`, `φ ψ' = l' q ψ'`, `l ≠ l'`, are linearly
  independent, so `dim Hom(P, E) ≥ 2` (for `0 → 𝒪^m → E → Q → 0` exact, `[P] ∈ Pic⁰` nonzero).
  `eigenBadSet L φ q f A₂ = {f = 0} ∪ {l | ∃ a ∈ A₂, InZ L φ q a l}` is finite for `A₂` finite
  (`finite_eigenBadSet`), and if `A₂` contains every `a ∉ K(L)` with `dim Hom(P_a, E) ≥ 2`,
  then for `l ≠ l'`, `l` outside it, points over `l` and `l'` have different classes
  (`phi_ne_of_inZ`).
* **E3 (the count)**, `exists_points_of_direction`: for such an `A₂` and a finite `S₀ ⊂ ℂ`
  there is a finite `B ⊂ ℂ` such that for every `v = v₀ b₀ + v₁ b₁` with `v₀ ≠ 0`,
  `v₁ / v₀ ∉ B` there is a finite set `T` of `d · |K(L)|` points `a`, with `φ_L(a) ≠ 0`,
  `a ∉ A₂`, each with `l ∉ S₀`, `f(l) ≠ 0` and `ψ : P_a ⟶ E`, `ψ ≠ 0`, `φ ψ = l q ψ`, whose
  fibre at `x` has image in `ℂ v` (`exists_eigen_of_pv_root`, `MatrixRoots.exists_vector_roots`).

## What is NOT proved

* **The dual form.** The statements are about `ψ : P_a ⟶ E` and the fibre `Γ(x^* E, ⊤)`. The
  form `Theta/Sections.lean` consumes is: `θ_a : 𝒲 ⟶ P_a^∨` (`E = 𝒲^∨`,
  `θ_a = toDoubleDual 𝒲 ≫ dualMap ψ`) and one `w : κ ⟶ (tensorRightInvertible X.left 𝒲).obj κ`,
  `κ = pointSheaf X x₀`, `w ≠ 0`, with `w ≫ (tensorRightMap θ_a).app κ = 0` for every `a ∈ T`.
  Missing: for `W` finite locally free, `ψ : P ⟶ dualSheaf W` with `P` invertible, and
  `v ∈ Γ(x^* dualSheaf W, ⊤)` containing the image of `x^* ψ` on global sections, a
  `w : κ ⟶ κ ⊗ W`, depending on `v` only, nonzero when the fibre has dimension `≥ 2`, with
  `w ≫ (κ ⊗ (toDoubleDual W ≫ dualMap ψ)) = 0`; that is, the identification
  `Hom(κ, κ ⊗ W) ≅ W(x₀)` (not proved in `Theta/SectionsPoint.lean` either) and its
  compatibility with the pairing `W(x₀) × W^∨(x₀) → ℂ`.
* `|K(L)| = n²` is not used: the count is `d · (KL.kernelSet X L).ncard`
  (`KInv.card_klSubgroup` gives `n²` under its own hypotheses).
* `T` is not all of the points over the roots of `p_v`; nothing is said about `v₀ = 0`.
* That `θ_a ≠ 0` and that `coker θ_a` has support of dimension `≤ 1` (the hypothesis of
  `EigenPointsSupport.mem_supp_cokernel_of_comp_theta_eq_zero`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AbelianPetri.Spectral.Theta

open LaurentPolynomial PencilEndAlgebra PencilFamily PencilChart PencilEndFibre FibreLine
open PencilEnd PencilEndRestrict Module SpectralLine NotSquare FibreMatrix

section Algebra

/-- A traceless nonzero `2 × 2` matrix has eigenspaces of dimension at most one. -/
theorem mem_span_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] (b : Basis (Fin 2) ℂ V)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) (hA : A ≠ 0) (y : ℂ) (v v' : V)
    (hv : v ≠ 0) (h1 : Matrix.toLin b b A v = y • v) (h2 : Matrix.toLin b b A v' = y • v') :
    v' ∈ Submodule.span ℂ {v} := by
  by_contra hn
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b
  have hli : LinearIndependent ℂ ![v, v'] := by
    rw [LinearIndependent.pair_iff' hv]
    intro a ha
    exact hn (Submodule.mem_span_singleton.2 ⟨a, ha⟩)
  have hfr : Module.finrank ℂ V = 2 := by simpa using Module.finrank_eq_card_basis b
  have hspan : Submodule.span ℂ (Set.range ![v, v']) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hfr])
  have hT : Matrix.toLin b b A = y • LinearMap.id := by
    refine LinearMap.ext_on_range hspan fun i => ?_
    fin_cases i
    · simpa using h1
    · simpa using h2
  have hA' : A = y • 1 := by
    have h3 := congrArg (LinearMap.toMatrix b b) hT
    simpa using h3
  rw [hA', Matrix.trace_smul, Matrix.trace_one] at htr
  have hy : y = 0 := by simpa using htr
  exact hA (by rw [hA', hy, zero_smul])

end Algebra

section Link

open Scheme.Modules

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}
  [E.IsQuasicoherent] [Q.IsQuasicoherent] (φ q : E ⟶ Q) (x : Spec (.of ℂ) ⟶ X.left)
  (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens) (hxU : Set.range x.base ⊆ U)
  (hU : IsZero ((Scheme.Modules.pullback U.ι).obj Q)) (hQ : Q.IsFiniteType)
  (h : ∀ l : ℂ, Epi (φ - l • q))

omit [LocallyOfFiniteType X.hom] in
include hx in
/-- Sections at a `ℂ`-point of the pull-back of `c • u` are `c` times those of `u`. -/
theorem pullback_point_smul_app_top (c : ℂ) {M N : X.left.Modules} (u : M ⟶ N)
    (y : Γ((Scheme.Modules.pullback x).obj M, ⊤)) :
    letI := specModule ℂ ((Scheme.Modules.pullback x).obj N) ⊤
    ((Scheme.Modules.pullback x).map (c • u)).app ⊤ y =
      c • ((Scheme.Modules.pullback x).map u).app ⊤ y := by
  have w : x ≫ X.hom = Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
    rw [hx]; exact Spec.map_id _ |>.symm
  have h1 := pullback_smul_app_top X.hom x (RingHom.id ℂ) w c u y
  rw [KernelsPicZero.linearOverBase_eq_modulesLinear] at h1
  exact h1

include hxU hU in
/-- **T5 (iii), the fibre.** Let `x` be a `ℂ`-point off the curve, `N` the matrix of `Y` on the
line through `x` in a basis of `E(x)`, with trace zero and `N(l) ≠ 0`, and `v ≠ 0` an eigenvector
of `N(l)` with eigenvalue `y₀`. If `u : P ⟶ K_l` is killed by `Y(l) - y₀`, the fibre at `x` of
`P ⟶ K_l ⟶ E` has its image in the line `ℂ v`. -/
theorem pullback_comp_ι_mem_span (h' : ∀ l : ℂ, Epi (q - l • φ))
    (b : Basis (Fin 2) ℂ (fibreAt x E))
    (Y : kernel (pencilFamily φ q) ⟶ kernel (pencilFamily φ q)) (l y₀ : ℂ)
    (htr : (lineMatrix φ q x hx U hxU hU hQ h h' b Y).trace = 0)
    (hne : (lineMatrix φ q x hx U hxU hU hQ h h' b Y).map (Polynomial.eval l) ≠ 0)
    (v : fibreAt x E) (hv : v ≠ 0)
    (hNv : Matrix.toLin b b ((lineMatrix φ q x hx U hxU hU hQ h h' b Y).map (Polynomial.eval l))
      v = y₀ • v)
    {P : X.left.Modules} (u : P ⟶ kernel (φ - l • q))
    (hu : u ≫ (FibreMatrix.fibreEnd φ q hQ h Y l - y₀ • 𝟙 (kernel (φ - l • q))) = 0)
    (p : Γ((Scheme.Modules.pullback x).obj P, ⊤)) :
    ((Scheme.Modules.pullback x).map (u ≫ kernel.ι (φ - l • q))).app ⊤ p ∈
      Submodule.span ℂ {v} := by
  let := specModule ℂ ((Scheme.Modules.pullback x).obj (kernel (φ - l • q))) ⊤
  set k := ((Scheme.Modules.pullback x).map u).app ⊤ p with hk
  have hu' : u ≫ FibreMatrix.fibreEnd φ q hQ h Y l = y₀ • u := by
    have h0 := hu
    rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, sub_eq_zero] at h0
    exact h0
  have hke : ((Scheme.Modules.pullback x).map (FibreMatrix.fibreEnd φ q hQ h Y l)).app ⊤ k =
      y₀ • k := by
    have h1 := pullback_point_smul_app_top x hx y₀ u p
    rw [← hu', Functor.map_comp] at h1
    exact h1
  obtain ⟨v', hv'⟩ := (kerPoint_bijective φ q x hx U hxU hU hQ h l).2 k
  rw [← hv'] at hke
  have hNv' := (lineMatrix_toLin_eq_smul_iff_kerPoint φ q x hx U hxU hU hQ h h' b Y l y₀ v').2 hke
  have hι : ((Scheme.Modules.pullback x).map (u ≫ kernel.ι (φ - l • q))).app ⊤ p = v' := by
    rw [Functor.map_comp]
    refine Eq.trans ?_ (ι_kerPoint φ q x hx U hxU hU hQ h l v')
    rw [hv']
    rfl
  rw [hι]
  have htr' : ((lineMatrix φ q x hx U hxU hU hQ h h' b Y).map (Polynomial.eval l)).trace = 0 := by
    have := congrArg (Polynomial.eval l) htr
    rw [Polynomial.eval_zero] at this
    rw [← this]
    exact (AddMonoidHom.map_trace (Polynomial.evalRingHom l).toAddMonoidHom _).symm
  exact mem_span_of_eigen b _ htr' hne y₀ v v' hv hNv hNv'

end Link

section Eigen

open ExceptionalCurveContraction KLVanish PencilIncidenceFibres
open MonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **E2 (T5 (iv)): maps into two different kernels of the pencil are independent.** For
`0 → 𝒪^m → E → Q → 0` exact, `P ∈ Pic⁰` nontrivial and `l ≠ l'`: nonzero `ψ, ψ' : P ⟶ E` with
`φ ψ = l q ψ`, `φ ψ' = l' q ψ'` are linearly independent. -/
theorem linearIndependent_of_two_eigen (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (j : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : E ⟶ Q) {l l' : ℂ} (hll : l ≠ l')
    (ψ ψ' : P ⟶ E) (hψ : ψ ≠ 0) (hψ' : ψ' ≠ 0) (hl : ψ ≫ (φ - l • q) = 0)
    (hl' : ψ' ≫ (φ - l' • q) = 0) : LinearIndependent ℂ ![ψ, ψ'] := by
  rw [LinearIndependent.pair_iff' hψ]
  intro a ha
  refine hψ' (eq_zero_of_comp_two hdim hamp hNS P hp hne j q w hS φ ψ' hll ?_ hl')
  rw [← ha, Linear.smul_comp, hl, smul_zero]

/-- **E2: `dim Hom(P, E) ≥ 2`** when `P` maps nontrivially into two different kernels of the
pencil. -/
theorem two_le_finrank_hom_of_two_eigen (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (j : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hE : E.IsCoherent) (φ : E ⟶ Q) {l l' : ℂ}
    (hll : l ≠ l') (u : P ⟶ kernel (φ - l • q)) (hu : u ≠ 0) (u' : P ⟶ kernel (φ - l' • q))
    (hu' : u' ≠ 0) : 2 ≤ Module.finrank ℂ (P ⟶ E) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hP : P.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P
  have : FiniteDimensional ℂ (P ⟶ E) :=
    Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X P E hP hE
  have hli := linearIndependent_of_two_eigen hdim hamp hNS P hp hne j q w hS φ hll
    (u ≫ kernel.ι _) (u' ≫ kernel.ι _)
    (fun h0 => hu (by rw [← cancel_mono (kernel.ι (φ - l • q)), h0, zero_comp]))
    (fun h0 => hu' (by rw [← cancel_mono (kernel.ι (φ - l' • q)), h0, zero_comp]))
    (by rw [Category.assoc, kernel.condition, comp_zero])
    (by rw [Category.assoc, kernel.condition, comp_zero])
  simpa using hli.fintype_card_le_finrank

end Eigen

section Vector

open Polynomial in
/-- A root `l` of `p_v = det [v | N v]` gives an eigenvector: `N(l) v = y₀ v`, for `v₀ ≠ 0`. -/
theorem exists_eigen_of_pv_root {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis (Fin 2) ℂ V) (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (v : Fin 2 → ℂ)
    (h0 : v 0 ≠ 0) (l : ℂ) (hl : (pv N v).eval l = 0) :
    ∃ y₀ : ℂ, Matrix.toLin b b (N.map (Polynomial.eval l)) (b.equivFun.symm v) =
      y₀ • b.equivFun.symm v := by
  set A := N.map (Polynomial.eval l) with hA
  have hdet : v 0 * (A.mulVec v) 1 - (A.mulVec v) 0 * v 1 = 0 := by
    rw [← hl, pv, Matrix.det_fin_two_of]
    simp [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨(A.mulVec v) 0 / v 0, ?_⟩
  have hmul : A.mulVec v = ((A.mulVec v) 0 / v 0) • v := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]; field_simp
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hdet
  have hr : ⇑(b.repr (b.equivFun.symm v)) = v := b.equivFun.apply_symm_apply v
  generalize A.mulVec v 0 / v 0 = c at hmul ⊢
  rw [Matrix.toLin_apply, hr, hmul]
  simp only [Basis.equivFun_symm_apply, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

end Vector

section LM

open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open EigenQuotient PencilIncidenceFibres
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear famLinear famGmLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- An eigenvalue of `N(l)` is a square root of `f(l)`. -/
theorem sq_eq_eval_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] (b : Basis (Fin 2) ℂ V)
    (N : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (f : Polynomial ℂ)
    (hN : N * N = Matrix.scalar (Fin 2) f) (l y₀ : ℂ) (v : V) (hv : v ≠ 0)
    (hNv : Matrix.toLin b b (N.map (Polynomial.eval l)) v = y₀ • v) : y₀ ^ 2 = f.eval l := by
  have h1 : N.map (Polynomial.eval l) * N.map (Polynomial.eval l) =
      Matrix.scalar (Fin 2) (f.eval l) := by
    have h3 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) =>
      M.map (Polynomial.evalRingHom l)) hN
    simp only [Matrix.map_mul] at h3
    rw [Polynomial.coe_evalRingHom] at h3
    rw [h3]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  have h4 := congrArg (fun A => Matrix.toLin b b A v) h1
  simp only [Matrix.toLin_mul b b b, LinearMap.comp_apply, hNv, map_smul] at h4
  have h5 : Matrix.toLin b b (Matrix.scalar (Fin 2) (f.eval l)) v = f.eval l • v := by
    have : Matrix.scalar (Fin 2) (f.eval l) = f.eval l • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [this, map_smul, Matrix.toLin_one]
    rfl
  rw [h5, smul_smul, ← sub_eq_zero, ← sub_smul] at h4
  rcases smul_eq_zero.1 h4 with h6 | h6
  · rw [pow_two]; exact sub_eq_zero.1 h6
  · exact absurd h6 hv

variable (L) in
/-- **The excluded values of `l`** (T5 (iv)): the zeros of `f` and the `l` over a point of `A₂`
in the incidence. -/
def eigenBadSet {E Q : X.left.Modules} (φ q : E ⟶ Q) (f : Polynomial ℂ)
    (A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) : Set ℂ :=
  {l | f.eval l = 0} ∪ {l | ∃ a ∈ A₂, InZ L φ q a l}

/-- **E2: the excluded set is finite**, for `f ≠ 0` and `A₂` finite. -/
theorem finite_eigenBadSet (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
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
    (f : Polynomial ℂ) (hf0 : f ≠ 0) (A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
    (hA₂ : A₂.Finite) : (eigenBadSet L φ q f A₂).Finite := by
  refine Set.Finite.union ?_ ?_
  · exact (f.roots.toFinset.finite_toSet).subset fun l hl => by
      simpa [Polynomial.mem_roots hf0] using hl
  · have h1 : {l | ∃ a ∈ A₂, InZ L φ q a l} = ⋃ a ∈ A₂, {l | InZ L φ q a l} := by
      ext l; simp
    rw [h1]
    refine hA₂.biUnion fun a _ => ?_
    by_cases ha : KL.phi X L a = 0
    · have hinf := DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS t hg D K
        hKc hD h2 hdeg
      have h0 : {l | InZ L φ q a l} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun l =>
        not_inZ_of_phi_eq_zero hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 hinf j q w hS hq φ hφ
          hdeg hg ha l
      rw [h0]
      exact Set.finite_empty
    · exact (inZ_line_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs j q w hS φ ha).1

/-- **E2: outside the excluded set, different `l` give different cosets.** If `A₂` contains
every point `a ∉ K(L)` with `dim Hom(P_a, E) ≥ 2`, and `l ≠ l'` with `l` outside the excluded
set, then points `a`, `a'` in the incidence over `l`, `l'` have `φ_L(a) ≠ φ_L(a')`. -/
theorem phi_ne_of_inZ (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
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
    (f : Polynomial ℂ) (A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X))
    (hA : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
      2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ s) → a ∈ A₂)
    {l l' : ℂ} (hll : l ≠ l') (hl : l ∉ eigenBadSet L φ q f A₂)
    {a a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (ha : InZ L φ q a l) (ha' : InZ L φ q a' l') :
    KL.phi X L a ≠ KL.phi X L a' := by
  intro heq
  have hinf := DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS t hg D K
    hKc hD h2 hdeg
  have hne : KL.phi X L a ≠ 0 := fun h0 =>
    not_inZ_of_phi_eq_zero hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 hinf j q w hS hq φ hφ
      hdeg hg h0 l ha
  obtain ⟨u, hu⟩ := ha
  obtain ⟨u', hu'⟩ := inZ_of_phi_eq L φ q heq ha'
  have := isInvertibleModule_fibreBundle L a
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have h2' := two_le_finrank_hom_of_two_eigen hdim hamp hNS (fibreBundle L a)
    (by rw [cls_fibreBundle]; exact phi_mem_picZero L a) (by rw [cls_fibreBundle]; exact hne)
    j q w hS hE φ hll u hu u' hu'
  exact hl (Or.inr ⟨a, hA a hne h2', u, hu⟩)

/-- **E1 (T5 (iii)): from an eigenvector of `N(l)` to a line bundle of `Pic⁰` in `K_l`.** -/
theorem exists_picZero_hom_of_eigen (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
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
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (b : Basis (Fin 2) ℂ (fibreAt x (lmE _ s))) (d : ℕ)
    (hN : IsLineMatrix f d
      (lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (l y₀ : ℂ) (v : fibreAt x (lmE _ s)) (hv : v ≠ 0)
    (hNv : Matrix.toLin b b ((lineMatrix φ q x hx U hxU hU hQ h h' b
      (endLin (R := Polynomial ℂ) _ (b₀ 1))).map (Polynomial.eval l)) v = y₀ • v) :
    ∃ (P : X.left.Modules) (_ : Stacks.Ample.IsInvertibleModule X.left P)
      (u : P ⟶ kernel (φ - l • q)), cls P ∈ Faltings.picZero ℂ X ∧ cls P ≠ 0 ∧ u ≠ 0 ∧
        u ≫ (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
          y₀ • 𝟙 (kernel (φ - l • q))) = 0 ∧
        ∀ p : Γ((Scheme.Modules.pullback x).obj P, ⊤),
          ((Scheme.Modules.pullback x).map (u ≫ kernel.ι (φ - l • q))).app ⊤ p ∈
            Submodule.span ℂ {v} := by
  have hy := sq_eq_eval_of_eigen b _ f hN.2.1 l y₀ v hv hNv
  obtain ⟨P, hP, u, hp, hu, huW, -⟩ := EigenFibreClass.exists_picZero_cokernel_fibreEnd
    hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ hQ h b₀ f h₀ hf l y₀ hy
  refine ⟨P, hP, u, hp, fun hc => ?_, hu, huW, fun p => ?_⟩
  · have hi : Stacks.Ample.IsInvertibleModule X.left (SheafOfModules.unit X.left.ringCatSheaf) :=
      Stacks.Ample.isInvertibleModule_unit X.left
    obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq
      (A := SheafOfModules.unit X.left.ringCatSheaf) (B := P)
      (by rw [KernelsDet.cls_unit, hc])
    have hinf := DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS t hg D K
      hKc hD h2 hdeg
    have h0 := AbelianPetri.Spectral.hom_unit_kernel_eq_zero hdim hamp n hn hh0 hNS t D K hKc s
      hD hs h2 hinf j q w hS hq φ hφ hdeg hg l (e.hom ≫ u)
    exact hu ((e.inv_hom_id_assoc u).symm.trans ((congrArg (e.inv ≫ ·) h0).trans comp_zero))
  · exact pullback_comp_ι_mem_span φ q x hx U hxU hU hQ h h' b _ l y₀ hN.2.2.2.1
      (hN.2.2.2.2.2.1 l) v hv hNv u huW p

/-- **E1, on a coset of `K(L)`.** The class `c = [P]` of `exists_picZero_hom_of_eigen`: a nonzero
class of `Pic⁰`, and for every point `a` with `φ_L(a) = c` a nonzero `u : P_a ⟶ K_l` killed by
`Y(l) - y₀` whose composite `P_a ⟶ K_l ⟶ E` has fibre at `x` in the line `ℂ v`. -/
theorem exists_class_of_eigen (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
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
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (b : Basis (Fin 2) ℂ (fibreAt x (lmE _ s))) (d : ℕ)
    (hN : IsLineMatrix f d
      (lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (l y₀ : ℂ) (v : fibreAt x (lmE _ s)) (hv : v ≠ 0)
    (hNv : Matrix.toLin b b ((lineMatrix φ q x hx U hxU hU hQ h h' b
      (endLin (R := Polynomial ℂ) _ (b₀ 1))).map (Polynomial.eval l)) v = y₀ • v) :
    ∃ c : Stacks.Picard.ofScheme X.left, c ∈ Faltings.picZero ℂ X ∧ c ≠ 0 ∧
      ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a = c →
        ∃ u : fibreBundle L a ⟶ kernel (φ - l • q), u ≠ 0 ∧
          u ≫ (fibreEnd hQ φ q h (endLin (R := Polynomial ℂ) _ (b₀ 1)) l -
            y₀ • 𝟙 (kernel (φ - l • q))) = 0 ∧
          ∀ p : Γ((Scheme.Modules.pullback x).obj (fibreBundle L a), ⊤),
            ((Scheme.Modules.pullback x).map (u ≫ kernel.ι (φ - l • q))).app ⊤ p ∈
              Submodule.span ℂ {v} := by
  obtain ⟨P, hP, u, hp, hne, hu, huW, hfib⟩ := exists_picZero_hom_of_eigen hdim hamp n hn hh0 hNS
    t D K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg hQ h h' x hx U hxU hU b₀ f h₀ hf b d hN l y₀ v
    hv hNv
  refine ⟨cls P, hp, hne, fun a ha => ?_⟩
  have := isInvertibleModule_fibreBundle L a
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq (A := fibreBundle L a) (B := P)
    (by rw [cls_fibreBundle, ha])
  refine ⟨e.hom ≫ u, fun h0 => hu ?_, by rw [Category.assoc, huW, comp_zero], fun p => ?_⟩
  · exact (e.inv_hom_id_assoc u).symm.trans ((congrArg (e.inv ≫ ·) h0).trans comp_zero)
  · have h1 : (Scheme.Modules.pullback x).map ((e.hom ≫ u) ≫ kernel.ι (φ - l • q)) =
        (Scheme.Modules.pullback x).map e.hom ≫
          (Scheme.Modules.pullback x).map (u ≫ kernel.ι (φ - l • q)) := by
      rw [Category.assoc, Functor.map_comp]
    rw [h1]
    exact hfib (((Scheme.Modules.pullback x).map e.hom).app ⊤ p)

/-- **E3: the count.** For a finite `A₂` containing every `a ∉ K(L)` with
`dim Hom(P_a, E) ≥ 2` and a finite `S₀ ⊂ ℂ`, there is a finite `B ⊂ ℂ` such that for every
direction `v = v₀ b₀ + v₁ b₁` of `E(x)` with `v₀ ≠ 0`, `v₁ / v₀ ∉ B` there are `d · |K(L)|`
points `a`, none in `K(L)` or `A₂`, each with an `l ∉ S₀`, `f(l) ≠ 0`, and a nonzero
`ψ : P_a ⟶ E` with `φ ψ = l q ψ` whose fibre at `x` has image in `ℂ v`. -/
theorem exists_points_of_direction (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ, c - m • cls L ∈ Faltings.picZero ℂ X)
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
    (x : Spec (.of ℂ) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) (U : X.left.Opens)
    (hxU : Set.range x.base ⊆ U)
    (hU : IsZero ((Scheme.Modules.pullback U.ι).obj (pushedLineBundle L t (K - D))))
    (b₀ : Module.Basis (Fin 2) (Polynomial ℂ) (End (kernel (pencilFamily φ q))))
    (f : Polynomial ℂ) (h₀ : b₀ 0 = 1) (hf : b₀ 1 * b₀ 1 = f • (1 : End _))
    (b : Basis (Fin 2) ℂ (fibreAt x (lmE _ s))) (d : ℕ)
    (hN : IsLineMatrix f d
      (lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1))))
    (A₂ : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hA₂ : A₂.Finite)
    (hA : ∀ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 →
      2 ≤ Module.finrank ℂ (fibreBundle L a ⟶ lmE _ s) → a ∈ A₂)
    (S₀ : Set ℂ) (hS₀ : S₀.Finite) :
    ∃ B : Finset ℂ, ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 / v 0 ∉ B →
      ∃ T : Finset (𝟙_ (Over (Spec (.of ℂ))) ⟶ X),
        T.card = d * (KL.kernelSet X L).ncard ∧ ∀ a ∈ T, KL.phi X L a ≠ 0 ∧ a ∉ A₂ ∧
          ∃ (l : ℂ) (ψ : fibreBundle L a ⟶ lmE _ s), l ∉ S₀ ∧ f.eval l ≠ 0 ∧ ψ ≠ 0 ∧
            ψ ≫ (φ - l • q) = 0 ∧
            ∀ p : Γ((Scheme.Modules.pullback x).obj (fibreBundle L a), ⊤),
              ((Scheme.Modules.pullback x).map ψ).app ⊤ p ∈
                Submodule.span ℂ {b.equivFun.symm v} := by
  classical
  have hf0 : f ≠ 0 := fun h0 => hN.1 (h0 ▸ ⟨0, (mul_zero 0).symm⟩)
  have hbad := finite_eigenBadSet hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ
    hdeg hg f hf0 A₂ hA₂
  have hfinK : (KL.kernelSet X L).Finite := openKLFinite X hdim L hamp n hn hh0 hNS
  obtain ⟨B, hB⟩ := exists_vector_roots _ f d hN.2.1 hN.1 hN.2.2.1 hN.2.2.2.2.2.2
    hN.2.2.2.2.2.1 (hbad.union hS₀).toFinset
  refine ⟨B, fun v hv0 hvB => ?_⟩
  obtain ⟨-, -, hcard, -, hSr⟩ := hB v hv0 hvB
  set N := lineMatrix φ q x hx U hxU hU hQ h h' b (endLin (R := Polynomial ℂ) _ (b₀ 1)) with hNdef
  set R := (pv N v).roots.toFinset with hR
  have hpv0 : pv N v ≠ 0 := fun h0 => by
    have h1 : R.card = 0 := by rw [hR, h0]; simp
    have := hN.2.2.2.2.1
    omega
  have hRroot : ∀ l ∈ R, (pv N v).eval l = 0 := fun l hl => by
    have := Multiset.mem_toFinset.1 hl
    exact (Polynomial.mem_roots hpv0).1 this
  have hRS : ∀ l ∈ R, l ∉ eigenBadSet L φ q f A₂ ∪ S₀ := fun l hl hc =>
    hSr l ((hbad.union hS₀).mem_toFinset.2 hc) (hRroot l hl)
  have hvne : b.equivFun.symm v ≠ 0 := fun h0 => by
    have h1 := congrArg b.equivFun h0
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    exact hv0 (congrFun h1 0)
  have key : ∀ l ∈ R, ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a ≠ 0 ∧
      ∀ a' : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KL.phi X L a' = KL.phi X L a →
        ∃ u : fibreBundle L a' ⟶ kernel (φ - l • q), u ≠ 0 ∧
          ∀ p : Γ((Scheme.Modules.pullback x).obj (fibreBundle L a'), ⊤),
            ((Scheme.Modules.pullback x).map (u ≫ kernel.ι (φ - l • q))).app ⊤ p ∈
              Submodule.span ℂ {b.equivFun.symm v} := by
    intro l hl
    obtain ⟨y₀, hy⟩ := exists_eigen_of_pv_root b N v hv0 l (hRroot l hl)
    obtain ⟨c, hc, hc0, hall⟩ := exists_class_of_eigen hdim hamp n hn hh0 hNS t D K hKc s hD hs
      h2 j q w hS φ hq hφ hdeg hg hQ h h' x hx U hxU hU b₀ f h₀ hf b d hN l y₀ _ hvne hy
    obtain ⟨a, ha⟩ := PicZeroFamily.exists_phi_eq_of_mem hdim L hamp hNS c hc
    refine ⟨a, by rw [ha]; exact hc0, fun a' ha' => ?_⟩
    obtain ⟨u, hu, -, hfib⟩ := hall a' (ha'.trans ha)
    exact ⟨u, hu, hfib⟩
  choose a ha0 ha using key
  have hinj : ∀ (l : ℂ) (hl : l ∈ R) (l' : ℂ) (hl' : l' ∈ R),
      KL.phi X L (a l hl) = KL.phi X L (a l' hl') → l = l' := by
    intro l hl l' hl' heq
    by_contra hll
    obtain ⟨u, hu, -⟩ := ha l hl (a l hl) rfl
    obtain ⟨u', hu', -⟩ := ha l' hl' (a l' hl') rfl
    exact phi_ne_of_inZ hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS φ hq hφ hdeg hg f
      A₂ hA hll (fun hc => hRS l hl (Or.inl hc)) ⟨u, hu⟩ ⟨u', hu'⟩ heq
  let g : {l // l ∈ R} × {k // k ∈ hfinK.toFinset} → (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :=
    fun z => a z.1.1 z.1.2 * z.2.1
  have hk : ∀ k : {k // k ∈ hfinK.toFinset}, KL.phi X L k.1 = 0 := fun k =>
    (KL.mem_kernelSet_iff X L k.1).1 (hfinK.mem_toFinset.1 k.2)
  have hginj : Function.Injective g := by
    rintro ⟨⟨l, hl⟩, k⟩ ⟨⟨l', hl'⟩, k'⟩ heq
    have h1 := congrArg (KL.phi X L) heq
    simp only [g, KL.phi_mul, hk, add_zero] at h1
    obtain rfl := hinj l hl l' hl' h1
    have h3 : k.1 = k'.1 := mul_left_cancel heq
    rw [Subtype.ext h3]
  refine ⟨Finset.univ.image g, ?_, fun a' ha' => ?_⟩
  · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe, hcard, Set.ncard_eq_toFinset_card _ hfinK]
  · obtain ⟨⟨⟨l, hl⟩, k⟩, -, rfl⟩ := Finset.mem_image.1 ha'
    have hphi : KL.phi X L (a l hl * k.1) = KL.phi X L (a l hl) := by
      rw [KL.phi_mul, hk, add_zero]
    obtain ⟨u, hu, hfib⟩ := ha l hl _ hphi
    have hlS := hRS l hl
    refine ⟨by rw [hphi]; exact ha0 l hl, fun hc => hlS (Or.inl (Or.inr ⟨_, hc, u, hu⟩)), l,
      u ≫ kernel.ι _, fun hc => hlS (Or.inr hc), fun hc => hlS (Or.inl (Or.inl hc)),
      fun h0 => hu ?_, by rw [Category.assoc, kernel.condition, comp_zero], hfib⟩
    rw [← cancel_mono (kernel.ι (φ - l • q)), h0, zero_comp]

end LM

end AbelianPetri.Spectral.Theta
