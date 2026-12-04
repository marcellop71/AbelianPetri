/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.SimpleBasePoints

/-!
# `Sard.ExistsSmoothPiece`, proved

Algebraic core (`exists_smooth_point_alg`): `R` of finite type over `ℂ`, `π : ℂ[x₁..x_m] → R`
whose `ℂ`-points have Zariski-dense image. Pigeonhole over the minimal primes gives a domain
`B₀ = R/P` still with dense image, so `π₀ : ℂ[x] → B₀` is injective; `Frac B₀` is formally smooth
over `Frac ℂ[x]` (char 0, perfect, essentially of finite type), hence over `ℂ[x]`; generic
smoothness on the ring level (`Algebra.IsSmoothAt.exists_notMem_smooth` at `⊥`) gives `r ≠ 0`
with `(B₀)_r` smooth over `ℂ[x]`; the Nullstellensatz gives a `ℂ`-point of `(B₀)_r`.
Scheme layer: a finite affine cover and the pigeonhole reduce to `W` affine.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri
namespace Sard

/-- **Nullstellensatz**: a nonzero finite-type `ℂ`-algebra has a `ℂ`-point. -/
theorem exists_algHom_complex (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [Nontrivial B] : Nonempty (B →ₐ[ℂ] ℂ) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℂ (B ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ M)
      (Ideal.Quotient.mkₐ_surjective ℂ M)
  have : Module.Finite ℂ (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ M)
  have : Algebra.IsIntegral ℂ (B ⧸ M) := Algebra.IsIntegral.of_finite ℂ _
  let e : ℂ ≃ₐ[ℂ] B ⧸ M :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ M)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M)⟩

/-- **Generic smoothness, ring level**: an injective finite-type map `ℂ[x] → B₀` into a domain is
smooth after inverting some `r ≠ 0`. -/
theorem exists_away_smooth {m : ℕ} (B₀ : Type) [CommRing B₀] [IsDomain B₀]
    [Algebra (MvPolynomial (Fin m) ℂ) B₀] [Algebra.FiniteType (MvPolynomial (Fin m) ℂ) B₀]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) B₀)) :
    ∃ r : B₀, r ≠ 0 ∧ Algebra.Smooth (MvPolynomial (Fin m) ℂ) (Localization.Away r) := by
  let A := MvPolynomial (Fin m) ℂ
  have : Algebra.FinitePresentation A B₀ :=
      Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : (⊥ : Ideal B₀).IsPrime := Ideal.isPrime_bot
  let F := FractionRing B₀
  let K := FractionRing A
  have : FaithfulSMul A F := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A B₀ F]
    exact (IsFractionRing.injective B₀ F).comp hinj
  let : Algebra K F := FractionRing.liftAlgebra A F
  have : IsScalarTower A K F := FractionRing.isScalarTower_liftAlgebra A F
  have : Algebra.FormallySmooth A K := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  have : Algebra.EssFiniteType B₀ F :=
      Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors B₀)
  have : Algebra.EssFiniteType A F := Algebra.EssFiniteType.comp A B₀ F
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp A K F
  have : Algebra.FormallySmooth K F := Algebra.FormallySmooth.of_perfectField
  have : Algebra.FormallySmooth A F := Algebra.FormallySmooth.comp A K F
  have hcompl : (⊥ : Ideal B₀).primeCompl = nonZeroDivisors B₀ := by
    ext x; simp [mem_nonZeroDivisors_iff_ne_zero]
  have : IsLocalization (⊥ : Ideal B₀).primeCompl F := by rw [hcompl]; infer_instance
  have : Algebra.IsSmoothAt A (⊥ : Ideal B₀) :=
    Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv (⊥ : Ideal B₀).primeCompl F
        (Localization.AtPrime (⊥ : Ideal B₀))).restrictScalars A)
  obtain ⟨r, hr, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth A (⊥ : Ideal B₀)
  exact ⟨r, hr, hsm⟩

/-- **Algebraic core of `ExistsSmoothPiece`.** -/
theorem exists_smooth_point_alg {m : ℕ} (R : Type) [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] (π : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R)
    (hd : ∀ Q : MvPolynomial (Fin m) ℂ,
      (∀ c, (∃ χ : R →ₐ[ℂ] ℂ, χ.comp π = MvPolynomial.aeval c) → MvPolynomial.eval c Q = 0) →
        Q = 0) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (ι : R →ₐ[ℂ] B) (_ : B →ₐ[ℂ] ℂ),
      ((ι.comp π : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin m) ℂ →+* B).Smooth := by
  classical
  let A := MvPolynomial (Fin m) ℂ
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  let : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  let S : minimalPrimes R → Set (Fin m → ℂ) := fun P =>
    {c | ∃ χ : R →ₐ[ℂ] ℂ, χ.comp π = MvPolynomial.aeval c ∧ (P : Ideal R) ≤ RingHom.ker χ}
  obtain ⟨⟨P, hP⟩, hPd⟩ := exists_dense_of_iUnion S fun Q hQ => hd Q fun c ⟨χ, hχ⟩ => by
    have : (RingHom.ker (χ : R →+* ℂ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥)
      (J := RingHom.ker (χ : R →+* ℂ)) bot_le
    exact hQ c (Set.mem_iUnion.2 ⟨⟨P, hP⟩, χ, hχ, hle⟩)
  have : P.IsPrime := hP.1.1
  let B₀ := R ⧸ P
  let π₀ : A →ₐ[ℂ] B₀ := (Ideal.Quotient.mkₐ ℂ P).comp π
  have hinj : Function.Injective π₀ := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    refine hPd Q fun c ⟨χ, hχ, hle⟩ => ?_
    have h1 : π Q ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 hQ
    have h2 : χ (π Q) = 0 := hle h1
    have h3 := AlgHom.congr_fun hχ Q
    rw [AlgHom.comp_apply, h2] at h3
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact h3.symm
  let : Algebra A B₀ := π₀.toRingHom.toAlgebra
  have : IsScalarTower ℂ A B₀ := IsScalarTower.of_algebraMap_eq fun a => (π₀.commutes a).symm
  have : Algebra.FiniteType ℂ B₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P)
      (Ideal.Quotient.mkₐ_surjective ℂ P)
  have : Algebra.FiniteType A B₀ := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A B₀
  obtain ⟨r, hr0, hsm⟩ := exists_away_smooth (m := m) B₀ hinj
  let B := Localization.Away r
  have : Nontrivial B := by
    have := IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hr0)
    exact this.nontrivial
  have : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply ℂ B₀ B, IsScalarTower.algebraMap_apply A B₀ B,
      ← IsScalarTower.algebraMap_apply ℂ A B₀]
  have : Algebra.FiniteType ℂ A := inferInstance
  have : Algebra.FiniteType ℂ B :=
    haveI := hsm.finitePresentation
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨χ⟩ := exists_algHom_complex B
  let ι : R →ₐ[ℂ] B := (IsScalarTower.toAlgHom ℂ B₀ B).comp (Ideal.Quotient.mkₐ ℂ P)
  refine ⟨B, inferInstance, inferInstance, ι, χ, ?_⟩
  have heq : ((ι.comp π : A →ₐ[ℂ] B) : A →+* B) = algebraMap A B := by
    refine RingHom.ext fun Q => ?_
    simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, ι, IsScalarTower.coe_toAlgHom']
    rw [IsScalarTower.algebraMap_apply A B₀ B]
    rfl
  rw [heq, RingHom.smooth_algebraMap]
  exact hsm

set_option maxHeartbeats 800000 in
-- the elaboration of this proof is long
set_option synthInstance.maxHeartbeats 200000 in
/-- **`ExistsSmoothPiece` for an affine source.** -/
theorem exists_smooth_piece_affine {m : ℕ} (R : CommRingCat.{0}) (s : Spec R ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType s] (p : Spec R ⟶ affSp m) (hp : p ≫ affStr m = s)
    (hd : PointsDense s p) :
    ∃ (V : Scheme.{0}) (ι : V ⟶ Spec R) (c : Fin m → ℂ) (v : Spec (.of ℂ) ⟶ V)
      (_ : LocallyOfFinitePresentation (ι ≫ p)),
      v ≫ ι ≫ s = 𝟙 _ ∧ v ≫ ι ≫ p = evalPt c ∧ ∀ x, v x ∈ (ι ≫ p).smoothLocus := by
  let σ := Spec.preimage s
  let π := Spec.preimage p
  have hσ : Spec.map σ = s := Spec.map_preimage s
  have hπ : Spec.map π = p := Spec.map_preimage p
  have hσπ : σ = CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin m) ℂ)) ≫ π := by
    apply Spec.map_injective
    rw [Spec.map_comp, hπ, hσ, hp]
  let : Algebra ℂ R := σ.hom.toAlgebra
  have : Algebra.FiniteType ℂ R := by
    have h : LocallyOfFiniteType (Spec.map σ) := by rw [hσ]; infer_instance
    exact HasRingHomProperty.Spec_iff.1 h
  have hσa : ∀ a : ℂ, π.hom (algebraMap ℂ (MvPolynomial (Fin m) ℂ) a) = algebraMap ℂ R a := by
    intro a
    change π.hom _ = σ.hom a
    rw [hσπ]
    rfl
  let πa : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R := { π.hom with commutes' := hσa }
  obtain ⟨B, _, _, ι, χ, hsm⟩ := exists_smooth_point_alg R πa
      fun Q hQ => hd Q fun c ⟨w, hw1, hw2⟩ => by
    let χw := Spec.preimage w
    have hχw : Spec.map χw = w := Spec.map_preimage w
    have h1 : σ ≫ χw = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hχw, hσ, hw1, Spec.map_id]
    have h2 : π ≫ χw = CommRingCat.ofHom (MvPolynomial.eval c) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hχw, hπ, hw2]
    have hcomm : ∀ a : ℂ, χw.hom (algebraMap ℂ R a) = algebraMap ℂ ℂ a := by
      intro a
      rw [Algebra.algebraMap_self, RingHom.id_apply]
      change χw.hom (σ.hom a) = a
      exact congrArg (fun f => f.hom a) h1
    let χa : R →ₐ[ℂ] ℂ := { χw.hom with commutes' := hcomm }
    refine hQ c ⟨χa, AlgHom.ext fun Q => ?_⟩
    have := congrArg (fun f => f.hom Q) h2
    exact this.trans (DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval c) Q).symm
  let ιR : R ⟶ CommRingCat.of B := CommRingCat.ofHom (ι : R →+* B)
  let ιs : Spec (.of B) ⟶ Spec R := Spec.map ιR
  let v : Spec (.of ℂ) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (χ : B →+* ℂ))
  let c : Fin m → ℂ := fun i => χ (ι (πa (MvPolynomial.X i)))
  have hcomp : ιs ≫ p = Spec.map (CommRingCat.ofHom
      ((ι.comp πa : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin m) ℂ →+* B)) := by
    rw [← hπ, ← Spec.map_comp]
    rfl
  have hSm : Smooth (ιs ≫ p) := by
    rw [hcomp]
    exact HasRingHomProperty.Spec_iff.2 hsm
  have hLF : LocallyOfFinitePresentation (ιs ≫ p) := by
    rw [hcomp]
    exact HasRingHomProperty.Spec_iff.2 (@Algebra.Smooth.finitePresentation _ _ _ _ _ hsm)
  refine ⟨Spec (.of B), ιs, c, v, hLF, ?_, ?_, ?_⟩
  · rw [← hσ, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    change χ (ι (algebraMap ℂ R a)) = a
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  · rw [← Category.assoc, ← hπ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change χ (ι (π.hom (MvPolynomial.C r))) = MvPolynomial.eval c (MvPolynomial.C r)
      rw [MvPolynomial.eval_C]
      have : π.hom (MvPolynomial.C r) = algebraMap ℂ R r := hσa r
      rw [this, AlgHom.commutes, AlgHom.commutes]
      rfl
    · change χ (ι (π.hom (MvPolynomial.X i))) = MvPolynomial.eval c (MvPolynomial.X i)
      rw [MvPolynomial.eval_X]
      rfl
  · intro x
    rw [(ιs ≫ p).smoothLocus_eq_top]
    trivial

set_option synthInstance.maxHeartbeats 200000 in
-- instance search for this declaration exceeds the default budget
/-- **`ExistsSmoothPiece`, proved.** -/
theorem existsSmoothPiece : ExistsSmoothPiece := by
  intro m W s _ _ p hp hd
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : W.affineOpens => ((U : W.Opens) : Set W)) (fun U => (U : W.Opens).2) (by
      intro x _
      obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
        W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩)
  let S : t → Set (Fin m → ℂ) := fun U =>
    {c | ∃ w : Spec (.of ℂ) ⟶ Spec Γ(W, (U.1 : W.Opens)),
      w ≫ (IsAffineOpen.fromSpec (U := (U.1 : W.Opens)) U.1.2) ≫ s = 𝟙 _ ∧
      w ≫ (IsAffineOpen.fromSpec (U := (U.1 : W.Opens)) U.1.2) ≫ p = evalPt c}
  obtain ⟨U, hU⟩ := exists_dense_of_iUnion S fun Q hQ => hd Q fun c ⟨w, hw1, hw2⟩ => by
    let x0 : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
    obtain ⟨U, hUt, hxU⟩ : ∃ U ∈ t, w x0 ∈ ((U : W.Opens) : Set W) := by
      simpa using ht (Set.mem_univ (w x0))
    have hUa : IsAffineOpen (U : W.Opens) := U.2
    have : IsOpenImmersion hUa.fromSpec := inferInstance
    have hr : Set.range w ⊆ Set.range hUa.fromSpec := by
      rw [hUa.range_fromSpec]
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y x0]
    refine hQ c (Set.mem_iUnion.2 ⟨⟨U, hUt⟩, IsOpenImmersion.lift hUa.fromSpec w hr, ?_, ?_⟩)
    · change IsOpenImmersion.lift hUa.fromSpec w hr ≫ hUa.fromSpec ≫ s = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac, hw1]
    · change IsOpenImmersion.lift hUa.fromSpec w hr ≫ hUa.fromSpec ≫ p = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac, hw2]
  have hUa : IsAffineOpen (U.1 : W.Opens) := U.1.2
  have : IsOpenImmersion hUa.fromSpec := inferInstance
  have : LocallyOfFiniteType hUa.fromSpec := inferInstance
  have : LocallyOfFiniteType (hUa.fromSpec ≫ s) := inferInstance
  obtain ⟨V, ι, c, v, _, h1, h2, h3⟩ := exists_smooth_piece_affine Γ(W, (U.1 : W.Opens))
    (hUa.fromSpec ≫ s) (hUa.fromSpec ≫ p) (by rw [Category.assoc, hp]) hU
  have : LocallyOfFinitePresentation ((ι ≫ hUa.fromSpec) ≫ p) := by
    rw [Category.assoc]; infer_instance
  refine ⟨V, ι ≫ hUa.fromSpec, c, v, inferInstance, by simpa using h1, by simpa using h2,
    fun x => ?_⟩
  have := h3 x
  rw [Scheme.Hom.mem_smoothLocus] at this ⊢
  rwa [Category.assoc]


/-! ## `TrivialExtends` from two concrete facts -/

section Trivial

open InfBN Stacks.Zeta

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules)

/-- `h⁰(C, 𝒪_C(D))` computed by the chosen representative `lineBundle L t D`. -/
def LineBundleH0 : Prop :=
  ∀ (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
    Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t) (lineBundle L t D) 0) =
      h0 (curveOf X L t) D

/-- **Flat base change for `H⁰` along `Spec ℂ[ε] → Spec ℂ`**, transported along an isomorphism:
`H⁰(C × Spec ℂ[ε], pr₁^* F) = H⁰(C, F) ⊗ ℂ[ε]` has twice the dimension. -/
def TrivialH0 : Prop :=
  ∀ {C : Scheme.{0}} (fC : C ⟶ Spec (.of ℂ)) [IsProper fC] (F : C.Modules)
    [Stacks.Ample.IsInvertibleModule C F] {Z : Scheme.{0}} (e : Z ≅ pullback fC dualStructure)
    (f : Z ⟶ Spec (.of ℂ)), f = e.hom ≫ pullback.snd fC dualStructure ≫ dualStructure →
    Module.finrank ℂ (cohomologyOverField ℂ f
      ((Scheme.Modules.pullback (e.hom ≫ pullback.fst fC dualStructure)).obj F) 0) =
      2 * Module.finrank ℂ (cohomologyOverField ℂ fC F 0)

variable {X L}

/-- **`TrivialExtends` from `LineBundleH0` and `TrivialH0`**: `A_ε = q^* A` for
`q : Z ≅ C × Spec ℂ[ε] → C`; invertible (Stacks 0B8L); `j^* A_ε ≅ (j ≫ q)^* A = A`. -/
theorem trivialExtends_of (hL : LineBundleH0 X L) (hT : TrivialH0) : TrivialExtends X L := by
  intro t _ _ _ _ v hv D
  obtain ⟨e, he1, he2⟩ := hv
  have hA : Stacks.Ample.IsInvertibleModule _ (lineBundle L t D) :=
    (Stacks.Picard.picardRepresentative _
        (divisorClass (curveOf X L t) D)).property.toAlgebraicGeometry
  let q := e.hom ≫ pullback.fst (curveOf X L t) dualStructure
  have hjq : v.j ≫ q = 𝟙 _ := he2
  refine ⟨(Scheme.Modules.pullback q).obj (lineBundle L t D),
    Stacks.InvertiblePullback.isInvertibleModule_pullback q _, ⟨?_⟩, ?_⟩
  · exact (Scheme.Modules.pullbackComp v.j q).app _ ≪≫
      eqToIso (by rw [hjq]; rfl) ≪≫ (Scheme.Modules.pullbackId _).app _
  · rw [hT (curveOf X L t) (lineBundle L t D) e _ ?_, hL t D]
    rw [pullback.condition, ← Category.assoc, ← he1, Category.assoc]

end Trivial

/-! ## `ExistsBNFamily` split by strata -/

section Strata

open InfBN Stacks.Zeta

variable (X : Over (Spec (.of ℂ))) (L : X.left.Modules) (n : ℕ)

/-- `C_t` fails with a line bundle of `h⁰ = r + 1` and degree `d`. -/
def FailsWith (r d : ℕ) (t : Γ(L, ⊤)) : Prop :=
  IsSmoothCurveOfGenus X L t (n + 1) ∧
    ∃ (_ : IsProper (curveOf X L t)) (_ : Smooth (curveOf X L t)) (_ : IsCurve ℂ (curveOf X L t))
      (_ : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme)
      (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ),
      IsCanonicalDivisor (curveOf X L t) K ∧ IsBasePointFree (curveOf X L t) D ∧
      h0 (curveOf X L t) D = r + 1 ∧ divDeg D = d ∧
      ¬ Function.Injective (petriMap (curveOf X L t) D K)

/-- **One Brill–Noether stratum** `(r, d)`: the reduced locus of `W^r_d` over `|L|` with
`h⁰ = r + 1` exactly, base-point free, Petri failing. Same `realize` clause as `BNFamily`. -/
structure BNPiece (b : Fin n → Γ(L, ⊤)) (r d : ℕ) where
  W : Scheme.{0}
  s : W ⟶ Spec (.of ℂ)
  ft : LocallyOfFiniteType s
  qc : QuasiCompact s
  p : W ⟶ affSp n
  hover : p ≫ affStr n = s
  cover : ∀ c, FailsWith X L n r d (comb X L b c) →
    ∃ w : Spec (.of ℂ) ⟶ W, w ≫ s = 𝟙 _ ∧ w ≫ p = evalPt c
  realize : ∀ (c : Fin n → ℂ) (w : Spec (.of ℂ) ⟶ W), w ≫ s = 𝟙 _ → w ≫ p = evalPt c →
    LiftsAt p w → SardConclusionAt X L n (fun _ v => IsLinearDeformation v) (comb X L b c)

/-- Every stratum `1 ≤ r`, `d < n` has a Brill–Noether piece. -/
def ExistsBNPieces : Prop :=
  ∀ b : Fin n → Γ(L, ⊤), IsCoordBasis X L b → ∀ r d : ℕ, 1 ≤ r → d < n →
    Nonempty (BNPiece X L n b r d)

/-- **Degree bound** on a smooth projective curve: `h⁰(D) ≥ 1 ⇒ h⁰(D) ≤ deg D + 1`. -/
def DegreeBound : Prop :=
  ∀ {C : Scheme.{0}} (f : C ⟶ Spec (.of ℂ)) [IsProper f] [Smooth f] [IsCurve ℂ f]
    [IsLocallyNoetherian C] (D : ClosedPoint C →₀ ℤ), 1 ≤ h0 f D → (h0 f D : ℤ) ≤ divDeg D + 1

variable {X L n}

/-- A failing curve fails in a stratum `1 ≤ r`, `r ≤ d < n`. -/
theorem failsWith_of_failsAt (hdeg : DegreeBound) {t : Γ(L, ⊤)} (h : FailsAt X L n t) :
    ∃ r d : ℕ, 1 ≤ r ∧ r ≤ d ∧ d < n ∧ FailsWith X L n r d t := by
  obtain ⟨hs, hnb⟩ := h
  unfold BaseCaseAt at hnb
  push Not at hnb
  obtain ⟨i1, i2, i3, i4, D, K, hK, hD, h2, hlt, hni⟩ := hnb
  have hb := hdeg (curveOf X L t) D (by omega)
  refine ⟨h0 (curveOf X L t) D - 1, (divDeg D).toNat, by omega, by omega, by omega,
    hs, i1, i2, i3, i4, D, K, hK, hD, by omega, by omega, hni⟩

/-- **`SardLinear` from the strata** (pigeonhole over the finitely many `(r, d)`, then abstract
Sard on one stratum). -/
theorem sardLinear_of_pieces (hdeg : DegreeBound) (hP : ExistsBNPieces X L n) (hS : SardLift) :
    SardLinear X L n := by
  intro b hb hd
  let S : Fin n × Fin n → Set (Fin n → ℂ) := fun i =>
    {c | FailsWith X L n (i.1 + 1) i.2 (comb X L b c)}
  obtain ⟨i, hi⟩ := exists_dense_of_iUnion S fun Q hQ => hd Q fun c hc => by
    obtain ⟨r, d, hr, hrd, hdn, hw⟩ := failsWith_of_failsAt hdeg hc
    refine hQ c (Set.mem_iUnion.2 ⟨(⟨r - 1, by omega⟩, ⟨d, hdn⟩), ?_⟩)
    change FailsWith X L n (r - 1 + 1) d _
    rwa [Nat.sub_add_cancel hr]
  obtain ⟨F⟩ := hP b hb (i.1 + 1) i.2 (by omega) i.2.isLt
  have := F.ft
  have := F.qc
  obtain ⟨c, w, hws, hwp, hl⟩ := hS n F.W F.s F.p F.hover fun Q hQ =>
    hi Q fun c hc => hQ c (F.cover c hc)
  exact ⟨_, F.realize c w hws hwp hl⟩

/-- **Corollario 1.9, round 2**: from generic smoothness, the degree bound, the Brill–Noether
strata, the two facts behind `TrivialExtends`, and Proposizione 1.8 with spanning.
`ExistsSmoothPiece` and `LiftAtSmoothPoint` are proved. -/
theorem corollary19_of_round2 [IsIntegral X.left] [IsProper X.hom]
    (hsm : SmoothGenerically X L n) (hdeg : DegreeBound) (hP : ExistsBNPieces X L n)
    (hL : LineBundleH0 X L) (hT : TrivialH0) (hp : Pareschi18NormalSpan X L n) :
    Corollary19 X L n :=
  corollary19_of_normalSpan hsm
    (sardLinear_of_pieces hdeg hP (sardLift_of existsSmoothPiece liftAtSmoothPoint))
    (trivialExtends_of hL hT) hp

end Strata

end Sard
end AbelianPetri

namespace AbelianPetri

/-- The named statements left about `(X, L, n)`, the Sard step by strata. -/
def SurfaceBackground59 (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] (n : ℕ) : Prop :=
  CanSeq.CokernelClassInv X L ∧ BaseLocus X L n ∧ Sard.ExistsBNPieces X L n ∧
    Sard.LineBundleH0 X L ∧ Sard.Pareschi18NormalSpan X L n

/-- **The thesis's theorem from 7 named statements**: generic smoothness proved, the Sard step
split by strata `(r, d)`, trivial deformations reduced to flat base change for `H⁰`. -/
theorem mainTheorem_of_59 (hdeg : Sard.DegreeBound) (hT : Sard.TrivialH0)
    (hX : ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
      topologicalKrullDim X.left = 2 →
      ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
      Scheme.Modules.IsAmple X.left L →
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
      (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X) →
      SurfaceBackground59 X L n) :
    MainTheorem :=
  mainTheorem_of_50 fun X _ _ hdim L _ hamp n hn hh0 hNS => by
    obtain ⟨hc, ⟨h3, h2⟩, hP, hL, hp⟩ := hX X hdim L hamp n hn hh0 hNS
    exact ⟨chiEndFormula X hdim L hamp n hn hh0 hNS,
      CanSeq.cokernelOnCurve_of_class X hdim L (CanSeq.cokernelClass_of_inv X hdim L hc),
      infinitesimalCriterion_of_corollary19 (Sard.corollary19_of_round2
        (smoothGenerically_of_bertiniInput X hdim L hamp n hn hh0
          (bertiniInput_of X hdim L hamp n hh0 h3 h2)) hdeg hP hL hT hp)⟩

end AbelianPetri
