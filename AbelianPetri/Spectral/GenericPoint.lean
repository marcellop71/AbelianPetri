/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.GaloisModel
import AbelianPetri.DegreeFibre
import AbelianPetri.DegreeGMinusOne
import StacksFrontier.AlgebraicGeometry.Scheme.AffineProductSections
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

/-!
# A generic point with two rational coordinates

Row N24 of the plan. `X` an integral group object over `ℂ`, of finite type and of dimension
`2`, `L` an invertible sheaf, `b` finitely many global sections of `L`.

## What is proved

* `GaloisCoords X L b`: a structure extending `GaloisData X L b` (`GaloisData.lean`, unchanged)
  by two functions `u 0`, `u 1` on the `ℂ`-points of `X` with
  - `u_act`: `u i (σ • a) = σ (u i a)` for every `σ ∈ Aut(ℂ/k₁)` and EVERY point `a` (the
    equivariant form; `u i` is extended by zero outside its domain, which is stable under the
    action, so no domain hypothesis is needed);
  - `generic`: for a proper closed subset `Z` of `X` and countably many nonzero polynomials
    `Q m` in two variables there is a `ℂ`-point `a ∉ Z` with `Q m (u 0 a, u 1 a) ≠ 0` for all `m`.
* `exists_galoisCoords_ge`, `exists_galoisCoords`: such data exist, with `k₁` countable,
  algebraically closed and containing a prescribed countable subfield. No hypothesis is left
  besides `topologicalKrullDim X.left = 2`.
* Consequences, in the form the count uses:
  - `GaloisCoords.exists_generic`: for a countable subfield `F` of `ℂ` there is `a ∉ Z` with
    `u 0 a`, `u 1 a` algebraically independent over `F` (and outside the `Q m`);
  - `GaloisCoords.u_eq_of_mem_stab`: `σ • a = a → σ (u i a) = u i a`;
  - `GaloisCoords.isAlgebraic_u`, `isAlgebraic_u_of_le`: if the conjugates of `a` under
    `Aut(ℂ/κ)`, `κ ⊇ k₁`, lie in a finite set, then `u i a` is algebraic over `κ`;
  - `GaloisCoords.restrict`: the same coordinates over a larger field.

## How

`exists_galoisData_model` repeats the proof of `exists_galoisData_ge` and keeps the cartesian
square `X = X₀ ×_{k₁} ℂ` (`p : X ⟶ X₀`) of which `Θ σ` is the twist, so `Θ σ ≫ p = p`. No
enlargement of the diagram is needed: for an affine open `U₀` of `X₀` and `g` a function on
`U₀`, the value of `g` at `a ≫ p` (`Coords.valueAt`) is equivariant because
`(σ • a) ≫ p = Spec σ ≫ (a ≫ p)` (`Coords.valueAt_specRing`). The open `p⁻¹ U₀` is affine and
its functions are generated over `ℂ` by those of `U₀` (`Coords.adjoin_range_appLE`, from the
pushout of rings of sections), so a transcendence basis of them, which has two elements
(`Coords.trdeg_eq_two`), can be taken among the functions of `U₀` (`Coords.exists_chart`). For
the generic point (`Coords.exists_point`): on an affine open `W ⊆ p⁻¹ U₀ ∖ Z` the two functions
are a transcendence basis, and generic lying over (`DegreeFibre.exists_forall_maximal_comap_eq`)
with `DegreeGMinusOne.exists_eval_ne_zero_of_countable` gives a maximal ideal with generic
coordinates (`Coords.exists_algHom_eval`).

## What is not proved

* Nothing says that `u 0`, `u 1` are regular at a given point, nor that they separate points;
  only the two fields of the structure are available. In particular "`a` does not lie on a
  curve defined over `F`" is not derived from the independence of the coordinates: a closed
  subset to avoid has to be given as `Z`.
* `Z` is one closed subset (a finite union is closed); a countable family of closed subsets is
  not treated.
* The invariance of further sheaves and loci (the `C_j(N)` of the plan, row N25) is not here.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral

namespace Coords

section Algebra

open MvPolynomial

/-- **A point of a finitely generated domain with generic coordinates.** If `f` is a
transcendence basis of the finitely generated `ℂ`-domain `A`, then outside any countable family
of hypersurfaces of `ℂⁿ` there is a `ℂ`-point of `A` with coordinates `f`. -/
theorem exists_algHom_eval {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {n : ℕ} (f : Fin n → A) (hf : IsTranscendenceBasis ℂ f)
    (Q : ℕ → MvPolynomial (Fin n) ℂ) (hQ : ∀ i, Q i ≠ 0) :
    ∃ φ : A →ₐ[ℂ] ℂ, ∀ i, MvPolynomial.eval (fun j => φ (f j)) (Q i) ≠ 0 := by
  let B := MvPolynomial (Fin n) ℂ
  let _ : Algebra B A := (aeval f).toAlgebra
  have hsc : IsScalarTower ℂ B A := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ A c = aeval f (C c)
    rw [aeval_C]
  have hft : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ B A
  have hinj : Function.Injective (algebraMap B A) := hf.1
  have halg : Algebra.IsAlgebraic B A := by
    have h1 := hf.isAlgebraic
    refine ⟨fun a => ?_⟩
    obtain ⟨p, hp0, hp⟩ := h1.isAlgebraic a
    let g : B →+* Algebra.adjoin ℂ (Set.range f) :=
      ((aeval f : B →ₐ[ℂ] A).codRestrict _ fun q => by
        rw [← aeval_range]; exact ⟨q, rfl⟩).toRingHom
    have hg : Function.Surjective g := fun ⟨z, hz⟩ => by
      rw [← aeval_range] at hz
      obtain ⟨q, rfl⟩ := hz
      exact ⟨q, rfl⟩
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective g hg p
    refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hp
    exact hp
  obtain ⟨b, hb0, hb⟩ :=
    AbelianPetri.DegreeFibre.exists_forall_maximal_comap_eq (B := B) (A := A) hinj
  obtain ⟨c, hc⟩ := AbelianPetri.DegreeGMinusOne.exists_eval_ne_zero_of_countable n
    (fun i => Nat.casesOn i b fun i => Q i) (fun i => by cases i <;> simp [hb0, hQ])
  let ev : B →+* ℂ := eval c
  have hsurj : Function.Surjective ev := fun z => ⟨C z, eval_C z⟩
  have hmax : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  obtain ⟨M, hM, hMc⟩ := hb _ hmax (fun h => hc 0 h)
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have hfin : Module.Finite ℂ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ M)
  have hbij : Function.Bijective (algebraMap ℂ (A ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : ℂ ≃ₐ[ℂ] (A ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ M)) hbij
  let φ : A →ₐ[ℂ] ℂ := (e.symm : (A ⧸ M) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ M)
  have hφ : ∀ j, φ (f j) = c j := fun j => by
    have h1 : (MvPolynomial.X j - C (c j) : B) ∈ RingHom.ker ev := by
      rw [RingHom.mem_ker]
      change eval c (MvPolynomial.X j - C (c j)) = 0
      rw [map_sub, eval_X, eval_C, sub_self]
    rw [← hMc, Ideal.mem_comap] at h1
    have h2 : algebraMap B A (MvPolynomial.X j - C (c j)) = f j - algebraMap ℂ A (c j) := by
      change aeval f (MvPolynomial.X j - C (c j)) = _
      simp
    rw [h2, ← Ideal.Quotient.eq] at h1
    change e.symm (Ideal.Quotient.mk M (f j)) = c j
    rw [h1, AlgEquiv.symm_apply_eq]
    rfl
  refine ⟨φ, fun i => ?_⟩
  simp only [hφ]
  exact hc (i + 1)

end Algebra

section Sections

variable (X : Over (Spec (.of ℂ)))

/-- The constant functions on an open of `X`. -/
noncomputable def constOn (W : X.left.Opens) : ℂ →+* Γ(X.left, W) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.hom.appLE ⊤ W fun _ _ => trivial).hom

/-- The functions on an open of `X` as a `ℂ`-algebra. -/
noncomputable abbrev secAlg (W : X.left.Opens) : Algebra ℂ Γ(X.left, W) :=
  (constOn X W).toAlgebra

attribute [local instance] secAlg

theorem finiteType [LocallyOfFiniteType X.hom] {W : X.left.Opens} (hW : IsAffineOpen W) :
    Algebra.FiniteType ℂ Γ(X.left, W) := by
  have h1 : (constOn X W).FiniteType :=
    (X.hom.finiteType_appLE (isAffineOpen_top _) hW fun _ _ => trivial).comp
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)
  exact h1

theorem trdeg_eq_two [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (hdim : topologicalKrullDim X.left = 2) {W : X.left.Opens} (hW : IsAffineOpen W)
    [Nonempty W] : Algebra.trdeg ℂ Γ(X.left, W) = 2 := by
  have hft := finiteType X hW
  have h1 : ringKrullDim Γ(X.left, W) = 2 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← hdim,
      AlgebraicGeometry.topologicalKrullDim_eq_of_isOpen ℂ X.left X.hom (W : Set X.left) W.2
        (by obtain ⟨x⟩ := ‹Nonempty W›; exact ⟨x.1, x.2⟩)]
    exact (IsHomeomorph.topologicalKrullDim_eq _ hW.isoSpec.hom.homeomorph.isHomeomorph).symm
  let K := FractionRing Γ(X.left, W)
  have h2 := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0, 0, 0, 0} ℂ
    Γ(X.left, W) K).1
  rw [h1] at h2
  have h3 : Algebra.trdeg ℂ K = 2 := by
    have h : ((2 : ℕ∞) : WithBot ℕ∞) = (Cardinal.toENat (Algebra.trdeg ℂ K) : WithBot ℕ∞) := h2
    exact Cardinal.toENat_eq_ofNat.1 (WithBot.coe_inj.1 h).symm
  have h4 : Algebra.trdeg Γ(X.left, W) K = 0 :=
    trdeg_eq_zero_iff.2 (IsLocalization.isAlgebraic _ (nonZeroDivisors _))
  have h5 := trdeg_add_eq (R := ℂ) (S := Γ(X.left, W)) (A := K)
  rw [h4, add_zero, h3] at h5
  exact h5

variable {X}

theorem adjoin_range_appLE {k₀ : Subfield ℂ} {X₀ : Scheme.{0}} {p : X.left ⟶ X₀}
    {s₀ : X₀ ⟶ Spec (.of k₀)}
    (hpb : IsPullback p X.hom s₀ (Spec.map (CommRingCat.ofHom k₀.subtype))) {U₀ : X₀.Opens}
    (hU₀ : IsAffineOpen U₀) :
    Algebra.adjoin ℂ (Set.range (p.appLE U₀ (Stacks.AffineProduct.prodOpen p X.hom U₀ ⊤)
      (Stacks.AffineProduct.prodOpen_le_fst p X.hom U₀ ⊤))) = ⊤ := by
  let V := Stacks.AffineProduct.prodOpen p X.hom U₀ ⊤
  have hpo := Stacks.AffineProduct.isPushout_prodOpen p X.hom hpb hU₀ (isAffineOpen_top _)
  let ψ := p.appLE U₀ V (Stacks.AffineProduct.prodOpen_le_fst p X.hom U₀ ⊤)
  let S : Subalgebra ℂ Γ(X.left, V) := Algebra.adjoin ℂ (Set.range ψ)
  let a : Γ(X₀, U₀) ⟶ CommRingCat.of S :=
    CommRingCat.ofHom (ψ.hom.codRestrict S.toSubring fun x => Algebra.subset_adjoin ⟨x, rfl⟩)
  let χ := X.hom.appLE ⊤ V (Stacks.AffineProduct.prodOpen_le_snd p X.hom U₀ ⊤)
  let b : Γ(Spec (.of ℂ), ⊤) ⟶ CommRingCat.of S :=
    (Scheme.ΓSpecIso (.of ℂ)).hom ≫ CommRingCat.ofHom (algebraMap ℂ S)
  let incl : CommRingCat.of S ⟶ Γ(X.left, V) := CommRingCat.ofHom S.toSubring.subtype
  have hb : b ≫ incl = χ := by
    rw [Category.assoc]
    exact (Iso.eq_inv_comp _).1 rfl
  have hab : s₀.appLE ⊤ U₀ (by simp) ≫ a =
      (Spec.map (CommRingCat.ofHom k₀.subtype)).appLE ⊤ ⊤ (by simp) ≫ b := by
    ext x
    exact congrArg (fun k => k.hom x) (hpo.w.trans (congrArg _ hb.symm))
  have hd : hpo.desc a b hab ≫ incl = 𝟙 _ := by
    apply hpo.hom_ext
    · rw [IsPushout.inl_desc_assoc, Category.comp_id]; rfl
    · rw [IsPushout.inr_desc_assoc, Category.comp_id]; exact hb
  rw [eq_top_iff]
  intro z _
  have := congrArg (fun k => k.hom z) hd
  change ((hpo.desc a b hab).hom z : Γ(X.left, V)) = z at this
  rw [← this]
  exact ((hpo.desc a b hab).hom z).2

end Sections

section Eval

/-- The point of `Spec ℂ`. -/
noncomputable abbrev pt : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ

theorem top_le {Y : Scheme.{0}} (q : Spec (.of ℂ) ⟶ Y) {U : Y.Opens} (h : q pt ∈ U) :
    (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ U := fun x _ => by
  have hx : x = pt := @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance _ _
  change q x ∈ U
  rw [hx]
  exact h

/-- The value at a `ℂ`-point of a function defined near it. -/
noncomputable def evalAt {Y : Scheme.{0}} (q : Spec (.of ℂ) ⟶ Y) (U : Y.Opens) (h : q pt ∈ U) :
    Γ(Y, U) →+* ℂ :=
  (q.appLE U ⊤ (top_le q h) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

theorem evalAt_comp {Y Z : Scheme.{0}} (q : Spec (.of ℂ) ⟶ Y) (r : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (e : V ≤ r ⁻¹ᵁ U) (h : q pt ∈ V) (s : Γ(Z, U)) :
    evalAt (q ≫ r) U (e h) s = evalAt q V h (r.appLE U V e s) := by
  have := Scheme.Hom.appLE_comp_appLE q r U V ⊤ e (top_le q h)
  exact congrArg (fun k => (k ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom s) this.symm

theorem evalAt_specRing {Y : Scheme.{0}} (q : Spec (.of ℂ) ⟶ Y) (σ : ℂ →+* ℂ) (U : Y.Opens)
    (h : q pt ∈ U) (h' : (specRing σ ≫ q) pt ∈ U) (s : Γ(Y, U)) :
    evalAt (specRing σ ≫ q) U h' s = σ (evalAt q U h s) := by
  have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ)
  have h3 : (specRing σ ≫ q).appLE U ⊤ (top_le _ h') ≫ (Scheme.ΓSpecIso (.of ℂ)).hom =
      (q.appLE U ⊤ (top_le q h) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) ≫ CommRingCat.ofHom σ := by
    rw [Category.assoc, ← h2, ← Category.assoc]
    congr 1
  exact congrArg (fun k => k.hom s) h3

theorem evalAt_fromSpec {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W)
    (φ : Γ(Y, W) →+* ℂ) (h : (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec) pt ∈ W) :
    evalAt (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec) W h = φ := by
  let q := Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec q hW (isAffineOpen_top _) (top_le q h)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
  have h2 : Spec.map ((q.appLE W ⊤ (top_le q h)) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) ≫ hW.fromSpec =
      Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec := by
    rw [Spec.map_comp, Category.assoc, h1, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.id_comp]
  have h3 := Spec.map_injective ((cancel_mono hW.fromSpec).1 h2)
  exact congrArg CommRingCat.Hom.hom h3

/-- The value at a `ℂ`-point of a function on an open, zero if the point is not in the open. -/
noncomputable def valueAt {Y : Scheme.{0}} (q : Spec (.of ℂ) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    ℂ :=
  open Classical in if h : q pt ∈ U then evalAt q U h s else 0

theorem valueAt_of_mem {Y : Scheme.{0}} (q : Spec (.of ℂ) ⟶ Y) (U : Y.Opens) (h : q pt ∈ U)
    (s : Γ(Y, U)) : valueAt q U s = evalAt q U h s :=
  dite_eq_left h

/-- The value at the conjugate point is the conjugate value. -/
theorem valueAt_specRing {Y : Scheme.{0}} (q : Spec (.of ℂ) ⟶ Y) (σ : ℂ →+* ℂ) (U : Y.Opens)
    (s : Γ(Y, U)) : valueAt (specRing σ ≫ q) U s = σ (valueAt q U s) := by
  have hpt : (specRing σ ≫ q) pt = q pt := by
    have hs : specRing σ pt = pt := @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance _ _
    change q (specRing σ pt) = q pt
    rw [hs]
  by_cases h : q pt ∈ U
  · rw [valueAt_of_mem _ _ (hpt ▸ h), valueAt_of_mem _ _ h]
    exact evalAt_specRing q σ U h _ s
  · rw [valueAt, dite_eq_right (by rwa [hpt]), valueAt, dite_eq_right h, map_zero]

end Eval

end Coords

open Model in
/-- **Galois data with their model**: the automorphisms `Θ σ` of `exists_galoisData_ge` are the
twists of a cartesian square `X = X₀ ×_{k₁} ℂ`, here exposed. -/
theorem exists_galoisData_model (X : Over (Spec (.of ℂ))) [GrpObj X] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
    (b : Fin n → Γ(L, ⊤)) (k : Subfield ℂ) [Countable k] :
    ∃ (G : GaloisData X L b) (X₀ : Scheme.{0}) (p : X.left ⟶ X₀)
      (s₀ : X₀ ⟶ Spec (.of G.k₁)),
      IsPullback p X.hom s₀ (Spec.map (CommRingCat.ofHom G.k₁.subtype)) ∧
        (∀ σ, G.Θ σ ≫ p = p) ∧ Countable G.k₁ ∧ IsAlgClosed G.k₁ ∧ k ≤ G.k₁ := by
  classical
  let F := diagram X
  let Pr : ObjectProperty (WalkingParallelFamily (Fin 3)) := fun _ => False
  let g₁ : Spec (.of ℂ) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom k.subtype)
  let G : Pr.FullSubcategory ⥤ Over (Spec (.of k)) :=
    (Functor.const _).obj (Over.mk (𝟙 _))
  let ρ₁ : Pr.ι ⋙ F ⋙ Over.map g₁ ⟶ G :=
    { app := fun j => (show False from j.property).elim
      naturality := fun j => (show False from j.property).elim }
  have hρ₁ : ∀ j, IsPullback (ρ₁.app j).left (F.obj j.obj).hom (G.obj j).hom g₁ :=
    fun j => (show False from j.property).elim
  let σ : Bool → WalkingParallelFamily (Fin 3) := fun _ => .one
  let O : X.left.Modules := OX X.left
  let M : ∀ s, (F.obj (σ s)).left.Modules := fun s => bif s then L else O
  have hLq : L.IsQuasicoherent := inferInstance
  have hLf : L.IsFiniteType := Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule L
  have : ∀ s, (M s).IsQuasicoherent := fun s => by
    cases s
    · exact Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _
    · exact hLq
  have : ∀ s, (M s).IsFiniteType := fun s => by
    cases s
    · change (SheafOfModules.unit X.left.ringCatSheaf).IsFiniteType
      infer_instance
    · exact hLf
  let Q : Bool → Prop := fun _ => False
  have hQ : ∀ s, Q s → Pr (σ s) := fun s hs => hs
  obtain ⟨M₁, -⟩ : ∃ _ : ∀ s (hs : Q s), (G.obj ⟨σ s, hQ s hs⟩).left.Modules, True :=
    ⟨fun s hs => hs.elim, trivial⟩
  have : ∀ s (hs : Q s), (M₁ s hs).IsQuasicoherent := fun s hs => hs.elim
  have : ∀ s (hs : Q s), (M₁ s hs).IsFiniteType := fun s hs => hs.elim
  let bh : Fin n → (O ⟶ L) := fun i => secHom L (b i)
  let φ : ∀ i : Fin n, (Scheme.Modules.pullback (𝟙 X.left)).obj O ⟶ L := fun i =>
    (Scheme.Modules.pullbackId X.left).hom.app O ≫ bh i
  obtain ⟨k₀, hc, ha, hk, F₀, π, M₀, α, φ₀, -, -, -, hft, hpb, -, h4, -⟩ :=
    MMP.FieldOfDefinition.exists_countable_isAlgClosed_model F σ M (H := Fin n)
      (fun _ => true) (fun _ => false) (fun _ => 𝟙 _) φ k Pr G ρ₁ hρ₁ Q hQ M₁
      (fun s hs => hs.elim)
  let p : X.left ⟶ (F₀.obj .one).left := (π.app .one).left
  have hpb1 : IsPullback p X.hom (F₀.obj .one).hom
      (Spec.map (CommRingCat.ofHom k₀.subtype)) := hpb .one
  have hpb0 : IsPullback (π.app .zero).left (X ⊗ X).hom (F₀.obj .zero).hom
      (Spec.map (CommRingCat.ofHom k₀.subtype)) := hpb .zero
  have hnat : ∀ i : Fin 3, (arrows X i).left ≫ p =
      (π.app .zero).left ≫ (F₀.map (WalkingParallelFamily.Hom.line i)).left := fun i =>
    congrArg CommaMorphism.left (π.naturality (WalkingParallelFamily.Hom.line i))
  have hΘ₂ : ∀ (i : Fin 3) (τ : ℂ ≃ₐ[k₀] ℂ),
      Twist.twist hpb0 τ ≫ (arrows X i).left = (arrows X i).left ≫ Twist.twist hpb1 τ :=
    fun i τ => Twist.twist_natural hpb0 hpb1 _ _ (hnat i) (Over.w (arrows X i)) τ
  -- the sheaves
  let q : (F₀.obj .one).left ⟶ (F₀.obj .one).left := (F₀.map (𝟙 .one)).left
  have hcg : 𝟙 X.left ≫ p = p ≫ q :=
    congrArg CommaMorphism.left (π.naturality (𝟙 WalkingParallelFamily.one))
  let αL : L ≅ (Scheme.Modules.pullback p).obj (M₀ true) := α true
  let αO : O ≅ (Scheme.Modules.pullback p).obj (M₀ false) := α false
  let W₀ : (F₀.obj .one).left.Modules := (Scheme.Modules.pullback q).obj (M₀ false)
  let cW : (Scheme.Modules.pullback (𝟙 X.left)).obj O ⟶ (Scheme.Modules.pullback p).obj W₀ :=
    (Scheme.Modules.pullback (𝟙 X.left)).map αO.hom ≫
      (Scheme.Modules.pullbackComp (𝟙 X.left) p).hom.app (M₀ false) ≫
      (Scheme.Modules.pullbackCongr hcg).hom.app (M₀ false) ≫
      (Scheme.Modules.pullbackComp p q).inv.app (M₀ false)
  have hcW : IsIso cW := by dsimp only [cW]; infer_instance
  let aW : O ≅ (Scheme.Modules.pullback p).obj W₀ :=
    ((Scheme.Modules.pullbackId X.left).app O).symm ≪≫ asIso cW
  have h4' : ∀ i : Fin n, φ i ≫ αL.hom = cW ≫ (Scheme.Modules.pullback p).map (φ₀ i) :=
    fun i =>
    (h4 i).trans (by simp only [cW, Category.assoc]; rfl)
  have hyp : ∀ i : Fin n, bh i ≫ αL.hom = aW.hom ≫ (Scheme.Modules.pullback p).map (φ₀ i) := by
    intro i
    have h := h4' i
    change ((Scheme.Modules.pullbackId X.left).hom.app O ≫ bh i) ≫ αL.hom = _ at h
    change _ = ((Scheme.Modules.pullbackId X.left).inv.app O ≫ cW) ≫ _
    rw [Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_app_assoc]
  refine ⟨{ k₁ := k₀
            Θ := Twist.twist hpb1
            Θ_hom := Twist.twist_snd hpb1
            Θ_one := Twist.twist_one hpb1
            Θ_mul := Twist.twist_mul hpb1
            Θ₂ := Twist.twist hpb0
            Θ₂_fst := hΘ₂ 0
            Θ₂_snd := hΘ₂ 1
            Θ₂_mul := hΘ₂ 2
            iso := fun τ => ⟨(Scheme.Modules.pullback (Twist.twist hpb1 τ)).mapIso αL ≪≫
              (Scheme.Modules.pullbackComp (Twist.twist hpb1 τ) p).app (M₀ true) ≪≫
              (Scheme.Modules.pullbackCongr (Twist.twist_fst hpb1 τ)).app (M₀ true) ≪≫
              αL.symm⟩
            map_support := fun τ => support_of_model X L b _ p W₀ (M₀ true) aW αL φ₀ hyp
              (Twist.twist hpb1 τ)
              (τ : ℂ →+* ℂ) (Twist.twist_fst hpb1 τ) (Twist.twist_snd hpb1 τ) },
    (F₀.obj .one).left, p, (F₀.obj .one).hom, hpb1, fun τ => Twist.twist_fst hpb1 τ, hc, ha, hk⟩

namespace Coords

section Chart

attribute [local instance] secAlg

open Stacks.AffineProduct

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] [LocallyOfFiniteType X.hom]
  {k₀ : Subfield ℂ} {X₀ : Scheme.{0}} {p : X.left ⟶ X₀} {s₀ : X₀ ⟶ Spec (.of k₀)}

/-- **Two coordinates of the model.** On a surface `X = X₀ ×_{k₀} ℂ` there are an affine open
`U₀` of `X₀` and two functions on it whose pull-backs are algebraically independent over `ℂ`. -/
theorem exists_chart (hdim : topologicalKrullDim X.left = 2)
    (hpb : IsPullback p X.hom s₀ (Spec.map (CommRingCat.ofHom k₀.subtype))) :
    ∃ (U₀ : X₀.Opens) (g : Fin 2 → Γ(X₀, U₀)),
      (prodOpen p X.hom U₀ ⊤ : Set X.left).Nonempty ∧
      AlgebraicIndependent ℂ fun i =>
        p.appLE U₀ (prodOpen p X.hom U₀ ⊤) (prodOpen_le_fst p X.hom U₀ ⊤) (g i) := by
  obtain ⟨x⟩ : Nonempty X.left := inferInstance
  obtain ⟨U₀, hU₀, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := p x) (U := ⊤) trivial
  let V := prodOpen p X.hom U₀ ⊤
  have hxV : x ∈ V := ⟨hx, trivial⟩
  have hV : IsAffineOpen V := isAffineOpen_prodOpen p X.hom hpb hU₀ (isAffineOpen_top _)
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let ψ := p.appLE U₀ V (prodOpen_le_fst p X.hom U₀ ⊤)
  have hgen : Algebra.adjoin ℂ (Set.range ψ) = ⊤ := adjoin_range_appLE hpb hU₀
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range ψ)) Γ(X.left, V) :=
    ⟨fun z => by
      have hz : z ∈ Algebra.adjoin ℂ (Set.range ψ) := hgen ▸ Algebra.mem_top
      exact isAlgebraic_algebraMap (⟨z, hz⟩ : Algebra.adjoin ℂ (Set.range ψ))⟩
  have hfaith : FaithfulSMul ℂ Γ(X.left, V) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range ψ)
  have hcard : Cardinal.mk t = 2 := by
    rw [ht.cardinalMk_eq_trdeg, trdeg_eq_two X hdim hV]
  obtain ⟨e⟩ : Nonempty (Fin 2 ≃ t) := by
    have h : Cardinal.mk (Fin 2) = Cardinal.mk t := by rw [hcard, Cardinal.mk_fin]; rfl
    exact Cardinal.eq.1 h
  choose g hg using fun i => hts (e i).2
  refine ⟨U₀, g, ⟨x, hxV⟩, ?_⟩
  have h := ht.1.comp e e.injective
  have h' : (fun i => ψ (g i)) = (Subtype.val : t → Γ(X.left, V)) ∘ e := funext hg
  exact h' ▸ h

/-- **A generic point.** Outside a proper closed subset and outside countably many hypersurfaces
in the two coordinates, there is a `ℂ`-point of `X`. -/
theorem exists_point (hdim : topologicalKrullDim X.left = 2) {U₀ : X₀.Opens}
    (g : Fin 2 → Γ(X₀, U₀)) (hne : (prodOpen p X.hom U₀ ⊤ : Set X.left).Nonempty)
    (hg : AlgebraicIndependent ℂ fun i =>
      p.appLE U₀ (prodOpen p X.hom U₀ ⊤) (prodOpen_le_fst p X.hom U₀ ⊤) (g i))
    (Q : ℕ → MvPolynomial (Fin 2) ℂ) (hQ : ∀ i, Q i ≠ 0) (Z : Set X.left) (hZ : IsClosed Z)
    (hZ' : Z ≠ Set.univ) :
    ∃ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (h : (a.left ≫ p) pt ∈ U₀),
      KLVanish.pointOf X a ∉ Z ∧
        ∀ i, MvPolynomial.eval (fun j => evalAt (a.left ≫ p) U₀ h (g j)) (Q i) ≠ 0 := by
  let V := prodOpen p X.hom U₀ ⊤
  obtain ⟨y, hyV, hyZ⟩ := nonempty_preirreducible_inter V.2 hZ.isOpen_compl hne
    (Set.nonempty_compl.2 hZ')
  let O : X.left.Opens := V ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
  obtain ⟨W, hW, hyW, hWO⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := O) ⟨hyV, hyZ⟩
  have hWV : W ≤ V := fun z hz => (hWO hz).1
  have : Nonempty W := ⟨⟨y, hyW⟩⟩
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have e' : W ≤ p ⁻¹ᵁ U₀ := hWV.trans (prodOpen_le_fst p X.hom U₀ ⊤)
  let res : Γ(X.left, V) →ₐ[ℂ] Γ(X.left, W) :=
    { (X.left.presheaf.map (homOfLE hWV).op).hom with
      commutes' := fun c => by
        change (X.left.presheaf.map (homOfLE hWV).op).hom (constOn X V c) = constOn X W c
        exact congrArg (fun k => ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ k).hom c)
          (Scheme.Hom.appLE_map X.hom _ (homOfLE hWV).op) }
  have hres : Function.Injective res := map_injective_of_isIntegral X.left (homOfLE hWV)
  have hfW : AlgebraicIndependent ℂ fun i => p.appLE U₀ W e' (g i) := by
    have h := hg.map' hres
    have h' : (fun i => p.appLE U₀ W e' (g i)) = res ∘ fun i =>
        p.appLE U₀ V (prodOpen_le_fst p X.hom U₀ ⊤) (g i) := funext fun i =>
      (congrArg (fun k => k.hom (g i))
        (Scheme.Hom.appLE_map p (prodOpen_le_fst p X.hom U₀ ⊤) (homOfLE hWV).op)).symm
    exact h' ▸ h
  have hft := finiteType X hW
  have hTB : IsTranscendenceBasis ℂ fun i => p.appLE U₀ W e' (g i) :=
    hfW.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [trdeg_eq_two X hdim hW]; simp)
  obtain ⟨φ, hφ⟩ := exists_algHom_eval _ hTB Q hQ
  let q : Spec (.of ℂ) ⟶ X.left := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hW.fromSpec
  have hq : q ≫ X.hom = 𝟙 _ := by
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top (Spec (.of ℂ))) hW
      (fun _ _ => trivial)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h1
    rw [Category.assoc, ← h1, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact φ.commutes c
  let a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X := Over.homMk q hq
  have hqW : q pt ∈ W := by
    rw [← SetLike.mem_coe, ← hW.range_fromSpec]
    exact ⟨_, rfl⟩
  have hev : evalAt q W hqW = φ.toRingHom := evalAt_fromSpec hW φ.toRingHom hqW
  refine ⟨a, e' hqW, fun hz => (hWO hqW).2 hz, fun i => ?_⟩
  have h : (fun j => evalAt (a.left ≫ p) U₀ (e' hqW) (g j)) =
      fun j => φ (p.appLE U₀ W e' (g j)) := funext fun j =>
    (evalAt_comp q p U₀ W e' hqW (g j)).trans (by rw [hev]; rfl)
  rw [h]
  exact hφ i

end Chart

end Coords

/-- **Galois data with two coordinates.** Besides the data of `GaloisData`: two functions `u 0`,
`u 1` on the `ℂ`-points of `X` (two rational functions of `X` defined over `k₁`, extended by
zero outside their domain) which are equivariant for the Galois action, and such that a point
can be chosen outside a proper closed subset with `(u 0, u 1)` outside countably many
hypersurfaces of `ℂ²`. -/
structure GaloisCoords (X : Over (Spec (.of ℂ))) [GrpObj X] (L : X.left.Modules) {n : ℕ}
    (b : Fin n → Γ(L, ⊤)) extends GaloisData X L b where
  /-- The two coordinates. -/
  u : Fin 2 → (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) → ℂ
  /-- The coordinates of the conjugate point are the conjugates of the coordinates. -/
  u_act : ∀ (σ : ℂ ≃ₐ[k₁] ℂ) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (i : Fin 2),
    u i (toGaloisData.act σ a) = σ (u i a)
  /-- The coordinates take a generic value outside any proper closed subset. -/
  generic : ∀ Q : ℕ → MvPolynomial (Fin 2) ℂ, (∀ i, Q i ≠ 0) → ∀ Z : Set X.left, IsClosed Z →
    Z ≠ Set.univ → ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KLVanish.pointOf X a ∉ Z ∧
      ∀ i, MvPolynomial.eval (fun j => u j a) (Q i) ≠ 0

namespace GaloisCoords

variable {X : Over (Spec (.of ℂ))} [GrpObj X] {L : X.left.Modules} {n : ℕ} {b : Fin n → Γ(L, ⊤)}
  (C : GaloisCoords X L b)

/-- An automorphism fixing the point fixes its coordinates. -/
theorem u_eq_of_mem_stab {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {σ : ℂ ≃ₐ[C.k₁] ℂ}
    (h : σ ∈ C.toGaloisData.stab a) (i : Fin 2) : σ (C.u i a) = C.u i a := by
  rw [← C.u_act, C.toGaloisData.mem_stab.1 h]

/-- **The generic point.** For a countable subfield `F` of `ℂ`, a proper closed subset `Z` of `X`
and countably many hypersurfaces `Q i` of `ℂ²`, there is a `ℂ`-point `a` of `X` outside `Z` whose
two coordinates are algebraically independent over `F` and outside every `Q i`. -/
theorem exists_generic (F : Subfield ℂ) [Countable F] (Q : ℕ → MvPolynomial (Fin 2) ℂ)
    (hQ : ∀ i, Q i ≠ 0) (Z : Set X.left) (hZ : IsClosed Z) (hZ' : Z ≠ Set.univ) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KLVanish.pointOf X a ∉ Z ∧
      AlgebraicIndependent F (fun j => C.u j a) ∧
      ∀ i, MvPolynomial.eval (fun j => C.u j a) (Q i) ≠ 0 := by
  obtain ⟨P, hP0, hP⟩ := exists_nonvanishing_algebraicIndependent (k₁ := F) (K := ℂ) 2
  let e := Equiv.natSumNatEquivNat
  obtain ⟨a, ha, h⟩ := C.generic (fun m => Sum.elim P Q (e.symm m))
    (fun m => by rcases e.symm m with i | i <;> simp [hP0, hQ]) Z hZ hZ'
  refine ⟨a, ha, hP _ fun i => ?_, fun i => ?_⟩
  · have := h (e (Sum.inl i))
    rwa [Equiv.symm_apply_apply] at this
  · have := h (e (Sum.inr i))
    rwa [Equiv.symm_apply_apply] at this

/-- The same without the hypersurfaces. -/
theorem exists_algebraicIndependent (F : Subfield ℂ) [Countable F] (Z : Set X.left)
    (hZ : IsClosed Z) (hZ' : Z ≠ Set.univ) :
    ∃ a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X, KLVanish.pointOf X a ∉ Z ∧
      AlgebraicIndependent F (fun j => C.u j a) := by
  obtain ⟨a, h1, h2, -⟩ := C.exists_generic F (fun _ => 1) (fun _ => one_ne_zero) Z hZ hZ'
  exact ⟨a, h1, h2⟩

/-- **A point with finitely many conjugates has algebraic coordinates.** -/
theorem isAlgebraic_u (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hS : S.Finite)
    (h : ∀ σ, C.toGaloisData.act σ a ∈ S) (i : Fin 2) : IsAlgebraic C.k₁ (C.u i a) :=
  isAlgebraic_of_finite_orbit_subfield C.k₁ _ ((hS.image (C.u i)).subset (by
    rintro _ ⟨σ, rfl⟩
    exact ⟨_, h σ, C.u_act σ a i⟩))

/-- **Coordinates over a larger field**: the same coordinates, for the subgroup
`Aut(ℂ/k') ≤ Aut(ℂ/k₁)`. -/
noncomputable def restrict (k' : Subfield ℂ) (h : C.k₁ ≤ k') : GaloisCoords X L b :=
  { C.toGaloisData.restrict k' h with
    u := C.u
    u_act := fun σ a i => C.u_act (GaloisData.resAut h σ) a i
    generic := C.generic }

theorem restrict_k₁ (k' : Subfield ℂ) (h : C.k₁ ≤ k') : (C.restrict k' h).k₁ = k' := rfl

theorem restrict_u (k' : Subfield ℂ) (h : C.k₁ ≤ k') : (C.restrict k' h).u = C.u := rfl

/-- **A point with finitely many conjugates under `Aut(ℂ/κ)`, `κ ⊇ k₁`, has coordinates
algebraic over `κ`.** -/
theorem isAlgebraic_u_of_le (κ : Subfield ℂ) (hκ : C.k₁ ≤ κ) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X)
    (S : Set (𝟙_ (Over (Spec (.of ℂ))) ⟶ X)) (hS : S.Finite)
    (h : ∀ σ : ℂ ≃ₐ[κ] ℂ, C.toGaloisData.act (GaloisData.resAut hκ σ) a ∈ S) (i : Fin 2) :
    IsAlgebraic κ (C.u i a) :=
  (C.restrict κ hκ).isAlgebraic_u a S hS h i

end GaloisCoords

/-- **Galois data with two coordinates exist** on a surface, over a countable algebraically
closed field containing a prescribed countable subfield of `ℂ`. -/
theorem exists_galoisCoords_ge (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
    (b : Fin n → Γ(L, ⊤)) (k : Subfield ℂ) [Countable k] :
    ∃ C : GaloisCoords X L b, Countable C.k₁ ∧ IsAlgClosed C.k₁ ∧ k ≤ C.k₁ := by
  obtain ⟨G, X₀, p, s₀, hpb, hΘ, hc, ha, hk⟩ := exists_galoisData_model X L b k
  obtain ⟨U₀, g, hne, hg⟩ := Coords.exists_chart hdim hpb
  refine ⟨{ toGaloisData := G
            u := fun i a => Coords.valueAt (a.left ≫ p) U₀ (g i)
            u_act := fun σ a i => ?_
            generic := fun Q hQ Z hZ hZ' => ?_ }, hc, ha, hk⟩
  · have h : (G.act σ a).left ≫ p = specRing (σ : ℂ →+* ℂ) ≫ (a.left ≫ p) := by
      rw [GaloisData.act_left]
      simp only [Category.assoc]
      rw [hΘ]
      rfl
    change Coords.valueAt ((G.act σ a).left ≫ p) U₀ (g i) = _
    rw [h]
    exact Coords.valueAt_specRing _ _ _ _
  · obtain ⟨a, h, haZ, hev⟩ := Coords.exists_point hdim g hne hg Q hQ Z hZ hZ'
    refine ⟨a, haZ, fun i => ?_⟩
    have h' : (fun j => Coords.valueAt (a.left ≫ p) U₀ (g j)) =
        fun j => Coords.evalAt (a.left ≫ p) U₀ h (g j) :=
      funext fun j => Coords.valueAt_of_mem _ _ h _
    rw [h']
    exact hev i

/-- **Galois data with two coordinates exist** over a countable algebraically closed field. -/
theorem exists_galoisCoords (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
    (b : Fin n → Γ(L, ⊤)) : ∃ C : GaloisCoords X L b, Countable C.k₁ ∧ IsAlgClosed C.k₁ := by
  have hk₁ : Countable (⊥ : Subfield ℂ) := by
    rw [← Subfield.closure_empty, ← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans (max_le (by simp) le_rfl)
  obtain ⟨C, h1, h2, -⟩ := exists_galoisCoords_ge X hdim L b ⊥
  exact ⟨C, h1, h2⟩

end AbelianPetri.Spectral
