/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.PencilIncidenceFibres
import AbelianPetri.KernelsLocallyFree
import AbelianPetri.DegreeGMinusOne

/-!
# The pencil `φ - l q`, point by point

First file of the spectral argument (design J2: observation O1 and Lemma L1). Setting of
`KernelsChiZero.lean`: `X` an abelian surface over `ℂ`, `C = Z(t) ∈ |L|` a smooth curve, `A` a
base-point-free line bundle on `C`, `E = E_{C,A}`, `Q = i_* B` with `B = A^∨ ⊗ K_C`, `q : E → Q`
and a second homomorphism `φ : E → Q`, `φ ∉ ℂ q`; `K_l = ker(φ - l q)`.

## Proved here

**(B) Pointwise independence (O1).** No fibres are used: the statement is that a map is an
epimorphism of sheaves on `X`.

* `epi_pencil_lmE`: `(φ, q) : E → Q ⊕ Q` is an epimorphism (at every point `x` of `C` the fibre
  maps `φ(x)`, `q(x) : E(x) → Q(x)` are linearly independent); `q` maps `K_l` onto `Q` for every
  `l`; and `φ - l' q` maps `K_l` onto `Q` for `l ≠ l'` (that is, `K_l + K_l' = E`).
* `epi_trivial_comp_lmE`: on the canonical sequence `0 → 𝒪_X^m → E → Q → 0`, `φ` maps `𝒪_X^m`
  onto `Q`.
* The general form is `epi_comp_of_pencil` (any `X` locally of finite type over `ℂ`, `Q` of
  finite type with cyclic stalks, every `a φ + b q` onto) and `epi_comp_pushedLineBundle`
  (`Q = i_* B`). Proof: the support of the cokernel is closed, and at a closed point the stalk
  statement is `exists_mem_ker_of_pencil` (the residue field is `ℂ`,
  `exists_sub_constGerm_mem`; scalars act on stalks through their germs, `stalkHom_smul`). The
  stalks of `i_* B` are cyclic (`exists_generator_stalk_pushedLineBundle`).

**(A) The values of `l` over one class.** For `P ∈ Pic⁰(X)` nontrivial:

* `eq_zero_of_comp_two`: a map `P → E` killed by `φ - l q` and by `φ - l' q`, `l ≠ l'`, is zero
  (it is killed by `q`, so it lands in `𝒪_X^m`): `Hom(P, K_l ∩ K_l') = 0`.
* `finite_eigen_of_shortExact`: the `l` with `Hom(P, K_l) ≠ 0` are finitely many, at most
  `dim Hom(P, E)` (eigenvalues of `q_*⁻¹ φ_*`).
* `finite_inZ_line`, `inZ_unique_of_finrank_eq_one`, `inZ_line_lmE`: for a point `x` with
  `φ_L(x) ≠ 0`, the line `{x} × 𝔸¹` meets the incidence `Z` of `PencilIncidenceFibres` in at
  most `dim Hom(P_x, E) = h⁰(C, B ⊗ (P_x|_C)^∨)` points, and in at most one when that number
  is `1`.
* `finite_ptIn_line`: so the closed incidence has no vertical component `{a} × 𝔸¹` over a point
  `a` with `φ_L(a) ≠ 0`.

## Not proved here

* **(A) in the form "one value of `l` for every nontrivial `P`".** The argument "a map
  `P → E` killed by `φ - l q` and `φ - l' q` is killed by `q`" is about *one* map
  (`eq_zero_of_comp_two`). When `dim Hom(P, E) = h⁰(C, B ⊗ (P|_C)^∨) ≥ 2`, two different maps
  `u, u' : P → E` may be eigenvectors for two different `l, l'`, and nothing here excludes it
  (on `C`, in the splitting `E|_C ≅ B ⊕ B` given by `(φ, q)`, they are `(l σ, σ)` and
  `(l' σ', σ')` for two sections `σ, σ'` of `B ⊗ (P|_C)^∨`). What is proved is the bound by
  `h⁰`, and uniqueness where `h⁰ = 1`.
* **(C) `A ≅ B`** (`2D ∼ K`, the pencil is a theta-characteristic). From `epi_pencil_lmE` it
  needs: the restriction `i^*E → B ⊕ B` of `(φ, q)` (through `i^* i_* B ≅ B`), that an
  epimorphism of rank-two bundles on `C` is an isomorphism, `det(i^*E) ≅ i^* det E ≅ i^*L` with
  class `K`, `det(B ⊕ B) ≅ B ⊗ B` on the curve, and the passage from classes in `Pic(C)` to
  linear equivalence of divisors. None of this is done.
* The fibre form of O1 (`φ(x)`, `q(x)` as functionals on `E(x)`), `K_l ∩ K_l' = E(-C)`, and L3
  (the restriction of the family of kernels to `x × ℙ¹`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open KLVanish DegDiv ExceptionalCurveContraction PencilIncidenceFibres
open DegreeGMinusOne (PtIn)

attribute [local instance] AlgebraicGeometry.modulesLinear

/-! ### Local algebra -/

section Algebra

/-- **The local statement behind O1.** `R` a local ring whose residue field is `ℂ` (through
`σ`), `N` a cyclic `R`-module, `f, g : M → N` linear with every member `a f + b g`,
`(a, b) ∈ ℂ² ∖ 0`, of the pencil onto. Then `f` maps `ker g` onto `N`: modulo the maximal ideal,
`f` and `g` are linearly independent functionals. (Take `x` with `f x = e` the generator and
`g x = r e`; with `c ∈ ℂ` the residue of `r`, take `y` with `(g - c f) y = e`, `f y = s e`; then
`y - s x` is killed by `f` and sent by `g` to `u e`, `u = 1 - s (r - c)` a unit.) -/
theorem exists_mem_ker_of_pencil {R M N : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (σ : ℂ →+* R)
    (hσ : ∀ r : R, ∃ c : ℂ, r - σ c ∈ IsLocalRing.maximalIdeal R) (f g : M →ₗ[R] N) (e : N)
    (he : ∀ w : N, ∃ r : R, w = r • e)
    (h : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → Function.Surjective (σ a • f + σ b • g)) (w : N) :
    ∃ z : M, g z = 0 ∧ f z = w := by
  obtain ⟨x, hx⟩ := h 1 0 (Or.inl one_ne_zero) e
  simp only [map_one, map_zero, one_smul, zero_smul, add_zero] at hx
  obtain ⟨r, hr⟩ := he (g x)
  obtain ⟨c, hc⟩ := hσ r
  obtain ⟨y, hy⟩ := h (-c) 1 (Or.inr one_ne_zero) e
  simp only [map_one, map_neg, one_smul, LinearMap.add_apply, LinearMap.smul_apply, neg_smul,
    LinearMap.neg_apply] at hy
  obtain ⟨s, hs⟩ := he (f y)
  have hu : IsUnit (1 - s * (r - σ c)) := by
    have hm : s * (r - σ c) ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_left _ _ hc
    by_contra hn
    have h1 : (1 - s * (r - σ c)) ∈ IsLocalRing.maximalIdeal R := hn
    exact (IsLocalRing.maximalIdeal R).ne_top_iff_one.1
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (by simpa using Ideal.add_mem _ h1 hm)
  obtain ⟨u, hu⟩ := hu
  obtain ⟨t, ht⟩ := he w
  have hgy : g y = e + σ c • s • e := by rw [← hs, ← hy]; simp
  refine ⟨t • (x - (r * ↑u⁻¹) • (y - s • x)), ?_, ?_⟩
  · have h1 : g (y - s • x) = (u : R) • e := by
      rw [map_sub, map_smul, hgy, hr, hu]
      module
    rw [map_smul, map_sub, map_smul, h1, hr, mul_smul, smul_smul (↑u⁻¹ : R), Units.inv_mul,
      one_smul, sub_self, smul_zero]
  · rw [map_smul, map_sub, map_smul, map_sub, map_smul, hx, hs, sub_self, smul_zero, sub_zero, ht]

end Algebra

/-! ### Stalks: sums, scalars, closed points -/

section Stalks

/-- Taking stalks is additive. -/
theorem stalkHom_add {Y : Scheme.{0}} {F G : Y.Modules} (f g : F ⟶ G) (x : Y) :
    stalkHom (f + g) x = stalkHom f x + stalkHom g x := by
  refine linearMap_ext fun W hxW t => ?_
  refine (stalkHom_germAt (f + g) x W hxW t).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (stalkHom_germAt f x W hxW t).symm
    (stalkHom_germAt g x W hxW t).symm)
  exact (congrArg (germAt G W x hxW) (show Scheme.Modules.Hom.app (f + g) W t =
    Scheme.Modules.Hom.app f W t + Scheme.Modules.Hom.app g W t from rfl)).trans
      (germAt_add G hxW _ _)

variable {X : Over (Spec (.of ℂ))}

/-- The constants `ℂ → 𝒪_{X,x}`: the germ at `x` of the function `l`. -/
noncomputable def constGerm (x : X.left) : ℂ →+* ringStalk X.left.sheaf x :=
  (TopCat.Presheaf.germ X.left.sheaf.obj ⊤ x trivial).hom.comp
    (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom)

/-- On stalks, the scalar `l ∈ ℂ` acts through its germ. -/
theorem stalkHom_smul (l : ℂ) {F G : X.left.Modules} (f : F ⟶ G) (x : X.left) :
    stalkHom (l • f) x = constGerm x l • stalkHom f x := by
  have hl : l • f = f ≫ (l • 𝟙 G) := by rw [Linear.comp_smul, Category.comp_id]
  rw [hl]
  refine linearMap_ext fun W hxW t => ?_
  refine (stalkHom_germAt (f ≫ (l • 𝟙 G)) x W hxW t).trans ?_
  refine Eq.trans ?_ (congrArg (constGerm x l • ·) (stalkHom_germAt f x W hxW t).symm)
  set c : Γ(X.left, ⊤) := X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom l) with hc
  have h1 : Scheme.Modules.Hom.app (f ≫ (l • 𝟙 G)) W t =
      X.left.presheaf.map W.leTop.op c • Scheme.Modules.Hom.app f W t := rfl
  refine (congrArg (germAt G W x hxW) h1).trans ((germAt_smul G hxW _ _).trans ?_)
  exact congrArg (· • germAt G W x hxW (Scheme.Modules.Hom.app f W t))
    (TopCat.Presheaf.germ_res_apply X.left.sheaf.obj W.leTop x hxW c)

/-- At a closed point `x` of `X` (locally of finite type over `ℂ`) the residue field is `ℂ`:
every germ is a constant modulo the maximal ideal. -/
theorem exists_sub_constGerm_mem [LocallyOfFiniteType X.hom] (x : X.left)
    (hx : IsClosed ({x} : Set X.left)) (r : ringStalk X.left.sheaf x) :
    ∃ c : ℂ, r - constGerm x c ∈ IsLocalRing.maximalIdeal (ringStalk X.left.sheaf x) := by
  let e := residueFieldIsoBase X.hom x hx
  refine ⟨e.hom.hom (X.left.residue x r), ?_⟩
  have h := congrArg (fun k => k.hom (e.hom.hom (X.left.residue x r)))
    (residueFieldIsoBase_inv_eq X.hom x hx)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  have h1 : e.inv.hom (e.hom.hom (X.left.residue x r)) = X.left.residue x r := by
    simp
  have h2 : X.left.residue x (constGerm x (e.hom.hom (X.left.residue x r))) =
      X.left.residue x r := h.symm.trans h1
  refine (IsLocalRing.residue_eq_zero_iff _).1 ?_
  exact (map_sub (X.left.residue x).hom _ _).trans (sub_eq_zero.2 h2.symm)

open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
/-- **O1, without fibres.** Let `K → E → Q` be exact at `E` (maps `j`, `q`), with `Q` of finite
type and with cyclic stalks, and let `φ : E → Q` be such that every member `a φ + b q`,
`(a, b) ≠ (0, 0)`, of the pencil is onto. Then `φ` maps `ker q` onto `Q`: `j ≫ φ` is an
epimorphism. The support of its cokernel is closed and has no closed point
(`exists_mem_ker_of_pencil` on the stalk there), so it is empty (`X` is Jacobson). -/
theorem epi_comp_of_pencil [LocallyOfFiniteType X.hom] {K E Q : X.left.Modules}
    (hQ : Q.IsFiniteType)
    (hcyc : ∀ x : X.left, ∃ e : modStalk Q x, ∀ w : modStalk Q x,
      ∃ r : ringStalk X.left.sheaf x, w = r • e)
    (j : K ⟶ E) (q φ : E ⟶ Q) (w : j ≫ q = 0) (hex : (ShortComplex.mk j q w).Exact)
    (h : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → Epi (a • φ + b • q)) : Epi (j ≫ φ) := by
  set g := j ≫ φ with hg
  have hsupp : SheafOfModules.supp (cokernel g) = ∅ := by
    by_contra hne
    have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
    obtain ⟨y, hyZ, hycl⟩ := nonempty_inter_closedPoints (Set.nonempty_iff_ne_empty.2 hne)
      (Scheme.Modules.isClosed_supp_cokernel g hQ).isLocallyClosed
    obtain ⟨e, he⟩ := hcyc y
    have hsur : Function.Surjective (stalkHom g y) := fun v => by
      obtain ⟨z, hz0, hzv⟩ := exists_mem_ker_of_pencil (constGerm y)
        (exists_sub_constGerm_mem y hycl) (stalkHom φ y) (stalkHom q y) e he
        (fun a b hab => by
          rw [← stalkHom_smul, ← stalkHom_smul, ← stalkHom_add]
          exact surjective_stalkHom _ (h a b hab) y) v
      obtain ⟨k, hk⟩ := exists_stalkHom_eq_of_exact j q w hex y z hz0
      exact ⟨k, by rw [hg, stalkHom_comp, LinearMap.comp_apply, hk, hzv]⟩
    obtain ⟨⟨c, c', hcc⟩⟩ := (SheafOfModules.mem_supp_iff_nontrivial_stalk (cokernel g) y).1 hyZ
    have hzero : ∀ c : modStalk (cokernel g) y, c = 0 := fun c => by
      obtain ⟨b, rfl⟩ := surjective_stalkHom (cokernel.π g) inferInstance y c
      obtain ⟨a, rfl⟩ := hsur b
      rw [← LinearMap.comp_apply, ← stalkHom_comp, cokernel.condition, stalkHom_zero,
        LinearMap.zero_apply]
      rfl
    exact hcc ((hzero c).trans (hzero c').symm)
  have hz : IsZero (cokernel g) := isZero_of_forall_isZero_stalk _ fun y =>
    (notMem_supp_iff_isZero_stalk _ y).1 (Set.eq_empty_iff_forall_notMem.1 hsupp y)
  exact Abelian.epi_of_cokernel_π_eq_zero _ (hz.eq_of_tgt _ _)

end Stalks

/-! ### The stalks of `i_* B` are cyclic -/

section Cyclic

open KLVanish DegDiv ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- The stalks of `i_* B`, `B` a line bundle on the curve `C = Z(t)`, are cyclic over the local
rings of `X`: `(i_* B)_x ≅ (i_* i^* L)_x` (as in
`KernelsLocallyFree.isFiniteLocallyFree_kernel_of_epi`), a quotient of `L_x ≅ 𝒪_{X,x}`. -/
theorem exists_generator_stalk_pushedLineBundle (hdim : topologicalKrullDim X.left = 2)
    (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D' : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ) (x : X.left) :
    ∃ e : modStalk (pushedLineBundle L t D') x, ∀ w : modStalk (pushedLineBundle L t D') x,
      ∃ r : ringStalk X.left.sheaf x, w = r • e := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have ht : t ≠ 0 := ne_zero_of_curve X hdim L t
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (Opposite.op ⊤) = t :=
    ⟨_, Stacks.Divisors.sectionsOfTop_eval_top L t⟩
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X.left L›
  have hLag : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hLst
  have : Mono (L.unitHomEquiv.symm s) := isRegularSection_of_eval_top_ne_zero L s ht
  obtain ⟨hz, hS⟩ := Stacks.Tag0C6KSectionIdeal.shortExact_zeroScheme X.left L s
  obtain ⟨eL⟩ := Stacks.Divisors.nonempty_stalk_linearEquiv_of_isInvertible L x
  let eL' : modStalk L x ≃ₗ[ringStalk X.left.sheaf x] ringStalk X.left.sheaf x := eL
  let i := curveι L (s.eval (Opposite.op ⊤))
  let B : (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme.Modules :=
    (Stacks.Picard.picardRepresentative (Stacks.RegularSectionSequence.zeroScheme X.left L
      (s.eval (Opposite.op ⊤))).subscheme.toRingedSpace
        (Stacks.Zeta.divisorClass (curveOf X L (s.eval (Opposite.op ⊤))) D')).obj
  let M := (Scheme.Modules.pullback i).obj L
  have eQ : Nonempty (modStalk (pushedLineBundle L (s.eval (Opposite.op ⊤)) D') x ≃ₗ[ringStalk
      X.left.sheaf x] modStalk ((Scheme.Modules.pushforward i).obj M) x) := by
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z, rfl⟩ := hx
      have hBst : Stacks.SheafOfModules.IsInvertible
          (Stacks.RegularSectionSequence.zeroScheme X.left L
            (s.eval (Opposite.op ⊤))).subscheme.sheaf.obj
          (Stacks.RegularSectionSequence.zeroScheme X.left L
            (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf.property B :=
        (Stacks.Picard.picardRepresentative _
          (Stacks.Zeta.divisorClass (curveOf X L (s.eval (Opposite.op ⊤))) D')).property
      have hMst : Stacks.SheafOfModules.IsInvertible
          (Stacks.RegularSectionSequence.zeroScheme X.left L
            (s.eval (Opposite.op ⊤))).subscheme.sheaf.obj
          (Stacks.RegularSectionSequence.zeroScheme X.left L
            (s.eval (Opposite.op ⊤))).subscheme.ringCatSheaf.property M :=
        Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj i L
      have := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).1 hBst
      have := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 hMst
      obtain ⟨eB⟩ := Stacks.Divisors.nonempty_stalk_linearEquiv_of_isInvertible B z
      obtain ⟨eM⟩ := Stacks.Divisors.nonempty_stalk_linearEquiv_of_isInvertible M z
      let eB' : modStalk B z ≃ₗ[ringStalk (Stacks.RegularSectionSequence.zeroScheme X.left L
          (s.eval (Opposite.op ⊤))).subscheme.sheaf z] ringStalk
          (Stacks.RegularSectionSequence.zeroScheme X.left L
            (s.eval (Opposite.op ⊤))).subscheme.sheaf z := eB
      let eM' : modStalk M z ≃ₗ[ringStalk (Stacks.RegularSectionSequence.zeroScheme X.left L
          (s.eval (Opposite.op ⊤))).subscheme.sheaf z] ringStalk
          (Stacks.RegularSectionSequence.zeroScheme X.left L
            (s.eval (Opposite.op ⊤))).subscheme.sheaf z := eM
      exact ⟨KernelsLocallyFree.pushStalkEquiv i B M z (eB'.trans eM'.symm)⟩
    · have : Subsingleton (modStalk (pushedLineBundle L (s.eval (Opposite.op ⊤)) D') x) :=
        ⟨fun a b => (CanSeq.TwistFam.pushStalk_eq_zero i B x hx a).trans
          (CanSeq.TwistFam.pushStalk_eq_zero i B x hx b).symm⟩
      have : Subsingleton (modStalk ((Scheme.Modules.pushforward i).obj M) x) :=
        ⟨fun a b => (CanSeq.TwistFam.pushStalk_eq_zero i M x hx a).trans
          (CanSeq.TwistFam.pushStalk_eq_zero i M x hx b).symm⟩
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  obtain ⟨eQ⟩ := eQ
  let ρ : L ⟶ (Scheme.Modules.pushforward i).obj M :=
    Stacks.RegularSectionSequence.restrictionUnit _ L
  have hρ : Epi ρ := hS.epi_g
  refine ⟨eQ.symm (stalkHom ρ x (eL'.symm 1)), fun w => ?_⟩
  obtain ⟨v, hv⟩ := surjective_stalkHom ρ hρ x (eQ w)
  refine ⟨eL' v, ?_⟩
  rw [← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply,
    hv, LinearEquiv.symm_apply_apply]

end Cyclic

/-! ### (B): pointwise independence of `φ` and `q` -/

section Category

variable {C : Type*} [Category C] [Abelian C]

/-- If `q` is onto and `φ` maps `ker q` onto `Q`, then `(φ, q) : E → Q ⊕ Q` is onto. -/
theorem epi_biprod_lift_of_epi_kernel {E Q : C} (φ q : E ⟶ Q) [Epi q]
    (h : Epi (kernel.ι q ≫ φ)) : Epi (biprod.lift φ q) := by
  refine Preadditive.epi_of_cancel_zero _ fun {Z} g hg => ?_
  have h0 : φ ≫ biprod.inl ≫ g + q ≫ biprod.inr ≫ g = 0 := by
    rw [← hg, biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc]
  have h1 : biprod.inl ≫ g = 0 := by
    have h2 := congrArg (kernel.ι q ≫ ·) h0
    simp only [Preadditive.comp_add, kernel.condition_assoc, zero_comp, add_zero, comp_zero] at h2
    rw [← cancel_epi (kernel.ι q ≫ φ), Category.assoc, h2, comp_zero]
  have h3 : biprod.inr ≫ g = 0 := by
    rw [h1, comp_zero, zero_add] at h0
    rw [← cancel_epi q, h0, comp_zero]
  exact biprod.hom_ext' _ _ (h1.trans comp_zero.symm) (h3.trans comp_zero.symm)

end Category

section LM

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **O1 for maps to a line bundle on the curve.** Let `K → E → i_* B` be exact at `E` (maps
`j`, `q`), `B` a line bundle on `C = Z(t)`, and `φ : E → i_* B` with every `a φ + b q`,
`(a, b) ≠ (0, 0)`, onto. Then `j ≫ φ` is onto: `φ` maps `ker q` onto `i_* B`. -/
theorem epi_comp_pushedLineBundle (hdim : topologicalKrullDim X.left = 2) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D' : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    {K E : X.left.Modules} (j : K ⟶ E) (q φ : E ⟶ pushedLineBundle L t D') (w : j ≫ q = 0)
    (hex : (ShortComplex.mk j q w).Exact)
    (h : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → Epi (a • φ + b • q)) : Epi (j ≫ φ) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hQc : (pushedLineBundle L t D').IsCoherent := pushedCoherent X L t D'
  have hQ := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (pushedLineBundle L t D')).2
  exact epi_comp_of_pencil hQ
    (fun x => exists_generator_stalk_pushedLineBundle hdim t D' x) j q φ w hex h

/-- **(B) Pointwise independence (O1), for Lazarsfeld–Mukai data.** `E = E_{C,A}`,
`Q = i_*(A^∨ ⊗ K_C)`, `q : E → Q` nonzero and `φ ∉ ℂ q`. Then

* `(φ, q) : E → Q ⊕ Q` is an epimorphism: at every point of `C` the fibre maps `φ(x)`, `q(x)`
  are linearly independent;
* `q` maps `ker(φ - l q)` onto `Q`, for every `l` (`K_l + ker q = E`);
* `φ - l' q` maps `ker(φ - l q)` onto `Q`, for `l ≠ l'` (`K_l + K_l' = E`). -/
theorem epi_pencil_lmE (hdim : topologicalKrullDim X.left = 2)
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
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q) :
    Epi (biprod.lift φ q) ∧ (∀ l : ℂ, Epi (kernel.ι (φ - l • q) ≫ q)) ∧
      ∀ l l' : ℂ, l ≠ l' → Epi (kernel.ι (φ - l • q) ≫ (φ - l' • q)) := by
  have hp : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → Epi (a • φ + b • q) := fun a b hab =>
    (KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ a b hab).1
  refine ⟨?_, fun l => ?_, fun l l' hl => ?_⟩
  · have : Epi q := by simpa using hp 0 1 (Or.inr one_ne_zero)
    exact epi_biprod_lift_of_epi_kernel φ q
      (epi_comp_pushedLineBundle hdim t (K - D) (kernel.ι q) q φ (kernel.condition q)
        (ShortComplex.exact_kernel q) hp)
  · refine epi_comp_pushedLineBundle hdim t (K - D) (kernel.ι (φ - l • q)) (φ - l • q) q
      (kernel.condition _) (ShortComplex.exact_kernel _) fun a b hab => ?_
    have e : a • q + b • (φ - l • q) = b • φ + (a - b * l) • q := by module
    rw [e]
    refine hp _ _ ?_
    by_cases hb : b = 0
    · subst hb
      exact Or.inr (by simpa using hab)
    · exact Or.inl hb
  · refine epi_comp_pushedLineBundle hdim t (K - D) (kernel.ι (φ - l • q)) (φ - l • q)
      (φ - l' • q) (kernel.condition _) (ShortComplex.exact_kernel _) fun a b hab => ?_
    have e : a • (φ - l' • q) + b • (φ - l • q) = (a + b) • φ + (-(a * l') - b * l) • q := by
      module
    rw [e]
    refine hp _ _ ?_
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    obtain ⟨h1, h2⟩ := hc
    have hb : b = -a := by linear_combination h1
    subst hb
    have ha : a * (l - l') = 0 := by linear_combination h2
    rcases mul_eq_zero.1 ha with ha | ha
    · subst ha
      simp at hab
    · exact hl (sub_eq_zero.1 ha)

/-- **(B), on the canonical sequence** `0 → 𝒪_X^m → E → Q → 0`: for `φ ∉ ℂ q`, the restriction
of `φ` to `𝒪_X^m = ker q` is onto `Q` (`KernelsChiZero.comp_pencil_ne_zero` says only that it is
not zero). -/
theorem epi_trivial_comp_lmE (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hq : q ≠ 0)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) : Epi (j ≫ φ) :=
  epi_comp_pushedLineBundle hdim t (K - D) j q φ w hS.exact fun a b hab =>
    (KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ a b hab).1

end LM

/-! ### (A): the values of `l` over one class of `Pic⁰` -/

section Eigen

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(A), on one class.** Let `0 → 𝒪_X^m → E → Q → 0` be exact with `E` coherent, `P ∈ Pic⁰(X)`
nontrivial and `φ : E → Q`. The `l ∈ ℂ` with `Hom(P, ker(φ - l q)) ≠ 0` are eigenvalues of
`q_*⁻¹ φ_*` on `Hom(P, E)`: they are finitely many, at most `dim Hom(P, E)`. -/
theorem finite_eigen_of_shortExact (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (j : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hE : E.IsCoherent) (φ : E ⟶ Q) :
    {l : ℂ | ∃ u : P ⟶ kernel (φ - l • q), u ≠ 0}.Finite ∧
      {l : ℂ | ∃ u : P ⟶ kernel (φ - l • q), u ≠ 0}.ncard ≤ Module.finrank ℂ (P ⟶ E) := by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hP : P.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X.left P
  have : FiniteDimensional ℂ (P ⟶ E) :=
    Deformation.Examples.finiteDimensional_hom_of_isCoherent_of_isProper X P E hP hE
  let A : (P ⟶ E) ≃ₗ[ℂ] (P ⟶ Q) := LinearEquiv.ofBijective (Linear.rightComp ℂ P q)
    (KernelsEigen.bijective_rightComp_of_picZero hdim hamp hNS P hp hne j q w hS)
  let T : Module.End ℂ (P ⟶ E) := A.symm.toLinearMap ∘ₗ Linear.rightComp ℂ P φ
  have hsub : {l : ℂ | ∃ u : P ⟶ kernel (φ - l • q), u ≠ 0} ⊆ {l | T.HasEigenvalue l} := by
    rintro l ⟨u, hu⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := u ≫ kernel.ι _) ⟨?_, fun h => hu ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      have h0 : (u ≫ kernel.ι (φ - l • q)) ≫ (φ - l • q) = 0 := by
        rw [Category.assoc, kernel.condition, comp_zero]
      rw [Preadditive.comp_sub, Linear.comp_smul, sub_eq_zero] at h0
      change A.symm ((u ≫ kernel.ι (φ - l • q)) ≫ φ) = _
      rw [h0, LinearEquiv.symm_apply_eq, map_smul]
      rfl
    · rw [← cancel_mono (kernel.ι (φ - l • q)), h, zero_comp]
  have hfin : {l | T.HasEigenvalue l}.Finite := Module.End.finite_hasEigenvalue T
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  have := hfin.fintype
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  choose v hv using fun l : {l | T.HasEigenvalue l} => l.2.exists_hasEigenvector
  exact (Module.End.eigenvectors_linearIndependent' T (fun l : {l | T.HasEigenvalue l} => (l : ℂ))
    Subtype.val_injective v hv).fintype_card_le_finrank

/-- **(A), one map.** A map `u : P → E` killed by two members `φ - l q`, `φ - l' q`, `l ≠ l'`,
of the pencil is killed by `q`; so for `0 → 𝒪_X^m → E → Q → 0` exact and `P ∈ Pic⁰(X)`
nontrivial it is zero: `Hom(P, K_l ∩ K_l') = 0` (`KernelsEigen.eigen_unique`,
`KernelsChiZero.comp_ne_zero_of_picZero`). -/
theorem eq_zero_of_comp_two (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (hne : cls P ≠ 0) {E Q : X.left.Modules} {m : ℕ}
    (j : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (φ : E ⟶ Q) (u : P ⟶ E) {l l' : ℂ}
    (hll : l ≠ l') (h : u ≫ (φ - l • q) = 0) (h' : u ≫ (φ - l' • q) = 0) : u = 0 := by
  by_contra hu
  exact hll (KernelsEigen.eigen_unique q φ u
    (KernelsChiZero.comp_ne_zero_of_picZero hdim hamp hNS P hp hne j q w hS u hu) h h')

end Eigen


/-! ### (A) on the incidence: no vertical component over `φ_L ≠ 0` -/

section Incidence

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **(A) The line `{x} × 𝔸¹` meets the incidence in finitely many points**, for `φ_L(x) ≠ 0`:
at most `dim Hom(P_x, E)`. -/
theorem finite_inZ_line (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {E Q : X.left.Modules} {m : ℕ}
    (j : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hE : E.IsCoherent) (φ : E ⟶ Q)
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hx : KL.phi X L x ≠ 0) :
    {l : ℂ | InZ L φ q x l}.Finite ∧
      {l : ℂ | InZ L φ q x l}.ncard ≤ Module.finrank ℂ (fibreBundle L x ⟶ E) := by
  have := isInvertibleModule_fibreBundle L x
  exact finite_eigen_of_shortExact hdim hamp hNS (fibreBundle L x)
    (by rw [cls_fibreBundle]; exact phi_mem_picZero L x) (by rw [cls_fibreBundle]; exact hx)
    j q w hS hE φ

/-- **(A) One value of `l`** over a point `x` with `φ_L(x) ≠ 0` and `dim Hom(P_x, E) = 1`. -/
theorem inZ_unique_of_finrank_eq_one (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {E Q : X.left.Modules} {m : ℕ}
    (j : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hE : E.IsCoherent) (φ : E ⟶ Q)
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hx : KL.phi X L x ≠ 0)
    (h1 : Module.finrank ℂ (fibreBundle L x ⟶ E) = 1) {l l' : ℂ}
    (hl : InZ L φ q x l) (hl' : InZ L φ q x l') : l = l' := by
  obtain ⟨hf, hc⟩ := finite_inZ_line hdim hamp hNS j q w hS hE φ hx
  rw [h1] at hc
  exact (Set.ncard_le_one hf).1 hc l hl l' hl'

/-- **(A) for Lazarsfeld–Mukai data.** `0 → 𝒪_X^m → E_{C,A} → Q → 0` the canonical sequence,
`B = A^∨ ⊗ K_C`, `φ : E → Q` any map, `x` with `φ_L(x) ≠ 0`. The set of `l` with `(x, l)` in the
incidence is finite, with at most `h⁰(C, B ⊗ (P_x|_C)^∨)` elements; and it has at most one
element when that `h⁰` is `1`. -/
theorem inZ_line_lmE (hdim : topologicalKrullDim X.left = 2)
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
    {m : ℕ} (j : trivialSheaf X.left m ⟶ lmE _ s)
    (q : lmE _ s ⟶ pushedLineBundle L t (K - D)) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact)
    (φ : lmE _ s ⟶ pushedLineBundle L t (K - D))
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (hx : KL.phi X L x ≠ 0) :
    {l : ℂ | InZ L φ q x l}.Finite ∧
      {l : ℂ | InZ L φ q x l}.ncard ≤ Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Stacks.Duality.LocallyFreeTwist.twist _
          (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L x)))).obj
            (lineBundle L t (K - D))) 0) ∧
      (Module.finrank ℂ (cohomologyOverField ℂ (curveOf X L t)
        ((Stacks.Duality.LocallyFreeTwist.twist _
          (dualSheaf ((Scheme.Modules.pullback (curveι L t)).obj (fibreBundle L x)))).obj
            (lineBundle L t (K - D))) 0) = 1 →
        ∀ l l' : ℂ, InZ L φ q x l → InZ L φ q x l' → l = l') := by
  have := isInvertibleModule_fibreBundle L x
  have hE := KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hfr := KernelsPicZero.finrank_hom_eq_h0 hdim hamp n hh0 hNS t D K hKc s hD hs
    (fibreBundle L x) (by rw [cls_fibreBundle]; exact phi_mem_picZero L x)
    (by rw [cls_fibreBundle]; exact hx)
  obtain ⟨hf, hc⟩ := finite_inZ_line hdim hamp hNS j q w hS hE φ hx
  refine ⟨hf, hfr ▸ hc, fun h1 l l' hl hl' => ?_⟩
  exact inZ_unique_of_finrank_eq_one hdim hamp hNS j q w hS hE φ hx (hfr.trans h1) hl hl'

/-- **(A) No vertical component.** A set `Z ⊂ X × 𝔸¹` whose `ℂ`-points are those of the
incidence (as the closed set of `PencilIncidenceFibres.isClosed_inZ`) contains no line
`{a} × 𝔸¹` with `φ_L(a) ≠ 0`: it meets it in finitely many points. -/
theorem finite_ptIn_line (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    {E Q : X.left.Modules} {m : ℕ}
    (j : trivialSheaf X.left m ⟶ E) (q : E ⟶ Q) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) (hE : E.IsCoherent) (φ : E ⟶ Q)
    (Z : Set (PencilFamily.fam X))
    (hZ : ∀ (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ), PtIn X Z a l ↔ InZ L φ q a l)
    {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} (ha : KL.phi X L a ≠ 0) :
    {l : ℂ | PtIn X Z a l}.Finite ∧ ∃ l : ℂ, ¬ PtIn X Z a l := by
  have hf : {l : ℂ | PtIn X Z a l}.Finite := by
    have he : {l : ℂ | PtIn X Z a l} = {l : ℂ | InZ L φ q a l} := Set.ext fun l => hZ a l
    rw [he]
    exact (finite_inZ_line hdim hamp hNS j q w hS hE φ ha).1
  obtain ⟨l, hl⟩ := hf.infinite_compl.nonempty
  exact ⟨hf, l, hl⟩

end Incidence

end AbelianPetri.Spectral
