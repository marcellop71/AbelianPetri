/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.SpectralLineBasic

/-!
# A nonzero endomorphism of an extension of two line bundles of `Pic⁰` vanishes at no point

Plan J v2, lemma C5 (b), given that the kernel contains a line bundle of `Pic⁰`. `X` is an
abelian surface with the hypotheses of `KernelsPicZero.hom_eq_zero_of_cls_ne`; `VanishesAt` is
the notion of `SpectralLineBasic.lean` (the stalk maps `F_x` into `𝔪_x G_x`).

## What is proved

* Stalk tools, on any scheme: `VanishesAt.comp_left`, `VanishesAt.comp_right` (vanishing at a
  point is a two-sided ideal condition), `VanishesAt.of_comp_surjective` (cancel on the left a
  map onto on the stalk), `VanishesAt.of_comp_retraction` (cancel on the right a map with a
  retraction on the stalk), `exists_retraction` (a short exact sequence whose last stalk is free
  splits on that stalk), `nonempty_stalkEquiv` (the stalk of an invertible module is free of rank
  one) and `not_vanishesAt_of_surjective` (a map onto the stalk of an invertible module does not
  vanish there: `𝒪_x ≠ 𝔪_x`).
* `not_vanishesAt_of_ne_zero`: a nonzero morphism `P ⟶ P'` between invertible sheaves with
  classes in `Pic⁰(X)` vanishes at no point (it is a nonzero constant times an isomorphism:
  `KernelsPicZero.hom_eq_zero_of_cls_ne`, `KernelsDet.nonempty_iso_of_cls_eq`,
  `PencilEndFibre.finrank_end_invertible`).
* `not_vanishesAt_of_shortExact` (**Statement 1**): if `0 → P → K → P' → 0` is exact with `P`,
  `P'` invertible of class in `Pic⁰(X)`, a nonzero `W : K ⟶ K` vanishes at no point.
* `not_vanishesAt_of_iso`: the conclusion is invariant under isomorphism of `K`.
* `not_vanishesAt_kernel_pencil` (**Statement 2**): for the Lazarsfeld–Mukai pencil
  (`h⁰(A) = 2`), every `l` and a nonzero `u : P ⟶ ker(φ - l q)` with `P ∈ Pic⁰(X)`, a nonzero
  endomorphism of `ker(φ - l q)` vanishes at no point.
* `not_vanishesAt_kernel_pencil_infty` (**Statement 3**, every `l`): the same for the chart at
  infinity, `ker(q - l φ)`, given a nonzero `u : P ⟶ ker(q - l φ)`; and
  `not_vanishesAt_kernel_pencil_infty_zero` (**Statement 3**, `l = 0`): a nonzero endomorphism
  of `ker(q - 0 φ) = ker q ≅ 𝒪_X²` vanishes at no point, with no hypothesis on `P` (take
  `P = 𝒪_X`, a summand of `𝒪_X^m`).

## What is NOT proved here

* That `ker(φ - l q)` (or `ker(q - l φ)`, `l ≠ 0`) contains a line bundle of `Pic⁰(X)`: the
  nonzero `u : P ⟶ ker` is a hypothesis of Statements 2 and 3.
* Nothing about the kernel family on `X × 𝔸¹` or about `IsCyclicAt`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

namespace AbelianPetri.Spectral.SpectralLine

/-! ### Algebra: `I • ⊤` -/

section Algebra

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A linear map carries `I M` into `I N`. -/
theorem map_mem_smul_top (I : Ideal R) (f : M →ₗ[R] N) {m : M}
    (hm : m ∈ I • (⊤ : Submodule R M)) : f m ∈ I • (⊤ : Submodule R N) := by
  have h : Submodule.map f (I • (⊤ : Submodule R M)) ≤ I • (⊤ : Submodule R N) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact h (Submodule.mem_map_of_mem hm)

/-- In a free module of rank one over a local ring, a generator is not in `𝔪 M`. -/
theorem symm_one_notMem_maximalIdeal_smul_top [IsLocalRing R] (e : M ≃ₗ[R] R) :
    e.symm 1 ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  intro h
  have h1 := map_mem_smul_top _ e.toLinearMap h
  rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, smul_eq_mul, Ideal.mul_top] at h1
  exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal R).ne_top h1

end Algebra

/-! ### Vanishing at a point: stalk tools -/

section Stalk

variable {W : Scheme.{0}}

theorem stalkHom_comp_apply {E F G : W.Modules} (f : E ⟶ F) (g : F ⟶ G) (z : W)
    (m : modStalk E z) : stalkHom (f ≫ g) z m = stalkHom g z (stalkHom f z m) :=
  LinearMap.congr_fun (stalkHom_comp f g z) m

/-- `f ≫ g` vanishes at `z` if `g` does. -/
theorem VanishesAt.comp_left {E F G : W.Modules} (f : E ⟶ F) {g : F ⟶ G} {z : W}
    (h : VanishesAt g z) : VanishesAt (f ≫ g) z := fun m => by
  rw [stalkHom_comp_apply]
  exact h _

/-- `f ≫ g` vanishes at `z` if `f` does. -/
theorem VanishesAt.comp_right {E F G : W.Modules} {f : E ⟶ F} {z : W}
    (h : VanishesAt f z) (g : F ⟶ G) : VanishesAt (f ≫ g) z := fun m => by
  rw [stalkHom_comp_apply]
  exact map_mem_smul_top _ (stalkHom g z) (h m)

/-- If `f` is onto on the stalk at `z` and `f ≫ g` vanishes at `z`, so does `g`. -/
theorem VanishesAt.of_comp_surjective {E F G : W.Modules} {f : E ⟶ F} {g : F ⟶ G} {z : W}
    (hf : Function.Surjective (stalkHom f z)) (h : VanishesAt (f ≫ g) z) :
    VanishesAt g z := fun m => by
  obtain ⟨a, rfl⟩ := hf m
  rw [← stalkHom_comp_apply]
  exact h a

/-- If `u` has a retraction on the stalk at `z` and `g ≫ u` vanishes at `z`, so does `g`. -/
theorem VanishesAt.of_comp_retraction {E F G : W.Modules} {g : E ⟶ F} {u : F ⟶ G} {z : W}
    (r : modStalk G z →ₗ[ringStalk W.sheaf z] modStalk F z)
    (hr : ∀ a : modStalk F z, r (stalkHom u z a) = a) (h : VanishesAt (g ≫ u) z) :
    VanishesAt g z := fun m => by
  have h1 := map_mem_smul_top _ r (h m)
  rwa [stalkHom_comp_apply, hr] at h1

/-- A short exact sequence whose last term has a free stalk at `z` splits on the stalks at `z`:
the first map has a retraction. -/
theorem exists_retraction {E F G : W.Modules} (f : E ⟶ F) (g : F ⟶ G) (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f g w).ShortExact) (z : W)
    [Module.Free (ringStalk W.sheaf z) (modStalk G z)] :
    ∃ r : modStalk F z →ₗ[ringStalk W.sheaf z] modStalk E z,
      ∀ a : modStalk E z, r (stalkHom f z a) = a := by
  have : CategoryTheory.Projective (stalkShortComplex f g w z).X₃ :=
    inferInstanceAs (CategoryTheory.Projective
      (ModuleCat.of (ringStalk W.sheaf z) (modStalk G z)))
  let sp := (stalkShortComplex_shortExact f g w hS.mono_f hS.epi_g hS.exact
    z).splittingOfProjective
  exact ⟨sp.r.hom, fun a => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom sp.f_r) a⟩

/-- The stalk of an invertible module is free of rank one. -/
theorem nonempty_stalkEquiv (P : W.Modules) [Stacks.Ample.IsInvertibleModule W P] (z : W) :
    Nonempty (modStalk P z ≃ₗ[ringStalk W.sheaf z] ringStalk W.sheaf z) := by
  have hst : Stacks.SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.property P :=
    ‹Stacks.Ample.IsInvertibleModule W P›
  have hag : SheafOfModules.IsInvertible W.sheaf.obj W.ringCatSheaf.2 P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ P).1 hst
  obtain ⟨e⟩ := Stacks.Divisors.nonempty_stalk_linearEquiv_of_isInvertible P z
  exact ⟨e⟩

/-- A morphism onto the stalk at `z` of an invertible module does not vanish at `z`. -/
theorem not_vanishesAt_of_surjective {F P : W.Modules} [Stacks.Ample.IsInvertibleModule W P]
    (f : F ⟶ P) {z : W} (hf : Function.Surjective (stalkHom f z)) : ¬ VanishesAt f z := by
  intro h
  obtain ⟨e⟩ := nonempty_stalkEquiv P z
  obtain ⟨a, ha⟩ := hf (e.symm 1)
  exact symm_one_notMem_maximalIdeal_smul_top e (ha ▸ h a)

/-- The property "no nonzero endomorphism vanishes at `z`" is invariant under isomorphism. -/
theorem not_vanishesAt_of_iso {K K' : W.Modules} (e : K ≅ K') {z : W}
    (h : ∀ V : K ⟶ K, V ≠ 0 → ¬ VanishesAt V z) (V' : K' ⟶ K') (hV' : V' ≠ 0) :
    ¬ VanishesAt V' z := fun hv =>
  h (e.hom ≫ V' ≫ e.inv)
    (fun h0 => hV' (by
      have h1 := congrArg (fun t => e.inv ≫ t ≫ e.hom) h0
      simpa using h1))
    ((hv.comp_right e.inv).comp_left e.hom)

end Stalk

/-! ### Line bundles of `Pic⁰` and their extensions -/

section Surface

open MonoidalCategory Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction PencilChart
open scoped CategoryTheory.MonObj

attribute [local instance] AlgebraicGeometry.modulesLinear

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A nonzero morphism between line bundles of `Pic⁰(X)` vanishes at no point**: the classes
agree, and the morphism is a nonzero constant times an isomorphism. -/
theorem not_vanishesAt_of_ne_zero (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (P P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    [Stacks.Ample.IsInvertibleModule X.left P'] (hp : cls P ∈ Faltings.picZero ℂ X)
    (hp' : cls P' ∈ Faltings.picZero ℂ X) (f : P ⟶ P') (hf : f ≠ 0) (x : X.left) :
    ¬ VanishesAt f x := by
  intro hv
  have hc : cls P = cls P' := by
    by_contra hne
    exact hf (KernelsPicZero.hom_eq_zero_of_cls_ne hdim hamp hNS P P' hp hp' hne f)
  obtain ⟨e⟩ := KernelsDet.nonempty_iso_of_cls_eq hc
  have h1 := PencilEndFibre.finrank_end_invertible P
  have hid : (𝟙 P : P ⟶ P) ≠ 0 := fun h0 => hf (by rw [← Category.id_comp f, h0, zero_comp])
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 P) hid).1 h1 (f ≫ e.inv)
  have hfe : f = a • e.hom := by
    rw [← Category.id_comp e.hom, ← Linear.smul_comp, ha, Category.assoc, e.inv_hom_id,
      Category.comp_id]
  have ha0 : a ≠ 0 := fun h0 => hf (by rw [hfe, h0, zero_smul])
  have he : e.hom = f ≫ (a⁻¹ • 𝟙 P') := by
    rw [hfe, Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul,
      inv_mul_cancel₀ ha0, one_smul]
  exact not_vanishesAt_of_surjective e.hom (bijective_stalkHom_of_isIso e.hom x).2
    (he ▸ hv.comp_right _)

/-- **Statement 1.** A nonzero endomorphism of an extension `0 → P → K → P' → 0` of two line
bundles of `Pic⁰(X)` vanishes at no point. -/
theorem not_vanishesAt_of_shortExact (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (K P P' : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    [Stacks.Ample.IsInvertibleModule X.left P'] (hp : cls P ∈ Faltings.picZero ℂ X)
    (hp' : cls P' ∈ Faltings.picZero ℂ X) (u : P ⟶ K) (π : K ⟶ P') (w : u ≫ π = 0)
    (hS : (ShortComplex.mk u π w).ShortExact) (W : K ⟶ K) (hW : W ≠ 0) (x : X.left) :
    ¬ VanishesAt W x := by
  intro hv
  have hmono : Mono u := hS.mono_f
  have hepi : Epi π := hS.epi_g
  obtain ⟨e'⟩ := nonempty_stalkEquiv P' x
  have : Module.Free (ringStalk X.left.sheaf x) (modStalk P' x) := Module.Free.of_equiv e'.symm
  obtain ⟨r, hr⟩ := exists_retraction u π w hS x
  have hπs := surjective_stalkHom π hepi x
  -- (1) `u ≫ W = 0`
  have h1 : (u ≫ W) ≫ π = 0 := by
    by_contra h
    refine not_vanishesAt_of_ne_zero hdim hamp hNS P P' hp hp' _ h x ?_
    rw [Category.assoc]
    exact (hv.comp_right π).comp_left u
  obtain ⟨a', ha'⟩ : ∃ a' : P ⟶ P, a' ≫ u = u ≫ W := ⟨_, hS.exact.lift_f (u ≫ W) h1⟩
  have ha0 : a' = 0 := by
    by_contra h
    refine not_vanishesAt_of_ne_zero hdim hamp hNS P P hp hp a' h x
      (VanishesAt.of_comp_retraction r hr ?_)
    rw [ha']
    exact hv.comp_left u
  have h2 : u ≫ W = 0 := by rw [← ha', ha0, zero_comp]
  -- (2) `W = π ≫ v ≫ u`
  obtain ⟨w', hw'⟩ : ∃ w' : P' ⟶ K, π ≫ w' = W := ⟨_, hS.exact.g_desc W h2⟩
  have h3 : w' ≫ π = 0 := by
    by_contra h
    refine not_vanishesAt_of_ne_zero hdim hamp hNS P' P' hp' hp' _ h x
      (VanishesAt.of_comp_surjective hπs ?_)
    rw [← Category.assoc, hw']
    exact hv.comp_right π
  obtain ⟨v, hv'⟩ : ∃ v : P' ⟶ P, v ≫ u = w' := ⟨_, hS.exact.lift_f w' h3⟩
  -- (3) `v = 0`, so `W = 0`
  have hv0 : v = 0 := by
    by_contra h
    refine not_vanishesAt_of_ne_zero hdim hamp hNS P' P hp' hp v h x
      (VanishesAt.of_comp_retraction r hr (VanishesAt.of_comp_surjective hπs ?_))
    rw [hv', hw']
    exact hv
  exact hW (by rw [← hw', ← hv', hv0, zero_comp, comp_zero])

/-! ### The kernels of the Lazarsfeld–Mukai pencil -/

/-- **Statement 2.** For the Lazarsfeld–Mukai pencil (`h⁰(A) = 2`), `φ ∉ ℂ q`, every `l` and a
nonzero `u : P ⟶ ker(φ - l q)` with `P ∈ Pic⁰(X)`: a nonzero endomorphism of `ker(φ - l q)`
vanishes at no point. -/
theorem not_vanishesAt_kernel_pencil
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hφ : ∀ c : ℂ, φ ≠ c • q) (l : ℂ)
    (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (u : P ⟶ kernel (φ - l • q)) (hu : u ≠ 0)
    (W : kernel (φ - l • q) ⟶ kernel (φ - l • q)) (hW : W ≠ 0) (x : X.left) :
    ¬ VanishesAt W x := by
  have hinv := isInvertibleModule_invL P
  have hpi : cls (invL X P) ∈ Faltings.picZero ℂ X := by rw [cls_invL]; exact neg_mem hp
  have h := KernelsDet.exists_shortExact_invL_of_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs
    h2 q φ hφ l P hp u hu
  exact not_vanishesAt_of_shortExact hdim hamp hNS _ P (invL X P) hp hpi u h.choose
    h.choose_spec.choose h.choose_spec.choose_spec W hW x

/-- **Statement 3, every `l`.** The chart at infinity: for `q ≠ 0`, `φ ∉ ℂ q`, every `l` and a
nonzero `u : P ⟶ ker(q - l φ)` with `P ∈ Pic⁰(X)`, a nonzero endomorphism of `ker(q - l φ)`
vanishes at no point. -/
theorem not_vanishesAt_kernel_pencil_infty
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (h2 : h0 (curveOf X L t) D = 2)
    (q φ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hq : q ≠ 0) (hφ : ∀ c : ℂ, φ ≠ c • q)
    (l : ℂ) (P : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left P]
    (hp : cls P ∈ Faltings.picZero ℂ X) (u : P ⟶ kernel (q - l • φ)) (hu : u ≠ 0)
    (W : kernel (q - l • φ) ⟶ kernel (q - l • φ)) (hW : W ≠ 0) (x : X.left) :
    ¬ VanishesAt W x :=
  not_vanishesAt_kernel_pencil hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 φ q
    (swap_hypotheses q φ hq hφ).2 l P hp u hu W hW x

/-- **Statement 3, `l = 0`.** The fibre at infinity of the pencil: `ker(q - 0 φ) = ker q ≅ 𝒪_X^m`
contains `𝒪_X`, so a nonzero endomorphism of it vanishes at no point. -/
theorem not_vanishesAt_kernel_pencil_infty_zero
    (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)]
    [IsCurve ℂ (curveOf X L t)]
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
    (W : kernel (q - (0 : ℂ) • φ) ⟶ kernel (q - (0 : ℂ) • φ)) (hW : W ≠ 0) (x : X.left) :
    ¬ VanishesAt W x := by
  obtain rfl : m = 2 :=
    eq_two_of_shortExact hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 j q w hS hq φ hφ
  have hmono : Mono j := hS.mono_f
  let i₀ : structureModule X.left ⟶ trivialSheaf X.left 2 :=
    SheafOfModules.ιFree (R := X.left.ringCatSheaf) (0 : Fin 2)
  have hi : i₀ ≫ Cofan.IsColimit.desc
      (SheafOfModules.isColimitFreeCofan (R := X.left.ringCatSheaf) (Fin 2))
      (fun _ => 𝟙 (structureModule X.left)) = 𝟙 _ :=
    Cofan.IsColimit.fac _ _ _
  have h1 := PencilEndFibre.finrank_end_invertible (structureModule X.left)
  have hid : 𝟙 (structureModule X.left) ≠ 0 := fun h0 => by
    have : Subsingleton (structureModule X.left ⟶ structureModule X.left) :=
      ⟨fun a b => by rw [← Category.id_comp a, ← Category.id_comp b, h0, zero_comp, zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  let u : structureModule X.left ⟶ kernel (q - (0 : ℂ) • φ) :=
    kernel.lift _ (i₀ ≫ j) (by rw [zero_smul, sub_zero, Category.assoc, w, comp_zero])
  have hu : u ≠ 0 := fun h0 => by
    have h4 : u ≫ kernel.ι (q - (0 : ℂ) • φ) = i₀ ≫ j := kernel.lift_ι _ _ _
    have h3 : i₀ ≫ j = 0 := by rw [← h4, h0, zero_comp]
    have h5 : i₀ = 0 := (cancel_mono j).1 (h3.trans zero_comp.symm)
    exact hid (hi.symm.trans ((congrArg (· ≫ _) h5).trans zero_comp))
  exact not_vanishesAt_kernel_pencil_infty hdim hamp n hn hh0 hNS t D K hKc s hD hs h2 q φ hq hφ
    0 (structureModule X.left) (KernelsDet.cls_unit ▸ zero_mem _) u hu W hW x

end Surface

end AbelianPetri.Spectral.SpectralLine
