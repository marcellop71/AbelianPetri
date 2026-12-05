/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.NoSections
import AbelianPetri.Spectral.PencilPointwise
import AbelianPetri.Spectral.SeesawReduced
import AbelianPetri.Spectral.LineCharts
import StacksFrontier.AlgebraicGeometry.PicardUFD.Affine
import StacksFrontier.AlgebraicGeometry.DeRham.ExteriorPowerPullback
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The family of kernels of the pencil, in the two charts of the line

Plan J, version 2, lemma C1. Setting of `PencilFamily.lean`: `φ, q : E → Q` on `X`, and on
`X × 𝔸¹ = fam X` the map `Ψ = p^*φ - T·p^*q` (`pencilFamily φ q`), whose kernel is the family
of the `K_l = ker(φ - l q)`. The project has no projective line. The family over `ℙ¹` is given
here as data over the two charts and the overlap:

* chart `l` (`l ≠ ∞`): `kernel (pencilFamily φ q)` on `fam X`;
* chart `l'` (`l ≠ 0`, `l' = 1/l`): `kernel (pencilFamilyInfty φ q)` on `fam X`, where
  `pencilFamilyInfty φ q = pencilFamily q φ = p^*q - S·p^*φ`. This is the negative of the map
  `S·p^*φ - p^*q` of the plan (`neg_pencilFamilyInfty`), so it has the same kernel; its fibre at
  `l' = 0` is `ker q`;
* overlap: `famGm X = X × 𝔾_m`, `𝔾_m = Spec ℂ[T, T⁻¹]` (`gm`), with the two open immersions
  `chart X (T 1)`, `chart X (T (-1)) : X × 𝔾_m → X × 𝔸¹` (`𝟙 × (l ↦ T)`, `𝟙 × (l' ↦ T⁻¹)`; on
  the line they are `Spec` of `chartZero ℂ`, `chartInf ℂ` of `LineCharts.lean`: `gmTo_T_one`,
  `gmTo_T_neg_one`), and the gluing isomorphism `glueIso` between the two pullbacks.

## Proved here

General part (`X` locally of finite type over `ℂ`, every `φ - l q` and every `q - l φ` onto):

* `free_stalk_kernel_pullback`, `isFiniteLocallyFreeOfRank_kernel_pullback`: for `p : Y → X`
  flat, `Y` locally Noetherian, `E` finite locally free and `ψ₀ : E → Q` onto with `ker ψ₀`
  finite locally free of rank `r`, the kernel of **every** epimorphism `Ψ : p^*E → p^*Q` is
  finite locally free of rank `r`. On stalks: `0 → (ker ψ₀)_x → E_x → Q_x → 0` is a free
  resolution of `Q_x`, it stays one after the flat base change `𝒪_{X,x} → 𝒪_{Y,y}`
  (`Scheme.Modules.pullbackStalkEquiv`), and Schanuel's lemma compares it with
  `0 → (ker Ψ)_y → (p^*E)_y → (p^*Q)_y → 0` (`nonempty_prod_equiv_of_exact`,
  `free_and_finrank_of_exact_baseChange`).
* `isFiniteLocallyFreeOfRank_kernel_pencilFamily`: so `ker Ψ` is finite locally free of rank
  `r` on `X × 𝔸¹`.
* Base change: `isKernelPullback` (for every cartesian square over `𝔸¹`, `j^*(ker Ψ)` is the
  kernel of `j^*Ψ`), `pullback_pencilFamily` (`j^*Ψ` is `g^*φ - u·g^*q` with `u = j^♯ T`,
  `pencilOn`), `isKernelChart`. Fibres: `kerFibreIso_hom_ι` (compatibility of
  `PencilFamily.kerFibreIso` with the inclusions in `E`), `inftyFibreIso`
  (`s_0^* ker Ψ_∞ ≅ ker q`), `inftyFibreIsoOfShortExact` (`≅ T` on `0 → T → E → Q → 0`, so
  `𝒪_X^m` on the canonical sequence), with their compatibilities.
* Gluing: `glueIsoOf` (two maps `j₀, j₁ : W → X × 𝔸¹` over the same `g : W → X` with
  `j₀^♯ T · j₁^♯ T = 1`), `glueIso` (the case `W = X × 𝔾_m`) and `glueIso_hom_comp`: the
  isomorphism commutes with the inclusions of both sides in `pr^*E`. Pointwise form:
  `kernelSwapIso : ker(φ - l q) ≅ ker(q - l⁻¹ φ)` for `l ≠ 0`.
* `nonempty_iso_unit_of_fibreSection`: an invertible sheaf on `X × 𝔸¹` (`X` proper,
  geometrically integral, with a point) that is trivial on every `X × {l}` is trivial (seesaw
  over the reduced base `𝔸¹`, `SeesawReduced.lean`, and `Pic 𝔸¹ = 0`).

For the Lazarsfeld–Mukai pencil (`E = E_{C,A}`, `Q = i_*(A^∨ ⊗ K_C)`, `q ≠ 0`, `φ ∉ ℂ q`):

* `epi_pencil_charts`: every `φ - l q` and every `q - l φ` is onto;
* `pencilChart_lmE`: both kernels are finite locally free of rank `h⁰(A)` (`= 2` for a pencil
  with `h⁰ = 2`) and flat over `𝔸¹`, their fibres are `ker(φ - l q)`, `ker(q - l' φ)` and
  `ker q` at `l' = 0`, and they are glued over `X × 𝔾_m`;
* `nonempty_det_kernel_pencilFamily_iso_unit`, `nonempty_det_kernel_pencilFamilyInfty_iso_unit`:
  the determinant (`⋀^{h⁰(A)}`) of each of the two kernels is trivial.

## Not proved here

* No scheme `X × ℙ¹` and no sheaf on it: C1 is given chart by chart. In particular
  `det F ≅ 𝒪` is proved on each chart separately, and it is **not** proved that the two
  trivialisations agree over `X × 𝔾_m` up to a constant (that is, that `det F` is `𝒪` and not
  `pr^*𝒪(d)`, `d ≠ 0`, on `X × ℙ¹`).
* The rank is `h⁰(A)`, the number of sections of the pencil, as everywhere in the project
  (`KernelsChiZero.pencil_kernel`); "rank 2" is the case `h⁰(A) = 2`.
* That `ker q ≅ 𝒪_X^m` is used only through a given short exact sequence
  (`inftyFibreIsoOfShortExact`); the canonical sequence itself is `KernelsChiZero`.
* Nothing on endomorphisms of the family (C3) or on its restriction to `x × ℙ¹` (C2).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk
open scoped TensorProduct

namespace AbelianPetri.Spectral.PencilChart

open PencilFamily Stacks.RegularSequence

attribute [local instance] AlgebraicGeometry.modulesLinear

section Algebra

variable {R : Type*} [CommRing R] {K E Q J F : Type*} [AddCommGroup K] [Module R K]
  [AddCommGroup E] [Module R E] [iQa : AddCommGroup Q] [iQ : Module R Q]
  [iJa : AddCommGroup J] [iJ : Module R J] [iFa : AddCommGroup F] [iF : Module R F]

/-- **Schanuel's lemma, with the isomorphism.** If `0 → K → E → Q → 0` and `0 → J → F → Q → 0`
are exact with `E`, `F` projective, then `K ⊕ F ≅ J ⊕ E` (both are the fibre product
`E ×_Q F`). `KernelsLocallyFree.projective_of_exact` is the consequence for projectivity. -/
theorem nonempty_prod_equiv_of_exact [Module.Projective R E] [Module.Projective R F]
    {ι : K →ₗ[R] E} {ψ : E →ₗ[R] Q} (h₁ : Function.Exact ι ψ)
    (hι : Function.Injective ι) (hψ : Function.Surjective ψ) {j : J →ₗ[R] F} {q : F →ₗ[R] Q}
    (h₂ : Function.Exact j q) (hj : Function.Injective j) (hq : Function.Surjective q) :
    Nonempty ((K × F) ≃ₗ[R] (J × E)) := by
  let P := LinearMap.ker (ψ ∘ₗ LinearMap.fst R E F - q ∘ₗ LinearMap.snd R E F)
  have hmem : ∀ v : E × F, v ∈ P ↔ ψ v.1 = q v.2 := fun v => by
    simp [P, sub_eq_zero]
  let πF : P →ₗ[R] F := LinearMap.snd R E F ∘ₗ P.subtype
  let πE : P →ₗ[R] E := LinearMap.fst R E F ∘ₗ P.subtype
  let iK : K →ₗ[R] P := LinearMap.codRestrict P (LinearMap.inl R E F ∘ₗ ι) fun k => by
    rw [hmem]; simp [h₁.apply_apply_eq_zero]
  let iJ : J →ₗ[R] P := LinearMap.codRestrict P (LinearMap.inr R E F ∘ₗ j) fun k => by
    rw [hmem]; simp [h₂.apply_apply_eq_zero]
  have hK : Function.Exact iK πF := by
    rintro ⟨⟨e, f⟩, he⟩
    constructor
    · intro hp
      have hf : f = 0 := hp
      subst hf
      have h0 : ψ e = 0 := by simpa using (hmem _).1 he
      obtain ⟨k, rfl⟩ := (h₁ e).1 h0
      exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩
      rw [← hk]
      rfl
  have hJ : Function.Exact iJ πE := by
    rintro ⟨⟨e, f⟩, he⟩
    constructor
    · intro hp
      have he0 : e = 0 := hp
      subst he0
      have h0 : q f = 0 := by simpa using ((hmem _).1 he).symm
      obtain ⟨k, rfl⟩ := (h₂ f).1 h0
      exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩
      rw [← hk]
      rfl
  have hiK : Function.Injective iK := fun a b h => hι (congrArg (fun p : P => p.1.1) h)
  have hiJ : Function.Injective iJ := fun a b h => hj (congrArg (fun p : P => p.1.2) h)
  have hπF : Function.Surjective πF := fun f => by
    obtain ⟨e, he⟩ := hψ (q f)
    exact ⟨⟨(e, f), (hmem _).2 he⟩, rfl⟩
  have hπE : Function.Surjective πE := fun e => by
    obtain ⟨f, hf⟩ := hq (ψ e)
    exact ⟨⟨(e, f), (hmem _).2 hf.symm⟩, rfl⟩
  obtain ⟨lF, hlF⟩ := Module.projective_lifting_property πF LinearMap.id hπF
  obtain ⟨lE, hlE⟩ := Module.projective_lifting_property πE LinearMap.id hπE
  let SK := hK.splitSurjectiveEquiv hiK ⟨lF, hlF⟩
  let SJ := hJ.splitSurjectiveEquiv hiJ ⟨lE, hlE⟩
  exact ⟨SK.1.symm.trans SJ.1⟩

variable {S : Type*} [CommRing S] [iA : Algebra R S] {K' E' Q' : Type*}
  [iKa : AddCommGroup K'] [iK : Module S K'] [iEa : AddCommGroup E'] [iE : Module S E']
  [iQa' : AddCommGroup Q'] [iQ' : Module S Q']

/-- **Schanuel after a flat base change.** `R → S` flat, `S` local Noetherian;
`0 → J → F → Q → 0` a resolution of the `R`-module `Q` by finite free modules, and
`0 → K' → E' → Q' → 0` exact over `S` with `E'` finite free and `Q' ≅ S ⊗_R Q`. Then `K'` is
free and `rk K' + rk F = rk J + rk E'`. The module structures are explicit arguments because
the stalks of sheaves of modules carry theirs through unification, not instance search. -/
theorem free_and_finrank_of_exact_baseChange (_ : Module.Flat R S) (_ : IsLocalRing S)
    (_ : IsNoetherianRing S) (_ : Nontrivial R)
    (_ : Module.Finite S E') (_ : Module.Free S E') (_ : Module.Free R J) (_ : Module.Finite R J)
    (_ : Module.Free R F) (_ : Module.Finite R F)
    {ι : K' →ₗ[S] E'} {ψ : E' →ₗ[S] Q'} (h₁ : Function.Exact ι ψ)
    (hι : Function.Injective ι) (hψ : Function.Surjective ψ) {j : J →ₗ[R] F} {q : F →ₗ[R] Q}
    (h₂ : Function.Exact j q) (hj : Function.Injective j) (hq : Function.Surjective q)
    (e : Q' ≃ₗ[S] S ⊗[R] Q) :
    Module.Free S K' ∧ Module.finrank S K' + Module.finrank R F =
      Module.finrank R J + Module.finrank S E' := by
  have h₂' : Function.Exact (j.baseChange S) (e.symm.toLinearMap ∘ₗ q.baseChange S) := by
    intro v
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm.map_eq_zero_iff]
    have := lTensor_exact S h₂ hq v
    simpa only [LinearMap.baseChange_eq_lTensor] using this
  have hj' : Function.Injective (j.baseChange S) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap j hj
  have hq' : Function.Surjective (e.symm.toLinearMap ∘ₗ q.baseChange S) := by
    refine e.symm.surjective.comp ?_
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective S hq
  obtain ⟨eq⟩ := nonempty_prod_equiv_of_exact h₁ hι hψ h₂' hj' hq'
  have : Module.Finite S K' := Module.Finite.of_injective ι hι
  have hP : Module.Projective S (K' × S ⊗[R] F) := Module.Projective.of_equiv eq.symm
  have : Module.Projective S K' :=
    Module.Projective.of_split (LinearMap.inl S K' (S ⊗[R] F))
      (LinearMap.fst S K' (S ⊗[R] F)) (by ext; simp)
  have hfree : Module.Free S K' := Module.free_of_flat_of_isLocalRing
  refine ⟨hfree, ?_⟩
  have h := eq.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_baseChange,
    Module.finrank_baseChange] at h
  exact h

end Algebra

section Geometry

variable {X Y : Scheme.{0}} (p : Y ⟶ X)

theorem free_stalk_kernel_pullback [Flat p] [IsLocallyNoetherian Y] {E Q : X.Modules}
    (ψ₀ : E ⟶ Q) [Epi ψ₀] (hE : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E)
    (hK₀ : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel ψ₀))
    (Ψ : (Scheme.Modules.pullback p).obj E ⟶ (Scheme.Modules.pullback p).obj Q) [Epi Ψ]
    (y : Y) :
    Module.Free (ringStalk Y.sheaf y) (modStalk (kernel Ψ) y) ∧
      Module.finrank (ringStalk Y.sheaf y) (modStalk (kernel Ψ) y) =
        Module.finrank (ringStalk X.sheaf (p y)) (modStalk (kernel ψ₀) (p y)) := by
  have hEx := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree E (hM := hE) (p y)
  have hKx := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree (kernel ψ₀)
    (hM := hK₀)
    (p y)
  have h₁ := KernelsLocallyFree.stalk_exact (kernel.ι Ψ) Ψ (kernel.condition Ψ)
    (ShortComplex.exact_kernel Ψ) y
  have h₂ := KernelsLocallyFree.stalk_exact (kernel.ι ψ₀) ψ₀ (kernel.condition ψ₀)
    (ShortComplex.exact_kernel ψ₀) (p y)
  obtain ⟨hf, hr⟩ := free_and_finrank_of_exact_baseChange (R := ringStalk X.sheaf (p y))
    (S := ringStalk Y.sheaf y) (iA := (p.stalkMap y).hom.toAlgebra) (iQa := _) (iQ := _)
    (iJa := _) (iJ := _)
    (iFa := _) (iF := _) (iKa := _) (iK := _) (iEa := _) (iE := _) (iQa' := _) (iQ' := _)
    (ι := stalkHom (kernel.ι Ψ) y) (ψ := stalkHom Ψ y)
    (j := stalkHom (kernel.ι ψ₀) (p y)) (q := stalkHom ψ₀ (p y))
    (Flat.stalkMap p y) (inferInstanceAs (IsLocalRing (Y.presheaf.stalk y)))
    (inferInstanceAs (IsNoetherianRing (Y.presheaf.stalk y)))
    (inferInstanceAs (Nontrivial (X.presheaf.stalk (p y))))
    (Stacks.StalkFreeBridge.finite_stalk_pullback p E y hEx.2)
    (Stacks.StalkFreeBridge.free_stalk_pullback p E y hEx.1) hKx.1 hKx.2 hEx.1 hEx.2 h₁
    (injective_stalkHom _ inferInstance y)
    (surjective_stalkHom Ψ inferInstance y) h₂ (injective_stalkHom _ inferInstance (p y))
    (surjective_stalkHom ψ₀ inferInstance (p y)) (Scheme.Modules.pullbackStalkEquiv p Q y)
  refine ⟨hf, ?_⟩
  have h3 : Module.finrank (ringStalk Y.sheaf y)
      (modStalk ((Scheme.Modules.pullback p).obj E) y) =
      Module.finrank (ringStalk X.sheaf (p y)) (modStalk E (p y)) :=
    Stacks.StalkFreeBridge.finrank_stalk_pullback p E y (p y) rfl hEx.1
  have hr' : Module.finrank (ringStalk Y.sheaf y) (modStalk (kernel Ψ) y) +
      Module.finrank (ringStalk X.sheaf (p y)) (modStalk E (p y)) =
      Module.finrank (ringStalk X.sheaf (p y)) (modStalk (kernel ψ₀) (p y)) +
        Module.finrank (ringStalk Y.sheaf y)
          (modStalk ((Scheme.Modules.pullback p).obj E) y) := hr
  omega

end Geometry

section Sheaf

variable {X Y : Scheme.{0}} (p : Y ⟶ X)

open AlgebraicGeometry.Scheme.Modules in
theorem isFiniteLocallyFreeOfRank_kernel_pullback [Flat p] [IsLocallyNoetherian Y]
    {E Q : X.Modules} [E.IsCoherent] [Q.IsCoherent] (ψ₀ : E ⟶ Q) [Epi ψ₀]
    (hE : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E) (r : ℕ)
    (hK₀ : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (kernel ψ₀) r)
    (Ψ : (Scheme.Modules.pullback p).obj E ⟶ (Scheme.Modules.pullback p).obj Q) [Epi Ψ] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (kernel Ψ) r := by
  have hK₀f : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel ψ₀) :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (kernel ψ₀) r
  have := isCoherent_pullback p E
  have := isCoherent_pullback p Q
  have hKc : (kernel Ψ).IsCoherent := CoherentAbelian.isCoherent_kernel Ψ
  have hKp : (kernel Ψ).IsFinitePresentation :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' _
  have hst := fun y => free_stalk_kernel_pullback p ψ₀ hE hK₀f Ψ y
  have htfae := (Scheme.Modules.flat_finitePresentation_locallyFree_fiberRank_tfae
    (kernel Ψ)).out 2 4
  have hfl : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel Ψ) :=
    htfae.mp ⟨hKp, fun y => (hst y).1⟩
  have hft : (kernel Ψ).IsFiniteType := Stacks.FiniteLocallyFree.isFiniteType (kernel Ψ)
  have hft₀ : (kernel ψ₀).IsFiniteType := Stacks.FiniteLocallyFree.isFiniteType (kernel ψ₀)
  have hconst : ∀ y : Y, fiberRank (kernel Ψ) y = r := fun y => by
    have h0 := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree (kernel ψ₀)
      (hM := hK₀f) (p y)
    rw [fiberRank_eq_finrank_stalk (kernel Ψ) y (hst y).1]
    refine (hst y).2.trans ?_
    rw [← fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank (kernel ψ₀) r (hF := hK₀) (p y),
      fiberRank_eq_finrank_stalk (kernel ψ₀) (p y) h0.1]
    rfl
  have hres : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((kernel Ψ).restrict (⊤ : Y.Opens).ι) r :=
    isFiniteLocallyFreeOfRank_restrict_of_fiberRank_eq (kernel Ψ) (h := hfl) ⊤ r fun y _ => hconst y
  have htop : IsFiniteLocallyFreeOfRank (kernel Ψ) r :=
    isFiniteLocallyFreeOfRank_of_iSup_eq_top (ι := PUnit.{1}) (fun _ => (⊤ : Y.Opens))
      (by simp) fun _ => (isFiniteLocallyFreeOfRank_iff _ r).2 hres
  exact (isFiniteLocallyFreeOfRank_iff (kernel Ψ) r).1 htop

end Sheaf

section Cat

variable {C : Type*} [Category C] [HasZeroMorphisms C]

/-- **Transport of a kernel.** If `ι` is a kernel of `f`, `eA : A ≅ A'`, and a map `k` into
`A` is killed by `f` exactly when `k ≫ eA.hom` is killed by `f'`, then `ι ≫ eA.hom` is a kernel
of `f'`. -/
noncomputable def isKernelTransport {A A' B B' K : C} {f : A ⟶ B} {f' : A' ⟶ B'} (eA : A ≅ A')
    (hk : ∀ {Z : C} (k : Z ⟶ A), k ≫ f = 0 ↔ (k ≫ eA.hom) ≫ f' = 0)
    {ι : K ⟶ A} {w : ι ≫ f = 0} (hι : IsLimit (KernelFork.ofι ι w)) :
    IsLimit (KernelFork.ofι (f := f') (ι ≫ eA.hom) ((hk ι).1 w)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {Z} k hk' => hι.lift (KernelFork.ofι (k ≫ eA.inv) ((hk _).2 (by simpa using hk'))))
    (fun {Z} k hk' => by
      have := hι.fac (KernelFork.ofι (k ≫ eA.inv) ((hk _).2 (by simpa using hk')))
        WalkingParallelPair.zero
      simp only [Fork.ofι_pt, Fork.ofι_π_app] at this
      rw [← Category.assoc, this, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (fun {Z} k hk' m hm => by
      apply Fork.IsLimit.hom_ext hι
      have := hι.fac (KernelFork.ofι (k ≫ eA.inv) ((hk _).2 (by simpa using hk')))
        WalkingParallelPair.zero
      simp only [Fork.ofι_pt, Fork.ofι_π_app] at this
      simp only [Fork.ofι_pt, Fork.ι_ofι]
      rw [this, ← hm, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])

end Cat

section Smul

variable {W : Scheme.{0}}

theorem globalSmulCenter_mul_app (r r' : Γ(W, ⊤)) (M : W.Modules) :
    (globalSmulCenter W r).app M ≫ (globalSmulCenter W r').app M =
      (globalSmulCenter W (r' * r)).app M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  rw [globalSmulCenter_app_app, map_mul, mul_smul]
  rfl

theorem globalSmulCenter_one_app (M : W.Modules) : (globalSmulCenter W 1).app M = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  rw [globalSmulCenter_app_app, map_one, one_smul]
  rfl

end Smul

variable {X : Over (Spec (.of ℂ))} {E Q : X.left.Modules}

/-- **The pencil with a function as parameter**: for `g : W → X` and `u ∈ Γ(W, 𝒪_W)`, the map
`g^*φ - u·g^*q : g^*E → g^*Q`. `pencilFamily φ q` is the case `g = p`, `u = T`. -/
noncomputable def pencilOn {W : Scheme.{0}} (g : W ⟶ X.left) (u : Γ(W, ⊤)) (φ q : E ⟶ Q) :
    (Scheme.Modules.pullback g).obj E ⟶ (Scheme.Modules.pullback g).obj Q :=
  (Scheme.Modules.pullback g).map φ -
    (globalSmulCenter W u).app _ ≫ (Scheme.Modules.pullback g).map q

/-- **The pullback of `Ψ` along any `j : W → X × 𝔸¹`** is `g^*φ - (j^♯ T)·g^*q`, up to an
isomorphism `ε : j^* p^* ≅ g^*` (any one). `PencilFamily.pullback_pencilFamily_comp` is the
case where `j^♯ T` comes from `X`. -/
theorem pullback_pencilFamily (φ q : E ⟶ Q) {W : Scheme.{0}} (j : W ⟶ fam X) (g : W ⟶ X.left)
    (ε : Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback j ≅
      Scheme.Modules.pullback g) :
    (Scheme.Modules.pullback j).map (pencilFamily φ q) ≫ ε.hom.app Q =
      ε.hom.app E ≫ pencilOn g (j.appTop.hom (coordT X)) φ q := by
  have nφ := ε.hom.naturality φ
  have nq := ε.hom.naturality q
  simp only [Functor.comp_map] at nφ nq
  rw [pencilFamily, pencilOn, Functor.map_sub, Functor.map_comp,
    pullback_map_globalSmulCenter,
    Preadditive.sub_comp, Preadditive.comp_sub, nφ, Category.assoc, nq]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact ((globalSmulCenter W _).naturality _).symm

theorem pencilOn_swap {W : Scheme.{0}} (g : W ⟶ X.left) {u v : Γ(W, ⊤)} (huv : u * v = 1)
    (φ q : E ⟶ Q) :
    pencilOn g v q φ = -((globalSmulCenter W v).app _ ≫ pencilOn g u φ q) := by
  rw [pencilOn, pencilOn, Preadditive.comp_sub, ← Category.assoc, globalSmulCenter_mul_app,
    huv, globalSmulCenter_one_app, Category.id_comp, neg_sub]

theorem comp_pencilOn_eq_zero_iff {W : Scheme.{0}} (g : W ⟶ X.left) {u v : Γ(W, ⊤)}
    (huv : u * v = 1) (φ q : E ⟶ Q) {Z : W.Modules} (k : Z ⟶ (Scheme.Modules.pullback g).obj E) :
    k ≫ pencilOn g u φ q = 0 ↔ k ≫ pencilOn g v q φ = 0 := by
  have key : ∀ {u v : Γ(W, ⊤)} (_ : u * v = 1) (φ q : E ⟶ Q), k ≫ pencilOn g u φ q = 0 →
      k ≫ pencilOn g v q φ = 0 := by
    intro u v huv φ q h0
    have n : k ≫ (globalSmulCenter W v).app _ = (globalSmulCenter W v).app Z ≫ k :=
      (globalSmulCenter W v).naturality k
    rw [pencilOn_swap g huv, Preadditive.comp_neg, neg_eq_zero, ← Category.assoc, n,
      Category.assoc, h0, comp_zero]
  exact ⟨key huv φ q, key (by rwa [mul_comm]) q φ⟩

section BaseChange

variable [LocallyOfFiniteType X.hom]

/-- **Base change of the kernel.** For a cartesian square `W = (X × 𝔸¹) ×_{𝔸¹} B`, the pullback
of `ker Ψ → p^*E` to `W` is a kernel of the pullback of `Ψ`: `p^*Q` is flat over `𝔸¹`. -/
noncomputable def isKernelPullback [E.IsQuasicoherent] [Q.IsQuasicoherent] (hQ : Q.IsFiniteType)
    (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) {W B : Scheme.{0}} {j : W ⟶ fam X}
    {π : W ⟶ B} {b : B ⟶ aff1} (sq : IsPullback j π (famA X) b) :
    IsLimit (KernelFork.ofι (f := (Scheme.Modules.pullback j).map (pencilFamily φ q))
      ((Scheme.Modules.pullback j).map (kernel.ι (pencilFamily φ q)))
      (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero])) :=
  let S := ShortComplex.mk (kernel.ι (pencilFamily φ q)) (pencilFamily φ q) (kernel.condition _)
  have hS : S.ShortExact := shortExact_pencilFamily hQ φ q h
  have : Mono (S.map (Scheme.Modules.pullback j)).f :=
    Scheme.Modules.mono_pullback_map_of_shortExact_of_isFlatOver sq hS
      (isFlatOver_pullback_famX Q)
  have hex := hS.exact.map_of_epi_of_preservesCokernel
    (Scheme.Modules.pullback j) hS.epi_g inferInstance
  hex.fIsKernel

end BaseChange

section Glue

theorem comp_pullback_pencilFamily_eq_zero_iff (φ q : E ⟶ Q) {W : Scheme.{0}} (j : W ⟶ fam X)
    (g : W ⟶ X.left)
    (ε : Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback j ≅
      Scheme.Modules.pullback g) {Z : W.Modules}
    (k : Z ⟶ (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback (famX X)).obj E)) :
    k ≫ (Scheme.Modules.pullback j).map (pencilFamily φ q) = 0 ↔
      (k ≫ ε.hom.app E) ≫ pencilOn g (j.appTop.hom (coordT X)) φ q = 0 := by
  rw [Category.assoc, ← pullback_pencilFamily φ q j g ε, ← Category.assoc]
  exact ⟨fun h => by rw [h, zero_comp], fun h => by
    have := congrArg (· ≫ ε.inv.app Q) h
    simpa using this⟩

variable [LocallyOfFiniteType X.hom] [E.IsQuasicoherent] [Q.IsQuasicoherent]

/-- The pullback of the kernel family, in `g^*E`, is the kernel of `pencilOn`. -/
noncomputable def isKernelChart (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) {W B : Scheme.{0}} {j : W ⟶ fam X}
    {π : W ⟶ B} {b : B ⟶ aff1} (sq : IsPullback j π (famA X) b) (g : W ⟶ X.left)
    (ε : Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback j ≅
      Scheme.Modules.pullback g) :
    IsLimit (KernelFork.ofι (f := pencilOn g (j.appTop.hom (coordT X)) φ q)
      ((Scheme.Modules.pullback j).map (kernel.ι (pencilFamily φ q)) ≫ ε.hom.app E)
      ((comp_pullback_pencilFamily_eq_zero_iff φ q j g ε _).1
        (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero]))) :=
  isKernelTransport (ε.app E) (fun k => comp_pullback_pencilFamily_eq_zero_iff φ q j g ε k)
    (isKernelPullback hQ φ q h sq)

/-- **The gluing isomorphism, general form.** Let `j₀, j₁ : W → X × 𝔸¹` be base changes of maps
to `𝔸¹`, both over `g : W → X`, with `j₀^♯ T · j₁^♯ T = 1`. Then `j₀^* ker(p^*φ - T p^*q)` and
`j₁^* ker(p^*q - T p^*φ)` are isomorphic: in `g^*E` both are the kernel of `g^*φ - u g^*q`,
`u = j₀^♯ T`. -/
noncomputable def glueIsoOf (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) {W B₀ B₁ : Scheme.{0}}
    {j₀ j₁ : W ⟶ fam X} {π₀ : W ⟶ B₀} {b₀ : B₀ ⟶ aff1} {π₁ : W ⟶ B₁} {b₁ : B₁ ⟶ aff1}
    (sq₀ : IsPullback j₀ π₀ (famA X) b₀) (sq₁ : IsPullback j₁ π₁ (famA X) b₁) (g : W ⟶ X.left)
    (ε₀ : Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback j₀ ≅
      Scheme.Modules.pullback g)
    (ε₁ : Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback j₁ ≅
      Scheme.Modules.pullback g)
    (huv : j₀.appTop.hom (coordT X) * j₁.appTop.hom (coordT X) = 1) :
    (Scheme.Modules.pullback j₀).obj (kernel (pencilFamily φ q)) ≅
      (Scheme.Modules.pullback j₁).obj (kernel (pencilFamily q φ)) :=
  (isKernelChart hQ φ q h sq₀ g ε₀).conePointUniqueUpToIso
    (isKernelTransport (Iso.refl _)
      (fun k => by
        rw [Iso.refl_hom, Category.comp_id]
        exact comp_pencilOn_eq_zero_iff g (by rwa [mul_comm]) q φ k)
      (isKernelChart hQ q φ h' sq₁ g ε₁))

theorem glueIsoOf_hom_comp (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) {W B₀ B₁ : Scheme.{0}}
    {j₀ j₁ : W ⟶ fam X} {π₀ : W ⟶ B₀} {b₀ : B₀ ⟶ aff1} {π₁ : W ⟶ B₁} {b₁ : B₁ ⟶ aff1}
    (sq₀ : IsPullback j₀ π₀ (famA X) b₀) (sq₁ : IsPullback j₁ π₁ (famA X) b₁) (g : W ⟶ X.left)
    (ε₀ : Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback j₀ ≅
      Scheme.Modules.pullback g)
    (ε₁ : Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback j₁ ≅
      Scheme.Modules.pullback g)
    (huv : j₀.appTop.hom (coordT X) * j₁.appTop.hom (coordT X) = 1) :
    (glueIsoOf hQ φ q h h' sq₀ sq₁ g ε₀ ε₁ huv).hom ≫
        (Scheme.Modules.pullback j₁).map (kernel.ι (pencilFamily q φ)) ≫ ε₁.hom.app E =
      (Scheme.Modules.pullback j₀).map (kernel.ι (pencilFamily φ q)) ≫ ε₀.hom.app E := by
  have := IsLimit.conePointUniqueUpToIso_hom_comp (isKernelChart hQ φ q h sq₀ g ε₀)
    (isKernelTransport (Iso.refl _)
      (fun k => by
        rw [Iso.refl_hom, Category.comp_id]
        exact comp_pencilOn_eq_zero_iff g (by rwa [mul_comm]) q φ k)
      (isKernelChart hQ q φ h' sq₁ g ε₁)) WalkingParallelPair.zero
  simpa [glueIsoOf] using this

end Glue

section Gm

open LaurentPolynomial

/-- `𝔾_m = Spec ℂ[T, T⁻¹]`. -/
noncomputable abbrev gm : Scheme.{0} := Spec (.of (LaurentPolynomial ℂ))

/-- Its structure map. -/
noncomputable abbrev gmStr : gm ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ)))

/-- The map `𝔾_m → 𝔸¹` with `T ↦ a`, for `a` a Laurent polynomial. -/
noncomputable abbrev gmTo (a : LaurentPolynomial ℂ) : gm ⟶ aff1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval a : Polynomial ℂ →ₐ[ℂ] _).toRingHom)

theorem gmTo_aff1Str (a : LaurentPolynomial ℂ) : gmTo a ≫ aff1Str = gmStr := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp

/-- `gmTo (T 1)` is `Spec` of `chartZero` of `LineCharts.lean`. -/
theorem gmTo_T_one : gmTo (T 1) = Spec.map (CommRingCat.ofHom (chartZero ℂ)) := by
  refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_))
  · simp
  · simp

/-- `gmTo (T (-1))` is `Spec` of `chartInf` of `LineCharts.lean`. -/
theorem gmTo_T_neg_one : gmTo (T (-1)) = Spec.map (CommRingCat.ofHom (chartInf ℂ)) := by
  refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_))
  · simp
  · simp

variable (X : Over (Spec (.of ℂ)))

/-- `X × 𝔾_m`. -/
noncomputable abbrev famGm : Scheme.{0} := pullback X.hom gmStr

/-- The projection `X × 𝔾_m → X`. -/
noncomputable abbrev famGmX : famGm X ⟶ X.left := pullback.fst X.hom gmStr

/-- The projection `X × 𝔾_m → 𝔾_m`. -/
noncomputable abbrev famGmA : famGm X ⟶ gm := pullback.snd X.hom gmStr

/-- `𝟙 × (T ↦ a) : X × 𝔾_m → X × 𝔸¹`. -/
noncomputable def chart (a : LaurentPolynomial ℂ) : famGm X ⟶ fam X :=
  pullback.lift (famGmX X) (famGmA X ≫ gmTo a) (by
    rw [Category.assoc, gmTo_aff1Str, pullback.condition])

variable {X}

@[reassoc (attr := simp)]
theorem chart_famX (a : LaurentPolynomial ℂ) : chart X a ≫ famX X = famGmX X :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem chart_famA (a : LaurentPolynomial ℂ) : chart X a ≫ famA X = famGmA X ≫ gmTo a :=
  pullback.lift_snd _ _ _

theorem isPullback_chart (a : LaurentPolynomial ℂ) :
    IsPullback (chart X a) (famGmA X) (famA X) (gmTo a) := by
  have hr : IsPullback (famX X) (famA X) X.hom aff1Str := IsPullback.of_hasPullback _ _
  refine IsPullback.of_right ?_ (chart_famA a) hr
  rw [chart_famX, gmTo_aff1Str]
  exact IsPullback.of_hasPullback _ _

/-- `(𝟙 × a)^♯ T = a`. -/
theorem appTop_chart_coordT (a : LaurentPolynomial ℂ) :
    (chart X a).appTop.hom (coordT X) =
      (famGmA X).appTop.hom ((Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))).inv.hom a) := by
  have h1 := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Polynomial.aeval a : Polynomial ℂ →ₐ[ℂ] _).toRingHom)
  have h2 := congrArg (fun k => k.hom Polynomial.X) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at h2
  have h3 : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)),
      (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := by
    intro A B C f g x
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [coordT, ← h3, chart_famA, h3]
  exact congrArg _ h2.symm

theorem appTop_chart_mul (a b : LaurentPolynomial ℂ) (hab : a * b = 1) :
    (chart X a).appTop.hom (coordT X) * (chart X b).appTop.hom (coordT X) = 1 := by
  rw [appTop_chart_coordT, appTop_chart_coordT, ← map_mul, ← map_mul, hab, map_one, map_one]

variable (X) in
/-- `(𝟙 × a)^* p^* ≅ pr^*` on `X × 𝔾_m`. -/
noncomputable def chartPullbackIso (a : LaurentPolynomial ℂ) :
    Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback (chart X a) ≅
      Scheme.Modules.pullback (famGmX X) :=
  Scheme.Modules.pullbackComp (chart X a) (famX X) ≪≫
    Scheme.Modules.pullbackCongr (chart_famX a)

instance : IsOpenImmersion (gmTo (T 1)) := by
  have h : (Polynomial.aeval (T 1 : LaurentPolynomial ℂ) : Polynomial ℂ →ₐ[ℂ] _).toRingHom =
      algebraMap (Polynomial ℂ) (LaurentPolynomial ℂ) := by
    ext x <;> simp [LaurentPolynomial.algebraMap_eq_toLaurent]
  rw [gmTo, h]
  exact IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial ℂ)

instance : IsOpenImmersion (chart X (T 1)) :=
  MorphismProperty.of_isPullback (isPullback_chart (T 1)).flip inferInstance

instance : IsOpenImmersion (gmTo (T (-1))) := by
  have h : gmTo (T (-1)) =
      Spec.map (invert (R := ℂ)).toRingEquiv.toCommRingCatIso.hom ≫ gmTo (T 1) := by
    rw [← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_))
    · simp
    · simp
  rw [h]
  infer_instance

instance : IsOpenImmersion (chart X (T (-1))) :=
  MorphismProperty.of_isPullback (isPullback_chart (T (-1))).flip inferInstance

end Gm

section Charts

open LaurentPolynomial

variable {X : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] {E Q : X.left.Modules}

/-- **The family of kernels is finite locally free on `X × 𝔸¹`**, of rank `r`, when `E` is
finite locally free and some epimorphism `ψ₀ : E → Q` has a kernel finite locally free of
rank `r`. -/
theorem isFiniteLocallyFreeOfRank_kernel_pencilFamily [E.IsCoherent] [Q.IsCoherent]
    (hE : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (ψ₀ : E ⟶ Q) [Epi ψ₀] (r : ℕ)
    (hK₀ : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (kernel ψ₀) r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (kernel (pencilFamily φ q)) r := by
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  have hQ := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    Q).2
  have := epi_pencilFamily hQ φ q h
  exact isFiniteLocallyFreeOfRank_kernel_pullback (famX X) ψ₀ hE r hK₀ (pencilFamily φ q)

/-- **The chart at infinity**: `Ψ_∞ = p^*q - S·p^*φ` on `X × 𝔸¹`, `S` the coordinate `l'`. It
is `pencilFamily q φ`, and the negative of `S·p^*φ - p^*q` (`neg_pencilFamilyInfty`). -/
noncomputable abbrev pencilFamilyInfty (φ q : E ⟶ Q) :
    (Scheme.Modules.pullback (famX X)).obj E ⟶ (Scheme.Modules.pullback (famX X)).obj Q :=
  pencilFamily q φ

omit [LocallyOfFiniteType X.hom] in
theorem neg_pencilFamilyInfty (φ q : E ⟶ Q) :
    -pencilFamilyInfty φ q =
      (globalSmulCenter (fam X) (coordT X)).app _ ≫ (Scheme.Modules.pullback (famX X)).map φ -
        (Scheme.Modules.pullback (famX X)).map q :=
  neg_sub _ _

variable [E.IsQuasicoherent] [Q.IsQuasicoherent]

theorem kerFibreIso_hom_ι (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (l : ℂ) :
    (kerFibreIso hQ φ q h l).hom ≫ kernel.ι (φ - l • q) =
      (Scheme.Modules.pullback (fibreSection X l)).map (kernel.ι (pencilFamily φ q)) ≫
        (fibrePullbackIso X l).hom.app E := by
  simp only [kerFibreIso, KernelFork.mapIsoOfIsLimit]
  exact KernelFork.mapOfIsLimit_ι _ (limit.isLimit _) _

/-- **The fibre at infinity**: the restriction of `ker Ψ_∞` to `X × {l' = 0}` is `ker q`. -/
noncomputable def inftyFibreIso (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (Scheme.Modules.pullback (fibreSection X 0)).obj (kernel (pencilFamilyInfty φ q)) ≅
      kernel q :=
  kerFibreIso hQ q φ h' 0 ≪≫ kernelIsoOfEq (by rw [zero_smul, sub_zero])

theorem inftyFibreIso_hom_ι (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (inftyFibreIso hQ φ q h').hom ≫ kernel.ι q =
      (Scheme.Modules.pullback (fibreSection X 0)).map (kernel.ι (pencilFamilyInfty φ q)) ≫
        (fibrePullbackIso X 0).hom.app E := by
  rw [inftyFibreIso, Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι,
    kerFibreIso_hom_ι]

/-- The fibre at infinity, on a short exact sequence `0 → T → E → Q → 0`. -/
noncomputable def inftyFibreIsoOfShortExact (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h' : ∀ l : ℂ, Epi (q - l • φ)) {T : X.left.Modules} (j : T ⟶ E) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) :
    (Scheme.Modules.pullback (fibreSection X 0)).obj (kernel (pencilFamilyInfty φ q)) ≅ T :=
  inftyFibreIso hQ φ q h' ≪≫ IsLimit.conePointUniqueUpToIso (kernelIsKernel q) hS.fIsKernel

theorem inftyFibreIsoOfShortExact_hom_comp (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h' : ∀ l : ℂ, Epi (q - l • φ)) {T : X.left.Modules} (j : T ⟶ E) (w : j ≫ q = 0)
    (hS : (ShortComplex.mk j q w).ShortExact) :
    (inftyFibreIsoOfShortExact hQ φ q h' j w hS).hom ≫ j =
      (Scheme.Modules.pullback (fibreSection X 0)).map (kernel.ι (pencilFamilyInfty φ q)) ≫
        (fibrePullbackIso X 0).hom.app E := by
  have := IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel q) hS.fIsKernel
    WalkingParallelPair.zero
  simp only [Fork.ofι_pt, Fork.ofι_π_app] at this
  rw [inftyFibreIsoOfShortExact, Iso.trans_hom, Category.assoc, this]
  exact inftyFibreIso_hom_ι hQ φ q h'

/-- **The gluing isomorphism over `X × 𝔾_m`**: the kernel family of the chart `l`, pulled back
by `l = T`, is the kernel family of the chart `l'`, pulled back by `l' = T⁻¹`. -/
noncomputable def glueIso (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (Scheme.Modules.pullback (chart X (T 1))).obj (kernel (pencilFamily φ q)) ≅
      (Scheme.Modules.pullback (chart X (T (-1)))).obj (kernel (pencilFamilyInfty φ q)) :=
  glueIsoOf hQ φ q h h' (isPullback_chart _) (isPullback_chart _) (famGmX X)
    (chartPullbackIso X _) (chartPullbackIso X _)
    (appTop_chart_mul _ _ (by rw [← T_add]; simp))

theorem glueIso_hom_comp (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) (h' : ∀ l : ℂ, Epi (q - l • φ)) :
    (glueIso hQ φ q h h').hom ≫
        (Scheme.Modules.pullback (chart X (T (-1)))).map (kernel.ι (pencilFamilyInfty φ q)) ≫
          (chartPullbackIso X (T (-1))).hom.app E =
      (Scheme.Modules.pullback (chart X (T 1))).map (kernel.ι (pencilFamily φ q)) ≫
        (chartPullbackIso X (T 1)).hom.app E :=
  glueIsoOf_hom_comp hQ φ q h h' _ _ _ _ _ _

end Charts

section Pointwise

variable {X : Over (Spec (.of ℂ))} {E Q : X.left.Modules}

/-- `ker(φ - l q) = ker(q - l⁻¹ φ)` for `l ≠ 0`. -/
noncomputable def kernelSwapIso (φ q : E ⟶ Q) {l : ℂ} (hl : l ≠ 0) :
    kernel (φ - l • q) ≅ kernel (q - l⁻¹ • φ) where
  hom := kernel.lift _ (kernel.ι _) (by
    have e : q - l⁻¹ • φ = (-l⁻¹) • (φ - l • q) := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hl]
      module
    rw [e, Linear.comp_smul, kernel.condition, smul_zero])
  inv := kernel.lift _ (kernel.ι _) (by
    have e : φ - l • q = (-l) • (q - l⁻¹ • φ) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hl]
      module
    rw [e, Linear.comp_smul, kernel.condition, smul_zero])
  hom_inv_id := by
    apply (cancel_mono (kernel.ι _)).1
    simp
  inv_hom_id := by
    apply (cancel_mono (kernel.ι _)).1
    simp

@[reassoc (attr := simp)]
theorem kernelSwapIso_hom_ι (φ q : E ⟶ Q) {l : ℂ} (hl : l ≠ 0) :
    (kernelSwapIso φ q hl).hom ≫ kernel.ι _ = kernel.ι _ :=
  kernel.lift_ι _ _ _

/-- The hypotheses on `(q, φ)` are symmetric: `φ ≠ 0` and `q ∉ ℂ φ`. -/
theorem swap_hypotheses (q φ : E ⟶ Q) (hq : q ≠ 0)
    (hφ : ∀ c : ℂ, φ ≠ c • q) : φ ≠ 0 ∧ ∀ c : ℂ, q ≠ c • φ := by
  refine ⟨fun h0 => hφ 0 (by rw [h0, zero_smul]), fun c hc => ?_⟩
  have hc0 : c ≠ 0 := fun h0 => hq (by rw [hc, h0, zero_smul])
  exact hφ c⁻¹ (by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])

end Pointwise

section LM

open Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction LaurentPolynomial

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- For the Lazarsfeld–Mukai pencil every `φ - l q` and every `q - l φ` is onto. -/
theorem epi_pencil_charts (hdim : topologicalKrullDim X.left = 2)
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
    (∀ l : ℂ, Epi (φ - l • q)) ∧ ∀ l : ℂ, Epi (q - l • φ) := by
  have hp : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → Epi (a • φ + b • q) := fun a b hab =>
    (KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ a b hab).1
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have := hp 1 (-l) (Or.inl one_ne_zero)
    rwa [one_smul, neg_smul, ← sub_eq_add_neg] at this
  · have := hp (-l) 1 (Or.inr one_ne_zero)
    rwa [one_smul, neg_smul, neg_add_eq_sub] at this

/-- **C1 for the Lazarsfeld–Mukai pencil, by charts.** `E = E_{C,A}`, `Q = i_*(A^∨ ⊗ K_C)`,
`q ≠ 0`, `φ ∉ ℂ q`. On each of the two charts the kernel family is finite locally free of rank
`h⁰(A)` and flat over `𝔸¹`; its fibres are `ker(φ - l q)`, resp. `ker(q - l' φ)`, and `ker q`
at `l' = 0`; and the two families are isomorphic over `X × 𝔾_m`. The isomorphisms themselves are
`kerFibreIso`, `inftyFibreIso`, `glueIso`, with hypotheses from `epi_pencil_charts`. -/
theorem pencilChart_lmE (hdim : topologicalKrullDim X.left = 2)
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
    SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (kernel (pencilFamily φ q))
        (h0 (curveOf X L t) D) ∧
      SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (kernel (pencilFamilyInfty φ q))
        (h0 (curveOf X L t) D) ∧
      IsFlatOver (famA X).toLRSHom.toShHom (kernel (pencilFamily φ q)) ∧
      IsFlatOver (famA X).toLRSHom.toShHom (kernel (pencilFamilyInfty φ q)) ∧
      (∀ l : ℂ, Nonempty ((Scheme.Modules.pullback (fibreSection X l)).obj
        (kernel (pencilFamily φ q)) ≅ kernel (φ - l • q))) ∧
      (∀ l : ℂ, Nonempty ((Scheme.Modules.pullback (fibreSection X l)).obj
        (kernel (pencilFamilyInfty φ q)) ≅ kernel (q - l • φ))) ∧
      Nonempty ((Scheme.Modules.pullback (fibreSection X 0)).obj
        (kernel (pencilFamilyInfty φ q)) ≅ kernel q) ∧
      Nonempty ((Scheme.Modules.pullback (chart X (T 1))).obj (kernel (pencilFamily φ q)) ≅
        (Scheme.Modules.pullback (chart X (T (-1)))).obj (kernel (pencilFamilyInfty φ q))) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left := inferInstance
  have hEc : (lmE _ s).IsCoherent :=
    KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hQc : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have hEq := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (lmE _ s)).1
  have hQq := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (pushedLineBundle L t (K - D))
  have := hQq.1
  have hdual := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hdc : (lmDual _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hdual
  have hEf := isFiniteLocallyFree_lmE X hdim s hdc
  obtain ⟨h, h'⟩ := epi_pencil_charts hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have hki := KernelsChiZero.kernel_invariants hdim hamp n hn hh0 hNS t D K hKc s hD hs q hq
  have hqe : Epi q := hki.1
  have hrk := hki.2.2.1
  have hK₀ := KernelsDet.isFiniteLocallyFreeOfRank_of_rk_eq (kernel q)
    (KernelsLocallyFree.isFiniteLocallyFree_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q hq)
    hrk
  have hQt := hQq.2
  have g1 := fun l : ℂ => kerFibreIso hQt φ q h l
  have g2 := fun l : ℂ => kerFibreIso hQt q φ h' l
  have g3 := inftyFibreIso hQt φ q h'
  have g4 := glueIso hQt φ q h h'
  refine ⟨?_, ?_, ?_, ?_, fun l => ⟨g1 l⟩, fun l => ⟨g2 l⟩, ⟨g3⟩, ⟨g4⟩⟩
  · exact isFiniteLocallyFreeOfRank_kernel_pencilFamily hEf φ q h q _ hK₀
  · exact isFiniteLocallyFreeOfRank_kernel_pencilFamily hEf q φ h' q _ hK₀
  · exact isFlatOver_kernel_pencilFamily hQt φ q h
  · exact isFlatOver_kernel_pencilFamily hQt q φ h'

end LM

section Det

variable {X : Over (Spec (.of ℂ))}

/-- A `ℂ`-point of `𝔸¹` is a number. -/
theorem exists_aff1Pt (t : Spec (.of ℂ) ⟶ aff1) (ht : t ≫ aff1Str = 𝟙 _) :
    ∃ l : ℂ, t = aff1Pt l := by
  obtain ⟨ρ, rfl⟩ := Spec.map_surjective t
  refine ⟨ρ.hom Polynomial.X, congrArg Spec.map (CommRingCat.hom_ext
    (Polynomial.ringHom_ext (fun a => ?_) ?_))⟩
  · rw [← Spec.map_comp, ← Spec.map_id] at ht
    have h1 := congrArg (fun k => k.hom a) (Spec.map_injective ht)
    simpa using h1
  · simp

/-- An invertible sheaf on `X × 𝔸¹` trivial on every `X × {l}` is trivial. -/
theorem nonempty_iso_unit_of_fibreSection [IsProper X.hom] [GeometricallyIntegral X.hom]
    (o : Spec (.of ℂ) ⟶ X.left) (ho : o ≫ X.hom = 𝟙 _) (N : (fam X).Modules)
    [Stacks.Ample.IsInvertibleModule (fam X) N]
    (hfib : ∀ l : ℂ, Nonempty ((Scheme.Modules.pullback (fibreSection X l)).obj N ≅
      SheafOfModules.unit _)) :
    Nonempty (N ≅ SheafOfModules.unit _) := by
  let δ : aff1 ⟶ fam X := pullback.lift (aff1Str ≫ o) (𝟙 aff1) (by
    rw [Category.assoc, ho, Category.comp_id, Category.id_comp])
  have hδ : δ ≫ pullback.snd X.hom aff1Str = 𝟙 aff1 := pullback.lift_snd _ _ _
  have hinv := Cube.isInvertible_pullback δ N
  have htriv := Stacks.PicardUFD.isTrivial_of_isInvertible_spec_of_ufd (Polynomial ℂ)
    ((Scheme.Modules.pullback δ).obj N)
  refine SeesawReduced.nonempty_iso_unit_of_fibres X.hom aff1Str N (fun t ht => ?_) δ hδ htriv
  obtain ⟨l, rfl⟩ := exists_aff1Pt t ht
  exact hfib l

end Det

section LMDet

open Stacks.Zeta KLVanish DegDiv ExceptionalCurveContraction
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The determinant of the family of kernels is trivial on the chart `l`**: it is trivial on
every `X × {l}` (`KernelsLocallyFree.nonempty_det_kernel_iso_unit'`), hence trivial (seesaw). -/
theorem nonempty_det_kernel_pencilFamily_iso_unit (hdim : topologicalKrullDim X.left = 2)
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
    Nonempty (Scheme.Modules.exteriorPower (kernel (pencilFamily φ q))
      (h0 (curveOf X L t) D : ℤ) ≅ SheafOfModules.unit (fam X).ringCatSheaf) := by
  have hQc : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have hQq := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (pushedLineBundle L t (K - D))
  have := hQq.1
  have hQt := hQq.2
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hEc : (lmE _ s).IsCoherent :=
    KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hEq := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (lmE _ s)).1
  have hC := pencilChart_lmE hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have hrk := hC.1
  obtain ⟨h, -⟩ := epi_pencil_charts hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ
  have hinv : Stacks.Ample.IsInvertibleModule (fam X)
      (Scheme.Modules.exteriorPower (kernel (pencilFamily φ q)) (h0 (curveOf X L t) D : ℤ)) :=
    @KernelsDet.isInvertibleModule_exteriorPower _ _ _ hrk
  refine nonempty_iso_unit_of_fibreSection (η[X]).left (Over.w η[X]) _ fun l => ?_
  have hne : φ - l • q ≠ 0 := fun h0 => hφ l (sub_eq_zero.1 h0)
  obtain ⟨e⟩ := KernelsLocallyFree.nonempty_det_kernel_iso_unit' hdim hamp n hn hh0 hNS t D K hKc
    s hD hs (φ - l • q) hne
  exact ⟨Scheme.Modules.exteriorPowerPullbackIso (fibreSection X l) _ _ ≪≫
    (Scheme.Modules.exteriorPowerFunctor X.left _).mapIso (kerFibreIso hQt φ q h l) ≪≫ e⟩

/-- **The determinant of the family of kernels is trivial on the chart at infinity.** -/
theorem nonempty_det_kernel_pencilFamilyInfty_iso_unit (hdim : topologicalKrullDim X.left = 2)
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
    Nonempty (Scheme.Modules.exteriorPower (kernel (pencilFamilyInfty φ q))
      (h0 (curveOf X L t) D : ℤ) ≅ SheafOfModules.unit (fam X).ringCatSheaf) :=
  nonempty_det_kernel_pencilFamily_iso_unit hdim hamp n hn hh0 hNS t D K hKc s hD hs φ q
    (swap_hypotheses q φ hq hφ).1 (swap_hypotheses q φ hq hφ).2

end LMDet

end AbelianPetri.Spectral.PencilChart
