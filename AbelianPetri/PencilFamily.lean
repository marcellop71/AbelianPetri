/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelsEigen
import AbelianPetri.KernelCurve
import StacksFrontier.AlgebraicGeometry.Modules.GlobalSmulPullback
import StacksFrontier.AlgebraicGeometry.Flatness.FlatQuotientPullbackMono
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.StrictTransformFlatnessShortExact
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.BaseChange
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.ExternalTensor.SingleComparison
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.ContractingRationalCurves
import StacksFrontier.AlgebraicGeometry.Modules.StalkSupport
import StacksFrontier.AlgebraicGeometry.Modules.FiniteTypePullbackScheme
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
import StacksFrontier.RingTheory.Flat.ShortExact
import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank
import StacksFrontier.AlgebraicGeometry.OneDimensionalLocal.Basic
import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic

/-!
# The family of kernels of the pencil `φ - l q` over the affine line

Part of the second proof for pencils in degree `g - 1` (`paper/degree-g-1.pdf`, Remark
`rem:eigen`, step 3: the eigenvalue as a regular function, through the incidence
`Z ⊂ X × 𝔸¹`). As in `KernelsChiZero.lean`, `E = E_{C,A}`, `Q = i_*(A^∨ ⊗ K_C)`, `q : E → Q` is
the canonical map and `φ : E → Q` is not a multiple of `q`; every member `φ - l q` of the pencil
is onto (`KernelsChiZero.pencil_kernel`). Here the members are put in one family over
`𝔸¹ = Spec ℂ[T]`.

## Proved here

Most statements hold for any `X` locally of finite type over `ℂ` and any `φ, q : E → Q` all of
whose members `φ - l q`, `l ∈ ℂ`, are onto; `pencilFamily_lmE` collects them for the
Lazarsfeld–Mukai pencil.

* `pencilFamily`: on `Y = X ×_ℂ 𝔸¹` (Mathlib's `pullback X.hom aff1Str`, projections
  `famX : Y → X` and `famA : Y → 𝔸¹`), the map `Ψ = p^*φ - T · p^*q : p^*E → p^*Q`, `T` the
  coordinate (`coordT`), acting by `Stacks.RegularSequence.globalSmulCenter`.
* `epi_pencilFamily`: `Ψ` is onto when `Q` is of finite type. The support of `coker Ψ` is closed;
  if it were not empty it would contain a closed point `y` (Jacobson); there `T` is a scalar `l`
  (`exists_scalar`, `κ(y) = ℂ`), the pullback of `Ψ` to `Spec κ(y)` is that of `φ - l q`
  (`pullback_pencilFamily_comp`), which is onto, so the pullback of `coker Ψ` vanishes and `y`
  is not in the support (Stacks 056J, `notMem_supp_of_isZero_pullback`).
* `isFlatOver_kernel_pencilFamily`: `ker Ψ` is flat over `𝔸¹`. `p^*E`, `p^*Q` are flat over `𝔸¹`
  (base change of modules over a field, Stacks 01U8), and the kernel of an epimorphism between
  flat modules is flat, stalkwise (Stacks 00HM, `isFlatOverAt_X₁_of_shortExact`).
* `isFinitePresentation_kernel_pencilFamily`: `ker Ψ` is coherent, hence of finite presentation,
  when `E` and `Q` are coherent.
* `kerFibreIso`: for `l ∈ ℂ` and `s_l : X → Y` the fibre over `l` (`fibreSection`,
  `isPullback_fibreSection`), `s_l^*(ker Ψ) ≅ ker(φ - l q)`: the pullback of
  `0 → ker Ψ → p^*E → p^*Q → 0` stays short exact because `p^*Q` is flat over `𝔸¹` (`Tor₁`
  vanishes, `Scheme.Modules.mono_pullback_map_of_shortExact_of_isFlatOver`), and `s_l^*Ψ` is
  `φ - l q` (`pullback_pencilFamily_fibre`).
* `pencilFamily_lmE`: the four statements for `E_{C,A}`, `i_*(A^∨ ⊗ K_C)`, `q ≠ 0`, `φ ∉ ℂq`.

## Not proved here

* The incidence family `𝒢 = pr^*(ker Ψ) ⊗ (Mumford bundle)^∨` on `X × X × 𝔸¹`, its flatness and
  finite presentation over `X × 𝔸¹`; that its degree-`0` fibre Betti number at a `ℂ`-point
  `(x, l)` is `dim Hom(P_x, ker(φ - l q))`; and the closedness of the incidence
  `{(x, l) : Hom(P_x, ker(φ - l q)) ≠ 0}` (Stacks 0BDN,
  `FibreBetti.fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible`).
* That the eigenvalue `λ` is a regular function on the dual curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri.PencilFamily

/-! ### The affine line and `X × 𝔸¹` -/

/-- The affine line `𝔸¹ = Spec ℂ[T]`. -/
noncomputable abbrev aff1 : Scheme.{0} := Spec (.of (Polynomial ℂ))

/-- Its structure map. -/
noncomputable abbrev aff1Str : aff1 ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

/-- The `ℂ`-point `l` of `𝔸¹`. -/
noncomputable abbrev aff1Pt (l : ℂ) : Spec (.of ℂ) ⟶ aff1 :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom l))

theorem aff1Pt_aff1Str (l : ℂ) : aff1Pt l ≫ aff1Str = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

variable (X : Over (Spec (.of ℂ)))

/-- `Y = X ×_ℂ 𝔸¹`. -/
noncomputable abbrev fam : Scheme.{0} := pullback X.hom aff1Str

/-- The projection `p : X × 𝔸¹ → X`. -/
noncomputable abbrev famX : fam X ⟶ X.left := pullback.fst X.hom aff1Str

/-- The projection `π : X × 𝔸¹ → 𝔸¹`. -/
noncomputable abbrev famA : fam X ⟶ aff1 := pullback.snd X.hom aff1Str

/-- The coordinate `T` on `X × 𝔸¹`. -/
noncomputable def coordT : Γ(fam X, ⊤) :=
  (famA X).appTop.hom ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv.hom Polynomial.X)

/-- The fibre `s_l = (𝟙, l) : X → X × 𝔸¹` over `l`. -/
noncomputable def fibreSection (l : ℂ) : X.left ⟶ fam X :=
  pullback.lift (𝟙 X.left) (X.hom ≫ aff1Pt l) (by
    rw [Category.assoc, aff1Pt_aff1Str, Category.comp_id, Category.id_comp])

variable {X}

@[reassoc (attr := simp)]
theorem fibreSection_famX (l : ℂ) : fibreSection X l ≫ famX X = 𝟙 X.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fibreSection_famA (l : ℂ) : fibreSection X l ≫ famA X = X.hom ≫ aff1Pt l :=
  pullback.lift_snd _ _ _

/-- **`X × {l}` is the fibre of `X × 𝔸¹ → 𝔸¹` over `l`.** -/
theorem isPullback_fibreSection (l : ℂ) :
    IsPullback (fibreSection X l) X.hom (famA X) (aff1Pt l) := by
  have hr : IsPullback (famX X) (famA X) X.hom aff1Str := IsPullback.of_hasPullback _ _
  refine IsPullback.of_right ?_ (fibreSection_famA l) hr
  rw [fibreSection_famX, aff1Pt_aff1Str]
  have : IsIso (𝟙 X.left) := IsIso.id _
  have : IsIso (𝟙 (Spec (.of ℂ))) := IsIso.id _
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- `s_l^♯ T = l`. -/
theorem appTop_fibreSection_coordT (l : ℂ) :
    (fibreSection X l).appTop.hom (coordT X) =
      (fibreSection X l ≫ famX X).appTop.hom
        (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom l)) := by
  rw [fibreSection_famX]
  have h1 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom l))
  have h2 := congrArg (fun k => k.hom Polynomial.X) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Polynomial.coe_evalRingHom, Polynomial.eval_X] at h2
  have h3 : ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)),
      (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := by
    intro A B C f g x
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [coordT, ← h3, fibreSection_famA, h3, ← h2]
  simp

/-! ### The map `Ψ = p^*φ - T p^*q` -/

variable {E Q : X.left.Modules}

/-- **The pencil as one map over `X × 𝔸¹`**: `Ψ = p^*φ - T · p^*q : p^*E → p^*Q`. -/
noncomputable def pencilFamily (φ q : E ⟶ Q) :
    (Scheme.Modules.pullback (famX X)).obj E ⟶ (Scheme.Modules.pullback (famX X)).obj Q :=
  (Scheme.Modules.pullback (famX X)).map φ -
    (Stacks.RegularSequence.globalSmulCenter (fam X) (coordT X)).app _ ≫
      (Scheme.Modules.pullback (famX X)).map q

attribute [local instance] AlgebraicGeometry.modulesLinear

/-- The scalar `l ∈ ℂ` acts as multiplication by its image in `Γ(X, 𝒪_X)`. -/
theorem smul_eq_center (l : ℂ) {M N : X.left.Modules} (f : M ⟶ N) :
    l • f = (Stacks.RegularSequence.globalSmulCenter X.left
      (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom l))).app M ≫ f := rfl

open Stacks.RegularSequence in
/-- Along `j : Z → X × 𝔸¹` with `j^♯ T = g^♯ c`, `g = p ∘ j`, the pullback of `Ψ` is that of
`φ - c q`, up to `j^* p^* ≅ g^*`. -/
theorem pullback_pencilFamily_comp {Z : Scheme.{0}} (j : Z ⟶ fam X) (φ q : E ⟶ Q)
    (c : Γ(X.left, ⊤)) (hc : j.appTop.hom (coordT X) = (j ≫ famX X).appTop.hom c) :
    (Scheme.Modules.pullback j).map (pencilFamily φ q) ≫
        (Scheme.Modules.pullbackComp j (famX X)).hom.app Q =
      (Scheme.Modules.pullbackComp j (famX X)).hom.app E ≫
        (Scheme.Modules.pullback (j ≫ famX X)).map
          (φ - (globalSmulCenter X.left c).app E ≫ q) := by
  set ε := Scheme.Modules.pullbackComp j (famX X)
  have nφ := ε.hom.naturality φ
  have nq := ε.hom.naturality q
  simp only [Functor.comp_map] at nφ nq
  rw [pencilFamily, Functor.map_sub, Functor.map_sub, Functor.map_comp, Functor.map_comp,
    pullback_map_globalSmulCenter, pullback_map_globalSmulCenter, hc,
    Preadditive.sub_comp, Preadditive.comp_sub, nφ, Category.assoc, nq]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact ((globalSmulCenter Z _).naturality _).symm

variable (X) in
/-- `p ∘ s_l = 𝟙`, on pullbacks of modules. -/
noncomputable def fibreIdIso (l : ℂ) :
    Scheme.Modules.pullback (fibreSection X l ≫ famX X) ≅ 𝟭 _ :=
  Scheme.Modules.pullbackCongr (fibreSection_famX l) ≪≫ Scheme.Modules.pullbackId _

variable (X) in
/-- `s_l^* p^* ≅ 𝟭`. -/
noncomputable def fibrePullbackIso (l : ℂ) :
    Scheme.Modules.pullback (famX X) ⋙ Scheme.Modules.pullback (fibreSection X l) ≅ 𝟭 _ :=
  Scheme.Modules.pullbackComp (fibreSection X l) (famX X) ≪≫ fibreIdIso X l

/-- **The restriction of `Ψ` to `X × {l}` is `φ - l q`.** -/
theorem pullback_pencilFamily_fibre (l : ℂ) (φ q : E ⟶ Q) :
    (fibrePullbackIso X l).hom.app E ≫ (φ - l • q) =
      (Scheme.Modules.pullback (fibreSection X l)).map (pencilFamily φ q) ≫
        (fibrePullbackIso X l).hom.app Q := by
  have hc := pullback_pencilFamily_comp (fibreSection X l) φ q _ (appTop_fibreSection_coordT l)
  have n := (fibreIdIso X l).hom.naturality (φ - l • q)
  simp only [Functor.id_map] at n
  simp only [fibrePullbackIso, Iso.trans_hom, NatTrans.comp_app]
  rw [Category.assoc, ← n]
  simp only [← Category.assoc]
  congr 1
  exact hc.symm

/-! ### Flatness over `𝔸¹` -/

/-- The kernel term of a short exact sequence whose other two terms are flat over `S` at `x` is
flat over `S` at `x` (Stacks 00HM, stalkwise). -/
theorem isFlatOverAt_X₁_of_shortExact {Y S : Scheme.{0}} (f : Y ⟶ S)
    (C : ShortComplex Y.Modules) (hC : C.ShortExact) (x : Y)
    (h₂ : IsFlatOverAt f.toLRSHom.toShHom C.X₂ x)
    (h₃ : IsFlatOverAt f.toLRSHom.toShHom C.X₃ x) :
    IsFlatOverAt f.toLRSHom.toShHom C.X₁ x := by
  let : Algebra (S.presheaf.stalk (f x)) (Y.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  let _ (F : Y.Modules) : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  have : Module.Flat (S.presheaf.stalk (f x)) (C.X₂.presheaf.stalk x) := h₂
  have : Module.Flat (S.presheaf.stalk (f x)) (C.X₃.presheaf.stalk x) := h₃
  obtain ⟨hi, he, hs⟩ := shortExact_schemeStalkMaps C hC x
  change Module.Flat (S.presheaf.stalk (f x)) (C.X₁.presheaf.stalk x)
  exact flat_of_flat_of_flat_quotient (baseStalkLinearMap f C.f x) (baseStalkLinearMap f C.g x)
    hi he hs

/-- `p^* F` is flat over `𝔸¹` for every quasi-coherent `F` on `X` (Stacks 01U8). -/
theorem isFlatOver_pullback_famX (F : X.left.Modules) [hF : F.IsQuasicoherent] :
    IsFlatOver (famA X).toLRSHom.toShHom ((Scheme.Modules.pullback (famX X)).obj F) :=
  @modulePullback_isFlatOver _ _ _ _ _ _ _ _ (IsPullback.of_hasPullback X.hom aff1Str) F hF
    (isFlatOver_of_field ℂ X.hom F)

/-! ### `Ψ` is onto -/

section Onto

variable [LocallyOfFiniteType X.hom]

/-- At a closed point `y` of `X × 𝔸¹` the coordinate `T` takes a value `l ∈ ℂ`: `κ(y) = ℂ`. -/
theorem exists_scalar (y : fam X) (hy : IsClosed ({y} : Set (fam X))) :
    ∃ l : ℂ, ((fam X).fromSpecResidueField y).appTop.hom (coordT X) =
      ((fam X).fromSpecResidueField y ≫ famX X).appTop.hom
        (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom l)) := by
  set j := (fam X).fromSpecResidueField y
  let e := residueFieldIsoBase (famX X ≫ X.hom) y hy
  have hs : Spec.map e.inv = j ≫ famX X ≫ X.hom := SpecMap_residueFieldIsoBase_inv _ _ _
  set t := j.appTop.hom (coordT X)
  refine ⟨e.hom.hom ((Scheme.ΓSpecIso _).hom.hom t), ?_⟩
  have h1 := Scheme.ΓSpecIso_inv_naturality e.inv
  have h2 : (j ≫ famX X).appTop.hom (X.hom.appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom
      (e.hom.hom ((Scheme.ΓSpecIso _).hom.hom t)))) =
      (Spec.map e.inv).appTop.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom
      (e.hom.hom ((Scheme.ΓSpecIso _).hom.hom t))) := by
    rw [hs]
    rfl
  rw [h2]
  have h3 := congrArg (fun k => k.hom (e.hom.hom ((Scheme.ΓSpecIso _).hom.hom t))) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  rw [← h3]
  simp

/-- At a closed point `y`, the pullback of `coker Ψ` to `Spec κ(y)` vanishes: there `Ψ` is the
pullback of some `φ - l q`, which is onto. -/
theorem isZero_pullback_cokernel (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) (y : fam X)
    (hy : IsClosed ({y} : Set (fam X))) :
    IsZero ((Scheme.Modules.pullback ((fam X).fromSpecResidueField y)).obj
      (cokernel (pencilFamily φ q))) := by
  set j := (fam X).fromSpecResidueField y
  obtain ⟨l, hl⟩ := exists_scalar y hy
  set ε := Scheme.Modules.pullbackComp j (famX X)
  have hc := pullback_pencilFamily_comp j φ q _ hl
  have he : Epi ((Scheme.Modules.pullback (j ≫ famX X)).map (φ - l • q)) := inferInstance
  have hΨ : (Scheme.Modules.pullback j).map (pencilFamily φ q) =
      (ε.hom.app E ≫ (Scheme.Modules.pullback (j ≫ famX X)).map (φ - l • q)) ≫
        ε.inv.app Q := by
    rw [smul_eq_center, ← hc, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have : Epi ((Scheme.Modules.pullback j).map (pencilFamily φ q)) := by
    have i1 : Epi (ε.hom.app E) := IsIso.epi_of_iso _
    have i2 : Epi (ε.inv.app Q) := IsIso.epi_of_iso _
    rw [hΨ]
    exact @epi_comp _ _ _ _ _ _ (@epi_comp _ _ _ _ _ _ i1 _ he) _ i2
  exact (isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso _ _)

open Stacks.AlgebraicGeometry.TopDegreeBaseChange in
/-- **`Ψ` is onto** when every `φ - l q`, `l ∈ ℂ`, is onto and `Q` is of finite type. The
support of `coker Ψ` is closed, and has no closed point (`isZero_pullback_cokernel`, Stacks
056J), so it is empty (`X × 𝔸¹` is Jacobson). -/
theorem epi_pencilFamily (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) :
    Epi (pencilFamily φ q) := by
  set Ψ := pencilFamily φ q
  have hP : ((Scheme.Modules.pullback (famX X)).obj Q).IsFiniteType :=
    Stacks.Modules.isFiniteType_pullback _ Q hQ
  have hC := Scheme.Modules.isFiniteType_cokernel Ψ hP
  have hsupp : SheafOfModules.supp (cokernel Ψ) = ∅ := by
    by_contra hne
    have : JacobsonSpace (fam X) := LocallyOfFiniteType.jacobsonSpace (famX X ≫ X.hom)
    obtain ⟨y, hyZ, hycl⟩ := nonempty_inter_closedPoints (Set.nonempty_iff_ne_empty.2 hne)
      (Scheme.Modules.isClosed_supp_cokernel Ψ hP).isLocallyClosed
    have h1 := notMem_supp_of_isZero_pullback (cokernel Ψ) hC ((fam X).fromSpecResidueField y)
      (IsLocalRing.closedPoint _) (isZero_pullback_cokernel φ q h y hycl)
    have e1 : (fam X).fromSpecResidueField y (IsLocalRing.closedPoint _) = y :=
      Scheme.fromSpecResidueField_apply y _
    rw [e1] at h1
    exact h1 hyZ
  have hz : IsZero (cokernel Ψ) := isZero_of_forall_isZero_stalk _ fun y =>
    (notMem_supp_iff_isZero_stalk _ y).1 (Set.eq_empty_iff_forall_notMem.1 hsupp y)
  exact Abelian.epi_of_cokernel_π_eq_zero _ (hz.eq_of_tgt _ _)

/-- `0 → ker Ψ → p^*E → p^*Q → 0` is short exact. -/
theorem shortExact_pencilFamily (hQ : Q.IsFiniteType) (φ q : E ⟶ Q)
    (h : ∀ l : ℂ, Epi (φ - l • q)) :
    (ShortComplex.mk (kernel.ι (pencilFamily φ q)) (pencilFamily φ q)
      (kernel.condition _)).ShortExact :=
  have := epi_pencilFamily hQ φ q h
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }

/-- **`ker Ψ` is flat over `𝔸¹`.** -/
theorem isFlatOver_kernel_pencilFamily [E.IsQuasicoherent] [Q.IsQuasicoherent]
    (hQ : Q.IsFiniteType) (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) :
    IsFlatOver (famA X).toLRSHom.toShHom (kernel (pencilFamily φ q)) := fun x =>
  isFlatOverAt_X₁_of_shortExact (famA X) _ (shortExact_pencilFamily hQ φ q h) x
    (isFlatOver_pullback_famX E x) (isFlatOver_pullback_famX Q x)

/-- **`ker Ψ` is coherent, hence of finite presentation**, when `E` and `Q` are coherent. -/
theorem isFinitePresentation_kernel_pencilFamily [E.IsCoherent] [Q.IsCoherent] (φ q : E ⟶ Q) :
    (kernel (pencilFamily φ q)).IsFinitePresentation := by
  have : IsLocallyNoetherian (fam X) :=
    LocallyOfFiniteType.isLocallyNoetherian (famX X ≫ X.hom)
  have := isCoherent_pullback (famX X) E
  have := isCoherent_pullback (famX X) Q
  have : (kernel (pencilFamily φ q)).IsCoherent :=
    CoherentAbelian.isCoherent_kernel (pencilFamily φ q)
  exact Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' _

/-- **The fibre of `ker Ψ` over `l ∈ ℂ` is `ker(φ - l q)`**: `s_l^*` keeps
`0 → ker Ψ → p^*E → p^*Q → 0` exact because `p^*Q` is flat over `𝔸¹`, and `s_l^* Ψ = φ - l q`. -/
noncomputable def kerFibreIso [E.IsQuasicoherent] [Q.IsQuasicoherent] (hQ : Q.IsFiniteType)
    (φ q : E ⟶ Q) (h : ∀ l : ℂ, Epi (φ - l • q)) (l : ℂ) :
    (Scheme.Modules.pullback (fibreSection X l)).obj (kernel (pencilFamily φ q)) ≅
      kernel (φ - l • q) :=
  let S := ShortComplex.mk (kernel.ι (pencilFamily φ q)) (pencilFamily φ q) (kernel.condition _)
  have hS : S.ShortExact := shortExact_pencilFamily hQ φ q h
  have : Mono (S.map (Scheme.Modules.pullback (fibreSection X l))).f :=
    Scheme.Modules.mono_pullback_map_of_shortExact_of_isFlatOver (isPullback_fibreSection l) hS
      (isFlatOver_pullback_famX Q)
  have hex := hS.exact.map_of_epi_of_preservesCokernel
    (Scheme.Modules.pullback (fibreSection X l)) hS.epi_g inferInstance
  KernelFork.mapIsoOfIsLimit hex.fIsKernel (limit.isLimit _)
    (Arrow.isoMk ((fibrePullbackIso X l).app E) ((fibrePullbackIso X l).app Q)
      (pullback_pencilFamily_fibre l φ q))

end Onto

/-! ### The Lazarsfeld–Mukai pencil -/

section LM

open Stacks.Zeta

variable [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The family of kernels of the pencil `φ - l q`** for `E = E_{C,A}`,
`Q = i_*(A^∨ ⊗ K_C)`, `q ≠ 0` and `φ ∉ ℂq`: `Ψ = p^*φ - T p^*q` is onto on `X × 𝔸¹`, its
kernel is flat over `𝔸¹` and of finite presentation, and its fibre over every `l ∈ ℂ` is
`ker(φ - l q)`. -/
theorem pencilFamily_lmE (hdim : topologicalKrullDim X.left = 2)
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
    Epi (pencilFamily φ q) ∧
      IsFlatOver (famA X).toLRSHom.toShHom (kernel (pencilFamily φ q)) ∧
      (kernel (pencilFamily φ q)).IsFinitePresentation ∧
      ∀ l : ℂ, Nonempty ((Scheme.Modules.pullback (fibreSection X l)).obj
        (kernel (pencilFamily φ q)) ≅ kernel (φ - l • q)) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hE : (lmE _ s).IsCoherent :=
    KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS t D s hD hs
  have hQ : (pushedLineBundle L t (K - D)).IsCoherent := pushedCoherent X L t (K - D)
  have hEq := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (lmE _ s)).1
  have hQq := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (pushedLineBundle L t (K - D))
  have h : ∀ l : ℂ, Epi (φ - l • q) := fun l => by
    have := (KernelsChiZero.pencil_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs q φ hq hφ 1
      (-l) (Or.inl one_ne_zero)).1
    rwa [one_smul, neg_smul, ← sub_eq_add_neg] at this
  have := hQq.1
  exact ⟨epi_pencilFamily hQq.2 φ q h, isFlatOver_kernel_pencilFamily hQq.2 φ q h,
    isFinitePresentation_kernel_pencilFamily φ q,
    fun l => ⟨kerFibreIso hQq.2 φ q h l⟩⟩

end LM

end AbelianPetri.PencilFamily
