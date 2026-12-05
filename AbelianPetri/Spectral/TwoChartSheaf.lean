/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.DoubleCoverSchemeCohomology
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
import StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh

/-!
# A quasi-coherent sheaf from modules on two affine charts

`Spectral/DoubleCoverSchemeCohomology.lean` compares the cohomology of a sheaf on a scheme with
two affine charts with a two-term complex, given a `TwoChart.Model`. Here the sheaf and its
model are built from modules on the charts.

No descent is used. For affine schemes `j₀ : Spec R₀ ⟶ S`, `j₁ : Spec R₁ ⟶ S` and
`j₀₁ : Spec R₀₁ ⟶ S` factoring through both, with modules `M₀`, `M₁`, `M₀₁` and semilinear maps
`ρ₀ : M₀ → M₀₁`, `ρ₁ : M₁ → M₀₁`, the sheaf is the fibre product
`j₀_* M₀~ ×_{j₀₁_* M₀₁~} j₁_* M₁~` in `S.Modules`.

## Main definitions and statements (`AbelianPetri.Spectral.TwoChart`)

* `bijective_of_isLocalizedModule`: a linear map between two localisations of modules covering
  a localisation map is bijective.
* `tildeRes φ ρ : tilde M ⟶ (pushforward (Spec.map φ)).obj (tilde M')` for a `φ`-semilinear
  `ρ`, with `tildeRes_app_toOpen` (its value on the section of `m` over any open) and
  `tildeRes_app_bijective` (bijective on sections over `D(g)` if `ρ` is the localisation at
  `g`).
* `pushRes`, `pushRes_app_toOpen`, `pushRes_app_bijective`: the same after pushing forward to
  `S`.
* `Datum S`: the data above. `Datum.glued`, `Datum.fst`, `Datum.snd`; `Datum.sec_ext`,
  `Datum.sec_exists`: a section of `glued` over `W` is a compatible pair of sections;
  `Datum.isQuasicoherent_glued`.
* `Datum.IsGluing g U`: over `Spec A`, for a cover `U` by two opens: the charts are the opens,
  the overlap is their intersection and is a basic open `D(g₀)`, `D(g₁)` of each chart, and
  `ρ₀`, `ρ₁` are the localisations at `g₀`, `g₁`.
* `Datum.IsGluing.a₀`, `a₁`, `a₀₁`: the sections of `glued` over the two opens and the
  intersection are `M₀`, `M₁`, `M₀₁`; `res₀`, `res₁`: the restrictions are `ρ₀`, `ρ₁`.
* `Datum.IsGluing.model : TwoChart.Model g U D.glued d` for `d (a, b) = ρ₀ a - ρ₁ b`. With
  `Model.kerEquiv`, `Model.cokerEquiv` this gives `H⁰` and `H¹` of `glued`.

## Not proved here

* `glued` is not shown to restrict to `M₀~` on the first chart as a sheaf (only its sections
  over the three opens of the cover are computed), so no statement that `glued` is invertible
  when `M₀`, `M₁` are free of rank one, and no functoriality in the datum.
* The overlap must be a basic open of each chart: this is what the double cover needs, and it
  is what makes "restriction is a localisation" a statement about one element.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace AbelianPetri.Spectral.TwoChart

section Algebra

variable {R : Type*} [CommRing R] (S : Submonoid R) {M N M₁ N₁ : Type*}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₁] [AddCommGroup N₁]
  [Module R M] [Module R N] [Module R M₁] [Module R N₁]

/-- A linear map between two localisations that covers a localisation map is bijective. -/
theorem bijective_of_isLocalizedModule (f : M →ₗ[R] M₁) (f' : N →ₗ[R] N₁) (ρ : M →ₗ[R] N)
    (h : M₁ →ₗ[R] N₁) [IsLocalizedModule S f] [IsLocalizedModule S f'] [IsLocalizedModule S ρ]
    (hc : h ∘ₗ f = f' ∘ₗ ρ) : Function.Bijective h := by
  have hc' : ∀ m, h (f m) = f' (ρ m) := fun m => LinearMap.congr_fun hc m
  have uN : ∀ s : S, Function.Bijective fun n : N => (s : R) • n := fun s =>
    (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units ρ s)
  have uM₁ : ∀ s : S, Function.Bijective fun n : M₁ => (s : R) • n := fun s =>
    (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f s)
  have uN₁ : ∀ s : S, Function.Bijective fun n : N₁ => (s : R) • n := fun s =>
    (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f' s)
  have f'inj : ∀ n, f' n = 0 → n = 0 := fun n hn => by
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S f').1 hn
    exact (uN s).1 (hs.trans (smul_zero _).symm)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S f x
    replace hms : (s : R) • x = f m := hms
    have h1 : f' (ρ m) = 0 := by
      rw [← hc', ← hms, map_smul, hx, smul_zero]
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S ρ).1 (f'inj _ h1)
    replace ht : (t : R) • m = 0 := ht
    have h2 : (t : R) • (s : R) • x = 0 := by
      rw [hms, ← map_smul, ht, map_zero]
    exact (uM₁ s).1 (((uM₁ t).1 (h2.trans (smul_zero _).symm)).trans (smul_zero _).symm)
  · intro y
    obtain ⟨⟨n, s⟩, hns⟩ := IsLocalizedModule.surj S f' y
    replace hns : (s : R) • y = f' n := hns
    obtain ⟨n', rfl⟩ := (uN s).2 n
    have hy : y = f' n' := (uN₁ s).1 (by
      change (s : R) • y = (s : R) • f' n'
      rw [hns, ← map_smul])
    obtain ⟨⟨m, t⟩, hmt⟩ := IsLocalizedModule.surj S ρ n'
    replace hmt : (t : R) • n' = ρ m := hmt
    obtain ⟨x, hx⟩ := (uM₁ t).2 (f m)
    replace hx : (t : R) • x = f m := hx
    refine ⟨x, (uN₁ t).1 ?_⟩
    change (t : R) • h x = (t : R) • y
    rw [← map_smul, hx, hc', ← hmt, hy, map_smul]

end Algebra

section Affine

variable {R R' : CommRingCat.{u}} (φ : R ⟶ R') {M : ModuleCat.{u} R} {M' : ModuleCat.{u} R'}
  (ρ : M ⟶ (ModuleCat.restrictScalars φ.hom).obj M')

/-- The morphism `M~ ⟶ (Spec φ)_* M'~` of a `φ`-semilinear map `M → M'`. -/
def tildeRes : tilde M ⟶ (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M') :=
  tilde.map ρ ≫ (pushforwardTildeNatTrans R R' φ).app M'

theorem tildeRes_app_top (m : M) :
    (tildeRes φ ρ).app ⊤ (tilde.toOpen M ⊤ m) = tilde.toOpen M' ⊤ (ρ m) := by
  have h1 : (tilde.map ρ).app ⊤ (tilde.toOpen M ⊤ m) =
      tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj M') ⊤ (ρ m) :=
    congrArg (fun g => g.hom m) (tilde.toOpen_map_app ρ (⊤ : (Spec R).Opens))
  have h2 := pushforwardTildeNatTrans_app_toOpen R R' φ M' (ρ m)
  exact (congrArg _ h1).trans h2

theorem toOpen_res_apply (N : ModuleCat.{u} R) {U V : (Spec R).Opens} (h : V ≤ U) (m : N) :
    (tilde N).presheaf.map (homOfLE h).op (tilde.toOpen N U m) = tilde.toOpen N V m :=
  congrArg (fun g => g.hom m) (tilde.toOpen_res N U V (homOfLE h))

theorem tildeRes_app_toOpen (U : (Spec R).Opens) (m : M) :
    (tildeRes φ ρ).app U (tilde.toOpen M U m) =
      tilde.toOpen M' (Spec.map φ ⁻¹ᵁ U) (ρ m) := by
  have hU : U ≤ ⊤ := le_top
  have nat := congrArg (fun g => g (tilde.toOpen M ⊤ m))
    ((tildeRes φ ρ).mapPresheaf.naturality (homOfLE hU).op)
  rw [← toOpen_res_apply M hU]
  refine nat.trans ?_
  change (tilde M').presheaf.map (homOfLE (show Spec.map φ ⁻¹ᵁ U ≤ ⊤ from le_top)).op
    ((tildeRes φ ρ).app ⊤ (tilde.toOpen M ⊤ m)) = _
  rw [tildeRes_app_top]
  exact toOpen_res_apply M' _ (ρ m)

theorem tildeRes_app_bijective (g : R) [IsLocalizedModule (.powers g) ρ.hom]
    (U : (Spec R).Opens) (hU : U = PrimeSpectrum.basicOpen g) :
    Function.Bijective ((tildeRes φ ρ).app U) := by
  subst hU
  have h1 : Function.Bijective ((tilde.map ρ).app (PrimeSpectrum.basicOpen g)) :=
    bijective_of_isLocalizedModule (.powers g)
      (tilde.toOpen M (PrimeSpectrum.basicOpen g)).hom
      (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj M') (PrimeSpectrum.basicOpen g)).hom
      ρ.hom ((modulesSpecToSheaf.map (tilde.map ρ)).1.app (op (PrimeSpectrum.basicOpen g))).hom
      (congrArg ModuleCat.Hom.hom (tilde.toOpen_map_app ρ (PrimeSpectrum.basicOpen g)))
  have hiso : IsIso ((pushforwardTildeNatTrans R R' φ).app M') :=
    isIso_pushforwardTildeNatTrans_app R R' φ M'
  have h2 : Function.Bijective
      (((pushforwardTildeNatTrans R R' φ).app M').app (PrimeSpectrum.basicOpen g)) :=
    (ConcreteCategory.isIso_iff_bijective _).1 (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hiso _)
  exact h2.comp h1

end Affine

section Push

variable {S : Scheme.{u}} {R R' : CommRingCat.{u}} (j : Spec R ⟶ S) (j' : Spec R' ⟶ S)
  (φ : R ⟶ R') (hφ : Spec.map φ ≫ j = j') {M : ModuleCat.{u} R} {M' : ModuleCat.{u} R'}
  (ρ : M ⟶ (ModuleCat.restrictScalars φ.hom).obj M')

/-- The morphism `j_* M~ ⟶ j'_* M'~` of a semilinear map, for `j' = Spec φ ≫ j`. -/
def pushRes : (Scheme.Modules.pushforward j).obj (tilde M) ⟶
    (Scheme.Modules.pushforward j').obj (tilde M') :=
  (Scheme.Modules.pushforward j).map (tildeRes φ ρ) ≫
    (Scheme.Modules.pushforwardComp (Spec.map φ) j).hom.app (tilde M') ≫
      (Scheme.Modules.pushforwardCongr hφ).hom.app (tilde M')

theorem pushRes_app (W : S.Opens) (x : Γ(tilde M, j ⁻¹ᵁ W)) :
    (pushRes j j' φ hφ ρ).app W x = (tilde M').presheaf.map
      (eqToHom (show j' ⁻¹ᵁ W = Spec.map φ ⁻¹ᵁ (j ⁻¹ᵁ W) by rw [← hφ]; rfl)).op
        ((tildeRes φ ρ).app (j ⁻¹ᵁ W) x) :=
  rfl

theorem pushRes_app_toOpen (W : S.Opens) (m : M) :
    (pushRes j j' φ hφ ρ).app W (tilde.toOpen M (j ⁻¹ᵁ W) m) =
      tilde.toOpen M' (j' ⁻¹ᵁ W) (ρ m) := by
  have e : j' ⁻¹ᵁ W = Spec.map φ ⁻¹ᵁ (j ⁻¹ᵁ W) := by rw [← hφ]; rfl
  refine (pushRes_app j j' φ hφ ρ W _).trans ?_
  refine (congrArg _ (tildeRes_app_toOpen φ ρ (j ⁻¹ᵁ W) m)).trans ?_
  exact toOpen_res_apply M' e.le (ρ m)

theorem pushRes_app_bijective (g : R) [IsLocalizedModule (.powers g) ρ.hom] (W : S.Opens)
    (hW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen g) :
    Function.Bijective ((pushRes j j' φ hφ ρ).app W) := by
  have e : j' ⁻¹ᵁ W = Spec.map φ ⁻¹ᵁ (j ⁻¹ᵁ W) := by rw [← hφ]; rfl
  have h1 := tildeRes_app_bijective φ ρ g (j ⁻¹ᵁ W) hW
  have h2 : Function.Bijective ((tilde M').presheaf.map (eqToHom e).op) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  exact h2.comp h1

end Push

section Glue

/-- Two affine schemes over `S` and a third mapping to both, with a module on each and
semilinear maps from the first two modules to the third. -/
structure Datum (S : Scheme.{u}) where
  /-- The ring of the first chart. -/
  R₀ : CommRingCat.{u}
  /-- The ring of the second chart. -/
  R₁ : CommRingCat.{u}
  /-- The ring of the overlap. -/
  R₀₁ : CommRingCat.{u}
  /-- The first chart. -/
  j₀ : Spec R₀ ⟶ S
  /-- The second chart. -/
  j₁ : Spec R₁ ⟶ S
  /-- The overlap. -/
  j₀₁ : Spec R₀₁ ⟶ S
  /-- The overlap in the first chart. -/
  φ₀ : R₀ ⟶ R₀₁
  /-- The overlap in the second chart. -/
  φ₁ : R₁ ⟶ R₀₁
  h₀ : Spec.map φ₀ ≫ j₀ = j₀₁
  h₁ : Spec.map φ₁ ≫ j₁ = j₀₁
  /-- The module on the first chart. -/
  M₀ : ModuleCat.{u} R₀
  /-- The module on the second chart. -/
  M₁ : ModuleCat.{u} R₁
  /-- The module on the overlap. -/
  M₀₁ : ModuleCat.{u} R₀₁
  /-- Restriction from the first chart. -/
  ρ₀ : M₀ ⟶ (ModuleCat.restrictScalars φ₀.hom).obj M₀₁
  /-- Restriction from the second chart. -/
  ρ₁ : M₁ ⟶ (ModuleCat.restrictScalars φ₁.hom).obj M₀₁

namespace Datum

variable {S : Scheme.{u}} (D : Datum S)

/-- The first restriction, as a map of types. -/
def r₀ (m : D.M₀) : D.M₀₁ := D.ρ₀ m

/-- The second restriction, as a map of types. -/
def r₁ (m : D.M₁) : D.M₀₁ := D.ρ₁ m

theorem r₀_zero : D.r₀ 0 = 0 := map_zero D.ρ₀.hom

theorem r₁_zero : D.r₁ 0 = 0 := map_zero D.ρ₁.hom

/-- `j₀_* M₀~ ⟶ j₀₁_* M₀₁~`. -/
def v₀ : (Scheme.Modules.pushforward D.j₀).obj (tilde D.M₀) ⟶
    (Scheme.Modules.pushforward D.j₀₁).obj (tilde D.M₀₁) :=
  pushRes D.j₀ D.j₀₁ D.φ₀ D.h₀ D.ρ₀

/-- `j₁_* M₁~ ⟶ j₀₁_* M₀₁~`. -/
def v₁ : (Scheme.Modules.pushforward D.j₁).obj (tilde D.M₁) ⟶
    (Scheme.Modules.pushforward D.j₀₁).obj (tilde D.M₀₁) :=
  pushRes D.j₁ D.j₀₁ D.φ₁ D.h₁ D.ρ₁

/-- The sheaf of modules glued from `M₀~` on `Spec R₀` and `M₁~` on `Spec R₁` along `M₀₁~`:
the fibre product of `j₀_* M₀~` and `j₁_* M₁~` over `j₀₁_* M₀₁~`. -/
def glued : S.Modules := Limits.pullback D.v₀ D.v₁

/-- The projection of the glued sheaf to `j₀_* M₀~`. -/
def fst : D.glued ⟶ (Scheme.Modules.pushforward D.j₀).obj (tilde D.M₀) :=
  Limits.pullback.fst _ _

/-- The projection of the glued sheaf to `j₁_* M₁~`. -/
def snd : D.glued ⟶ (Scheme.Modules.pushforward D.j₁).obj (tilde D.M₁) :=
  Limits.pullback.snd _ _

theorem fst_v₀ : D.fst ≫ D.v₀ = D.snd ≫ D.v₁ := Limits.pullback.condition

/-- Sections over `W`, as a functor to types. -/
def secFunctor (W : S.Opens) : S.Modules ⥤ Type u :=
  Scheme.Modules.toPresheaf S ⋙ (evaluation _ _).obj (op W) ⋙ forget AddCommGrpCat

theorem isPullback_sections (W : S.Opens) :
    IsPullback ((secFunctor W).map D.fst) ((secFunctor W).map D.snd)
      ((secFunctor W).map D.v₀) ((secFunctor W).map D.v₁) :=
  have : Limits.PreservesFiniteLimits (Scheme.Modules.toPresheaf S) := inferInstance
  have : Limits.PreservesFiniteLimits
      ((evaluation (TopologicalSpace.Opens S)ᵒᵖ Ab).obj (op W)) := inferInstance
  have : Limits.PreservesFiniteLimits (forget AddCommGrpCat.{u}) := inferInstance
  have : Limits.PreservesFiniteLimits (secFunctor (S := S) W) :=
    Limits.comp_preservesFiniteLimits _ _
  (IsPullback.of_hasPullback D.v₀ D.v₁).map (secFunctor W)

variable (W : S.Opens)

theorem sec_w (s : Γ(D.glued, W)) : D.v₀.app W (D.fst.app W s) = D.v₁.app W (D.snd.app W s) :=
  congrArg (fun q : D.glued ⟶ _ => q.app W s) D.fst_v₀

theorem sec_ext {s s' : Γ(D.glued, W)} (h₀ : D.fst.app W s = D.fst.app W s')
    (h₁ : D.snd.app W s = D.snd.app W s') : s = s' :=
  Limits.Types.ext_of_isPullback (D.isPullback_sections W) h₀ h₁

theorem sec_exists (a : Γ(tilde D.M₀, D.j₀ ⁻¹ᵁ W)) (b : Γ(tilde D.M₁, D.j₁ ⁻¹ᵁ W))
    (h : D.v₀.app W a = D.v₁.app W b) :
    ∃ s : Γ(D.glued, W), D.fst.app W s = a ∧ D.snd.app W s = b :=
  Limits.Types.exists_of_isPullback (D.isPullback_sections W) a b h

theorem fst_app_bijective (h : Function.Bijective (D.v₁.app W)) :
    Function.Bijective (D.fst.app W) := by
  constructor
  · intro s s' hs
    refine D.sec_ext W hs (h.1 ?_)
    rw [← D.sec_w, ← D.sec_w, hs]
  · intro a
    obtain ⟨b, hb⟩ := h.2 (D.v₀.app W a)
    obtain ⟨s, hs, -⟩ := D.sec_exists W a b hb.symm
    exact ⟨s, hs⟩

theorem snd_app_bijective (h : Function.Bijective (D.v₀.app W)) :
    Function.Bijective (D.snd.app W) := by
  constructor
  · intro s s' hs
    refine D.sec_ext W (h.1 ?_) hs
    rw [D.sec_w, D.sec_w, hs]
  · intro b
    obtain ⟨a, ha⟩ := h.2 (D.v₁.app W b)
    obtain ⟨s, -, hs⟩ := D.sec_exists W a b ha
    exact ⟨s, hs⟩

/-- The glued sheaf is quasi-coherent as soon as the three charts are quasi-compact and
quasi-separated over `S` (for instance when `S` is separated). -/
theorem isQuasicoherent_glued [QuasiCompact D.j₀] [QuasiSeparated D.j₀] [QuasiCompact D.j₁]
    [QuasiSeparated D.j₁] [QuasiCompact D.j₀₁] [QuasiSeparated D.j₀₁] :
    D.glued.IsQuasicoherent := by
  have q₀ := Stacks.AlgebraicGeometry.RelativeMayerVietoris.pushforward_isQuasicoherent
    D.j₀ (tilde D.M₀)
  have q₁ := Stacks.AlgebraicGeometry.RelativeMayerVietoris.pushforward_isQuasicoherent
    D.j₁ (tilde D.M₁)
  have q₀₁ := Stacks.AlgebraicGeometry.RelativeMayerVietoris.pushforward_isQuasicoherent
    D.j₀₁ (tilde D.M₀₁)
  have hk := Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_kernel'
    (Limits.biprod.desc D.v₀ (-D.v₁))
    (Stacks.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_biprod _ _ q₀ q₁) q₀₁
  have e : Limits.pullback D.v₀ D.v₁ ≅ Limits.kernel (Limits.biprod.desc D.v₀ (-D.v₁)) :=
    (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct D.v₀ D.v₁
      ).conePointUniqueUpToIso (Limits.limit.isLimit _)
  exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso e.symm hk

theorem fst_res {W' W : S.Opens} (h : W' ≤ W) (s : Γ(D.glued, W)) :
    D.fst.app W' (D.glued.presheaf.map (homOfLE h).op s) =
      (tilde D.M₀).presheaf.map (homOfLE (D.j₀.preimage_mono h)).op (D.fst.app W s) :=
  congrArg (fun q => q s) (D.fst.mapPresheaf.naturality (homOfLE h).op)

theorem snd_res {W' W : S.Opens} (h : W' ≤ W) (s : Γ(D.glued, W)) :
    D.snd.app W' (D.glued.presheaf.map (homOfLE h).op s) =
      (tilde D.M₁).presheaf.map (homOfLE (D.j₁.preimage_mono h)).op (D.snd.app W s) :=
  congrArg (fun q => q s) (D.snd.mapPresheaf.naturality (homOfLE h).op)

end Datum

/-- `N → Γ(N~, V)` is bijective when `V` is the whole spectrum. -/
def toOpenEquiv {R : CommRingCat.{u}} (N : ModuleCat.{u} R) (V : (Spec R).Opens) (hV : V = ⊤) :
    N ≃+ Γ(tilde N, V) :=
  AddEquiv.ofBijective (tilde.toOpen N V).hom.toAddMonoidHom (by
    subst hV
    exact (ConcreteCategory.isIso_iff_bijective (tilde.toOpen N ⊤)).1 inferInstance)

theorem toOpenEquiv_apply {R : CommRingCat.{u}} (N : ModuleCat.{u} R) (V : (Spec R).Opens)
    (hV : V = ⊤) (n : N) : toOpenEquiv N V hV n = tilde.toOpen N V n := rfl

section Base

variable {S : Scheme.{u}} {A : Type u} [CommRing A] (g : S ⟶ Spec (.of A))

theorem baseRingHom_app {R : CommRingCat.{u}} [Algebra A R] (j : Spec R ⟶ S)
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A R))) (W : S.Opens) :
    Stacks.Cech.baseRingHom g W ≫ j.app W = CommRingCat.ofHom (algebraMap A R) ≫
      (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_top : j ⁻¹ᵁ W ≤ ⊤)).op := by
  have e0 : ⊤ ≤ g ⁻¹ᵁ ⊤ := le_top
  have hb : Stacks.Cech.baseRingHom g W = (Scheme.ΓSpecIso (.of A)).inv ≫
      g.appLE ⊤ ⊤ e0 ≫ S.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [appLE_top_top]
    rfl
  have h2 : ∀ (q : Spec R ⟶ Spec (.of A)) (_ : q = j ≫ g) (e2 : j ⁻¹ᵁ W ≤ (j ≫ g) ⁻¹ᵁ ⊤),
      (j ≫ g).appLE ⊤ (j ⁻¹ᵁ W) e2 = q.appLE ⊤ (j ⁻¹ᵁ W) (show j ⁻¹ᵁ W ≤ q ⁻¹ᵁ ⊤ from le_top) := by
    rintro q rfl e2
    rfl
  have e1 : ⊤ ≤ Spec.map (CommRingCat.ofHom (algebraMap A R)) ⁻¹ᵁ ⊤ := le_top
  rw [hb, Category.assoc, Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map_assoc,
    Scheme.Hom.appLE_comp_appLE, h2 _ hj.symm,
    ← Scheme.Hom.appLE_map _ e1 (homOfLE (le_top : j ⁻¹ᵁ W ≤ ⊤)).op, appLE_top_top,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (Spec R).presheaf.map (homOfLE (le_top : j ⁻¹ᵁ W ≤ ⊤)).op)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A R))).symm

theorem baseRingHom_smul {R : CommRingCat.{u}} [Algebra A R] (j : Spec R ⟶ S)
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A R))) (N : (Spec R).Modules)
    (W : S.Opens) (c : A) (t : Γ(N, j ⁻¹ᵁ W)) :
    (show Γ(N, j ⁻¹ᵁ W) from
      ((Stacks.Cech.baseRingHom g W).hom c •
        (show Γ((Scheme.Modules.pushforward j).obj N, W) from t)))
      = algebraMap A R c • t := by
  rw [Scheme.Modules.smul_Spec_def]
  have h := congrArg (fun q => q.hom c) (baseRingHom_app g j hj W)
  change (j.app W ((Stacks.Cech.baseRingHom g W).hom c)) • t = _
  exact congrArg (· • t) h

end Base

section Model

open Stacks.TwoAffineCech

variable {S : Scheme.{u}} (D : Datum S) {A : Type u} [CommRing A] (g : S ⟶ Spec (.of A))
  (U : Cover.{u} → S.Opens)
  [Algebra A D.R₀] [Algebra A D.R₁] [Algebra A D.R₀₁]

/-- The hypotheses under which a `Datum` is a two-chart gluing over the cover `U` of a scheme
over `Spec A`: the charts are the two opens of the cover, the overlap is their intersection and
is a basic open in each chart, and the two restriction maps are localisations there. -/
structure Datum.IsGluing : Prop where
  hj₀ : D.j₀ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A D.R₀))
  hj₁ : D.j₁ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A D.R₁))
  hj₀₁ : D.j₀₁ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A D.R₀₁))
  /-- The equation of the overlap in the first chart. -/
  exists_g : ∃ (g₀ : D.R₀) (g₁ : D.R₁),
    IsLocalizedModule (.powers g₀) D.ρ₀.hom ∧ IsLocalizedModule (.powers g₁) D.ρ₁.hom ∧
    D.j₀ ⁻¹ᵁ op1 U = PrimeSpectrum.basicOpen g₀ ∧ D.j₀ ⁻¹ᵁ op01 U = PrimeSpectrum.basicOpen g₀ ∧
    D.j₁ ⁻¹ᵁ op0 U = PrimeSpectrum.basicOpen g₁ ∧ D.j₁ ⁻¹ᵁ op01 U = PrimeSpectrum.basicOpen g₁
  top₀ : D.j₀ ⁻¹ᵁ op0 U = ⊤
  top₁ : D.j₁ ⁻¹ᵁ op1 U = ⊤
  top₀₁ : D.j₀₁ ⁻¹ᵁ op01 U = ⊤

variable {D g U} (H : D.IsGluing g U)

include H

theorem Datum.IsGluing.v₁_op0 : Function.Bijective (D.v₁.app (op0 U)) := by
  obtain ⟨g₀, g₁, h₀, h₁, -, -, e, -⟩ := H.exists_g
  exact pushRes_app_bijective D.j₁ D.j₀₁ D.φ₁ D.h₁ D.ρ₁ g₁ _ e

theorem Datum.IsGluing.v₁_op01 : Function.Bijective (D.v₁.app (op01 U)) := by
  obtain ⟨g₀, g₁, h₀, h₁, -, -, -, e⟩ := H.exists_g
  exact pushRes_app_bijective D.j₁ D.j₀₁ D.φ₁ D.h₁ D.ρ₁ g₁ _ e

theorem Datum.IsGluing.v₀_op1 : Function.Bijective (D.v₀.app (op1 U)) := by
  obtain ⟨g₀, g₁, h₀, h₁, e, -, -, -⟩ := H.exists_g
  exact pushRes_app_bijective D.j₀ D.j₀₁ D.φ₀ D.h₀ D.ρ₀ g₀ _ e

theorem Datum.IsGluing.v₀_op01 : Function.Bijective (D.v₀.app (op01 U)) := by
  obtain ⟨g₀, g₁, h₀, h₁, -, e, -, -⟩ := H.exists_g
  exact pushRes_app_bijective D.j₀ D.j₀₁ D.φ₀ D.h₀ D.ρ₀ g₀ _ e

/-- Sections of the glued sheaf on the first open are `M₀`. -/
def Datum.IsGluing.a₀ : Γ(D.glued, op0 U) ≃+ D.M₀ :=
  (AddEquiv.ofBijective (D.fst.app (op0 U)).hom (D.fst_app_bijective _ H.v₁_op0)).trans
    (toOpenEquiv D.M₀ _ H.top₀).symm

/-- Sections of the glued sheaf on the second open are `M₁`. -/
def Datum.IsGluing.a₁ : Γ(D.glued, op1 U) ≃+ D.M₁ :=
  (AddEquiv.ofBijective (D.snd.app (op1 U)).hom (D.snd_app_bijective _ H.v₀_op1)).trans
    (toOpenEquiv D.M₁ _ H.top₁).symm

/-- Sections of the glued sheaf on the intersection are `M₀₁`. -/
def Datum.IsGluing.a₀₁ : Γ(D.glued, op01 U) ≃+ D.M₀₁ :=
  ((AddEquiv.ofBijective (D.fst.app (op01 U)).hom (D.fst_app_bijective _ H.v₁_op01)).trans
    (AddEquiv.ofBijective (D.v₀.app (op01 U)).hom H.v₀_op01)).trans
    (toOpenEquiv D.M₀₁ _ H.top₀₁).symm

theorem Datum.IsGluing.fst_eq (s : Γ(D.glued, op0 U)) :
    D.fst.app (op0 U) s = tilde.toOpen D.M₀ (D.j₀ ⁻¹ᵁ op0 U) (H.a₀ s) :=
  ((toOpenEquiv D.M₀ _ H.top₀).apply_symm_apply _).symm

theorem Datum.IsGluing.snd_eq (s : Γ(D.glued, op1 U)) :
    D.snd.app (op1 U) s = tilde.toOpen D.M₁ (D.j₁ ⁻¹ᵁ op1 U) (H.a₁ s) :=
  ((toOpenEquiv D.M₁ _ H.top₁).apply_symm_apply _).symm

theorem Datum.IsGluing.a₀₁_eq_iff (s : Γ(D.glued, op01 U)) (m : D.M₀₁) :
    H.a₀₁ s = m ↔ D.v₀.app (op01 U) (D.fst.app (op01 U) s) =
      tilde.toOpen D.M₀₁ (D.j₀₁ ⁻¹ᵁ op01 U) m :=
  (toOpenEquiv D.M₀₁ _ H.top₀₁).symm_apply_eq

theorem Datum.IsGluing.a₀_eq_iff (s : Γ(D.glued, op0 U)) (m : D.M₀) :
    H.a₀ s = m ↔ D.fst.app (op0 U) s = tilde.toOpen D.M₀ (D.j₀ ⁻¹ᵁ op0 U) m :=
  (toOpenEquiv D.M₀ _ H.top₀).symm_apply_eq

theorem Datum.IsGluing.a₁_eq_iff (s : Γ(D.glued, op1 U)) (m : D.M₁) :
    H.a₁ s = m ↔ D.snd.app (op1 U) s = tilde.toOpen D.M₁ (D.j₁ ⁻¹ᵁ op1 U) m :=
  (toOpenEquiv D.M₁ _ H.top₁).symm_apply_eq

theorem Datum.IsGluing.res₀ (s : Γ(D.glued, op0 U)) :
    H.a₀₁ (D.glued.presheaf.map (homOfLE (op01_le_op0 U)).op s) = D.ρ₀ (H.a₀ s) :=
  (H.a₀₁_eq_iff _ _).2 ((congrArg (D.v₀.app (op01 U)) ((D.fst_res _ s).trans
    ((congrArg _ (H.fst_eq s)).trans (toOpen_res_apply D.M₀ _ _)))).trans
      (pushRes_app_toOpen D.j₀ D.j₀₁ D.φ₀ D.h₀ D.ρ₀ _ _))

theorem Datum.IsGluing.res₁ (s : Γ(D.glued, op1 U)) :
    H.a₀₁ (D.glued.presheaf.map (homOfLE (op01_le_op1 U)).op s) = D.ρ₁ (H.a₁ s) :=
  (H.a₀₁_eq_iff _ _).2 ((D.sec_w _ _).trans ((congrArg (D.v₁.app (op01 U)) ((D.snd_res _ s).trans
    ((congrArg _ (H.snd_eq s)).trans (toOpen_res_apply D.M₁ _ _)))).trans
      (pushRes_app_toOpen D.j₁ D.j₀₁ D.φ₁ D.h₁ D.ρ₁ _ _)))

theorem Datum.IsGluing.smul₀ [Module A D.M₀] [IsScalarTower A D.R₀ D.M₀]
    (c : A) (s : Γ(D.glued, op0 U)) :
    H.a₀ ((Stacks.Cech.baseRingHom g (op0 U)).hom c • s) = c • H.a₀ s := by
  rw [H.a₀_eq_iff, Scheme.Modules.Hom.app_smul, H.fst_eq, ← algebraMap_smul D.R₀ c (H.a₀ s),
    map_smul]
  exact baseRingHom_smul g D.j₀ H.hj₀ (tilde D.M₀) (op0 U) c _

theorem Datum.IsGluing.smul₁ [Module A D.M₁] [IsScalarTower A D.R₁ D.M₁]
    (c : A) (s : Γ(D.glued, op1 U)) :
    H.a₁ ((Stacks.Cech.baseRingHom g (op1 U)).hom c • s) = c • H.a₁ s := by
  rw [H.a₁_eq_iff, Scheme.Modules.Hom.app_smul, H.snd_eq, ← algebraMap_smul D.R₁ c (H.a₁ s),
    map_smul]
  exact baseRingHom_smul g D.j₁ H.hj₁ (tilde D.M₁) (op1 U) c _

theorem Datum.IsGluing.smul₀₁ [Module A D.M₀₁] [IsScalarTower A D.R₀₁ D.M₀₁]
    (c : A) (s : Γ(D.glued, op01 U)) :
    H.a₀₁ ((Stacks.Cech.baseRingHom g (op01 U)).hom c • s) = c • H.a₀₁ s := by
  have h : D.v₀.app (op01 U) (D.fst.app (op01 U) s) =
      tilde.toOpen D.M₀₁ (D.j₀₁ ⁻¹ᵁ op01 U) (H.a₀₁ s) := (H.a₀₁_eq_iff s _).1 rfl
  rw [H.a₀₁_eq_iff, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, h,
    ← algebraMap_smul D.R₀₁ c (H.a₀₁ s), map_smul]
  exact baseRingHom_smul g D.j₀₁ H.hj₀₁ (tilde D.M₀₁) (op01 U) c _

/-- **The glued sheaf is modelled by the three modules.** -/
def Datum.IsGluing.model [Module A D.M₀] [Module A D.M₁] [Module A D.M₀₁]
    [IsScalarTower A D.R₀ D.M₀] [IsScalarTower A D.R₁ D.M₁] [IsScalarTower A D.R₀₁ D.M₀₁]
    (d : D.M₀ × D.M₁ →ₗ[A] D.M₀₁)
    (hd : ∀ x, d x = D.r₀ x.1 - D.r₁ x.2) : Model g U D.glued d where
  a₀ := H.a₀
  a₁ := H.a₁
  a₀₁ := H.a₀₁
  smul₀ := H.smul₀
  smul₁ := H.smul₁
  smul₀₁ := H.smul₀₁
  res₀ := fun s => (H.res₀ s).trans (by
    rw [hd]
    change D.r₀ (H.a₀ s) = D.r₀ (H.a₀ s) - D.r₁ 0
    rw [D.r₁_zero, sub_zero])
  res₁ := fun s => (H.res₁ s).trans (by
    rw [hd]
    change D.r₁ (H.a₁ s) = -(D.r₀ 0 - D.r₁ (H.a₁ s))
    rw [D.r₀_zero, zero_sub, neg_neg])

end Model

end Glue

end AbelianPetri.Spectral.TwoChart
