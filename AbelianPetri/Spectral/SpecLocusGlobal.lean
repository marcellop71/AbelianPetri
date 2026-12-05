/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.SpecLocusLine

/-!
# The spectral locus is the fibre of a closed subset of `X × 𝔸^M` (goal (4) of H3)

For a reference configuration `C : Config X` (`SpecLocusLine.lean`) with `M = dim C.m` and a
twist `d`, this file constructs the set

  `W = {z ∈ X × 𝔸^M | H¹(ℙ¹_{κ(z)}, (G ⊗ 𝒪(d)) twisted by N(z)) ≠ 0}`

and proves that it is closed and that its fibre over each `ℂ`-point `N` of `𝔸^M` is the locus
`cLocus C N d` of `SpecLocusLine.lean`. So `HasClosedLocus C d` holds for every reference
configuration, in particular for `Config.ofPencil` (a `Config` already carries quasi-coherence
and finite type, so no extra hypothesis is needed).

## Construction

* `lineOf g : Line X S` for any `S`-point `g : Spec S ⟶ X × 𝔸^M`: the line `{g} × ℙ¹` over the
  `ℂ`-structure `strOf g` of `S`, with the coordinates `coefOf g : Fin M → S` of `g` in `𝔸^M`.
  It is functorial: `lineOf_isBase` (the line of `Spec S' → Spec S → X × 𝔸^M` is the base
  change of the line of `g`).
* `locusSet C d`: the points `z` whose line over the residue field `κ(z)` has `H¹ ≠ 0`.
* `mem_locusSet_iff`: membership tested at any field point `Spec K → X × 𝔸^M` (via
  `nontrivial_H1_iff_of_field`).
* `mem_locusSet_ring`: for any ring `S` and `S`-point `g`, `g⁻¹ W` is the support of the finite
  `S`-module `H¹` (via `Line.IsBase.nontrivial_H1_iff`, at every prime, not only closed ones).
* `isClosed_locusSet`: closedness on the affine cover, since `Module.support` of `H¹` is closed
  (`isClosed_support_H1_line`) and `Spec Γ(V) → X × 𝔸^M` is an open immersion.
* `lineOf_pair`, `coefOf_pair`: at the `ℂ`-point `(a, N)` the line is `lineThrough a` and the
  coordinates are `N`, whence `locus_locusSet` and `hasClosedLocus`.

## The consumer form

`exists_galoisCoords_cLocus`: for countably many configurations `C j` with the same `m`, there
are Galois coordinates over a countable algebraically closed `k₁ ⊇ k` such that every
`σ ∈ Aut(ℂ / k₁)` carries `cLocus (C j) N d` onto `cLocus (C j) (σ N) d`. It is
`GaloisModelLocus.exists_galoisCoords_locus_act` applied to the sets `locusSet (C j) d`; the
`Fin.cast` only transports `dim (C j).m = dim m`.

## Not proved here

Nothing beyond the statements above; in particular no statement on the dimension or the
irreducible components of `W`, and the twist `d` and the configurations are fixed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

noncomputable section

namespace AbelianPetri.Spectral.SpecLocus

open LaurentPolynomial PencilFamily PencilChart FibreLine

attribute [local instance] specInst polyInst polyTower laurentInst laurentTower

/-! ### Ring maps of morphisms of affine schemes -/

section RingOf

variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S']

/-- The ring map of a morphism `Spec S ⟶ Spec A`. -/
def ringOf (h : Spec (.of S) ⟶ Spec (.of A)) : A →+* S := (Spec.preimage h).hom

theorem spec_ringOf (h : Spec (.of S) ⟶ Spec (.of A)) :
    Spec.map (CommRingCat.ofHom (ringOf h)) = h := by
  rw [ringOf, CommRingCat.ofHom_hom]
  exact Spec.map_preimage h

theorem ringOf_spec (φ : A →+* S) : ringOf (Spec.map (CommRingCat.ofHom φ)) = φ := by
  rw [ringOf, Spec.preimage_map]
  rfl

theorem spec_comp (φ : A →+* S) (ψ : S →+* S') :
    Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem spec_comp_assoc (φ : A →+* S) (ψ : S →+* S') {Z : Scheme.{0}}
    (h : Spec (.of A) ⟶ Z) :
    Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) ≫ h =
      Spec.map (CommRingCat.ofHom (ψ.comp φ)) ≫ h := by
  rw [← Category.assoc, spec_comp]

theorem ringOf_comp (φ : S →+* S') (h : Spec (.of S) ⟶ Spec (.of A)) :
    ringOf (Spec.map (CommRingCat.ofHom φ) ≫ h) = φ.comp (ringOf h) := by
  conv_lhs => rw [← spec_ringOf h]
  rw [spec_comp, ringOf_spec]

theorem ringOf_id : ringOf (𝟙 (Spec (.of A))) = RingHom.id A := by
  have := ringOf_spec (RingHom.id A)
  rwa [CommRingCat.ofHom_id, Spec.map_id] at this

end RingOf

/-! ### Laurent polynomials -/

section LMap

variable {R S : Type} [CommRing R] [CommRing S]

/-- `R[T, T⁻¹] → S[T, T⁻¹]` induced by `R → S`. -/
def lmapL (f : R →+* S) : LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.mapRingHom ℤ f

theorem lmapL_C (f : R →+* S) (a : R) : lmapL f (C a) = C (f a) :=
  AddMonoidAlgebra.mapRingHom_single f 0 a

theorem lmapL_T (f : R →+* S) (n : ℤ) : lmapL f (T n) = T n :=
  (AddMonoidAlgebra.mapRingHom_single f n 1).trans
    (congrArg (AddMonoidAlgebra.single n) (map_one f))

theorem lmapL_id : lmapL (RingHom.id R) = RingHom.id _ :=
  AddMonoidAlgebra.mapRingHom_id

theorem laurent_ringHom_ext {f g : LaurentPolynomial R →+* S} (h₁ : ∀ a, f (C a) = g (C a))
    (h₂ : ∀ n, f (T n) = g (T n)) : f = g :=
  AddMonoidAlgebra.ringHom_ext h₁ h₂

end LMap

/-! ### The line through a point of `X × 𝔸^M` with values in a ring -/

variable {X : Over (Spec (.of ℂ))}

variable (X) in
/-- `X × 𝔸^M`, the scheme of `GaloisModelLocus.lean`. -/
abbrev prodAff (M : ℕ) : Scheme.{0} :=
  (MonoidalCategoryStruct.tensorObj X (Locus.aff M)).left

variable (X) in
/-- The projection to `X`. -/
abbrev prX (M : ℕ) : prodAff X M ⟶ X.left :=
  (CartesianMonoidalCategory.fst X (Locus.aff M)).left

variable (X) in
/-- The projection to `𝔸^M`. -/
abbrev prA (M : ℕ) : prodAff X M ⟶ Spec (.of (MvPolynomial (Fin M) ℂ)) :=
  (CartesianMonoidalCategory.snd X (Locus.aff M)).left

variable (X) in
/-- The structure map. -/
abbrev strY (M : ℕ) : prodAff X M ⟶ Spec (.of ℂ) :=
  (MonoidalCategoryStruct.tensorObj X (Locus.aff M)).hom

theorem prX_hom (M : ℕ) : prX X M ≫ X.hom = strY X M := Over.w _

section LineOf

variable {M : ℕ} {S S' : Type} [CommRing S] [CommRing S']

/-- The `ℂ`-algebra structure of an `S`-point. -/
def strOf (g : Spec (.of S) ⟶ prodAff X M) : ℂ →+* S := ringOf (g ≫ strY X M)

/-- The coordinates in `𝔸^M` of an `S`-point. -/
def coefOf (g : Spec (.of S) ⟶ prodAff X M) : Fin M → S :=
  fun i => ringOf (g ≫ prA X M) (MvPolynomial.X i)

theorem gX_hom (g : Spec (.of S) ⟶ prodAff X M) :
    (g ≫ prX X M) ≫ X.hom = Spec.map (CommRingCat.ofHom (strOf g)) := by
  rw [Category.assoc, prX_hom, strOf, spec_ringOf]

/-- The line of an `S`-point `g`, on the chart `l`: `Spec S[l] → X × 𝔸¹`. -/
def lineOfL (g : Spec (.of S) ⟶ prodAff X M) : Spec (.of (Polynomial S)) ⟶ fam X :=
  pullback.lift (Spec.map (CommRingCat.ofHom Polynomial.C) ≫ g ≫ prX X M)
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (strOf g)))) (by
      rw [Category.assoc, gX_hom, spec_comp,
        spec_comp (algebraMap ℂ (Polynomial ℂ)) (Polynomial.mapRingHom (strOf g))]
      exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
        (RingHom.ext fun a => by simp))

/-- The punctured line of an `S`-point `g`: `Spec S[T, T⁻¹] → X × 𝔾_m`. -/
def lineOfLg (g : Spec (.of S) ⟶ prodAff X M) :
    Spec (.of (LaurentPolynomial S)) ⟶ famGm X :=
  pullback.lift (Spec.map (CommRingCat.ofHom (C : S →+* LaurentPolynomial S)) ≫ g ≫ prX X M)
    (Spec.map (CommRingCat.ofHom (lmapL (strOf g)))) (by
      rw [Category.assoc, gX_hom, spec_comp,
        spec_comp (algebraMap ℂ (LaurentPolynomial ℂ)) (lmapL (strOf g))]
      exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
        (RingHom.ext fun a => by
          rw [RingHom.comp_apply, RingHom.comp_apply, ← C_eq_algebraMap, lmapL_C]))

theorem lineOfL_zero (g : Spec (.of S) ⟶ prodAff X M) :
    lineOfLg g ≫ chart X (T 1) = Spec.map (CommRingCat.ofHom (chartZero S)) ≫ lineOfL g := by
  apply pullback.hom_ext
  · rw [Category.assoc, chart_famX, Category.assoc, lineOfLg, lineOfL, pullback.lift_fst,
      pullback.lift_fst, spec_comp_assoc]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫ g ≫ prX X M)
      (RingHom.ext fun a => by simp [chartZero_apply])
  · rw [Category.assoc, chart_famA, ← Category.assoc, lineOfLg, pullback.lift_snd,
      Category.assoc, lineOfL, pullback.lift_snd, gmTo_T_one, spec_comp, spec_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
      (Polynomial.ringHom_ext (fun a => by simp [chartZero_apply, lmapL_C])
        (by simp [chartZero_apply, lmapL_T]))

theorem lineOfL_inf (g : Spec (.of S) ⟶ prodAff X M) :
    lineOfLg g ≫ chart X (T (-1)) = Spec.map (CommRingCat.ofHom (chartInf S)) ≫ lineOfL g := by
  apply pullback.hom_ext
  · rw [Category.assoc, chart_famX, Category.assoc, lineOfLg, lineOfL, pullback.lift_fst,
      pullback.lift_fst, spec_comp_assoc]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫ g ≫ prX X M)
      (RingHom.ext fun a => by simp [chartInf_apply])
  · rw [Category.assoc, chart_famA, ← Category.assoc, lineOfLg, pullback.lift_snd,
      Category.assoc, lineOfL, pullback.lift_snd, gmTo_T_neg_one, spec_comp, spec_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
      (Polynomial.ringHom_ext (fun a => by simp [chartInf_apply, lmapL_C])
        (by simp [chartInf_apply, lmapL_T]))

/-- **The line `{z} × ℙ¹` through an `S`-point `z` of `X × 𝔸^M`**: the composite
`Spec S[l] → Spec S → X` and the coordinate `l`, over the `ℂ`-structure of `z`. -/
def lineOf (g : Spec (.of S) ⟶ prodAff X M) : Line X S where
  l := lineOfL g
  lg := lineOfLg g
  zero := lineOfL_zero g
  inf := lineOfL_inf g
  gmA := ⟨lmapL (strOf g), pullback.lift_snd _ _ _, lmapL_T _⟩

theorem lineOf_l (g : Spec (.of S) ⟶ prodAff X M) : (lineOf g).l = lineOfL g := rfl

theorem lineOf_lg (g : Spec (.of S) ⟶ prodAff X M) : (lineOf g).lg = lineOfLg g := rfl

theorem strOf_comp (φ : S →+* S') (g : Spec (.of S) ⟶ prodAff X M) :
    strOf (Spec.map (CommRingCat.ofHom φ) ≫ g) = φ.comp (strOf g) := by
  rw [strOf, Category.assoc, ringOf_comp, strOf]

theorem coefOf_comp (φ : S →+* S') (g : Spec (.of S) ⟶ prodAff X M) :
    coefOf (Spec.map (CommRingCat.ofHom φ) ≫ g) = φ ∘ coefOf g := by
  funext i
  simp only [coefOf, Category.assoc, ringOf_comp, RingHom.comp_apply, Function.comp_apply]

theorem Line.ext' {L L' : Line X S} (hl : L.l = L'.l) (hg : L.lg = L'.lg) : L = L' := by
  cases L
  cases L'
  cases hl
  cases hg
  rfl

/-- **Functoriality**: the line of `Spec S' → Spec S → X × 𝔸^M` is the base change of the line
of the `S`-point. -/
theorem lineOf_isBase [Algebra S S'] (g : Spec (.of S) ⟶ prodAff X M) :
    (lineOf g).IsBase (lineOf (Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ g)) where
  l := by
    rw [lineOf_l, lineOf_l]
    apply pullback.hom_ext
    · rw [Category.assoc, lineOfL, lineOfL, pullback.lift_fst, pullback.lift_fst,
        spec_comp_assoc, Category.assoc, spec_comp_assoc]
      exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫ g ≫ prX X M)
        (RingHom.ext fun a => by simp)
    · rw [Category.assoc, lineOfL, lineOfL, pullback.lift_snd, pullback.lift_snd, spec_comp,
        strOf_comp, Polynomial.mapRingHom_comp]
  lg := by
    rw [lineOf_lg, lineOf_lg]
    apply pullback.hom_ext
    · rw [Category.assoc, lineOfLg, lineOfLg, pullback.lift_fst, pullback.lift_fst,
        spec_comp_assoc, Category.assoc, spec_comp_assoc]
      refine congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫ g ≫ prX X M)
        (RingHom.ext fun a => ?_)
      rw [RingHom.comp_apply, RingHom.comp_apply]
      exact lmap_C a
    · rw [Category.assoc, lineOfLg, lineOfLg, pullback.lift_snd, pullback.lift_snd, spec_comp,
        strOf_comp]
      refine congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
        (laurent_ringHom_ext (fun a => ?_) (fun n => ?_))
      · rw [RingHom.comp_apply, lmapL_C, lmapL_C]
        exact lmap_C _
      · rw [RingHom.comp_apply, lmapL_T, lmapL_T]
        exact algebraMap_laurent_T n

end LineOf

/-! ### The set `W` -/

/-- `H¹` of the `N`-twisted restriction of `C` to `L`, twisted by `𝒪(d)`. -/
abbrev H1Of {S : Type} [CommRing S] (L : Line X S) (C : Config X) (c : Fin (dim C.m) → S)
    (d : ℤ) : Type :=
  (((L.gluing C).specTwist (L.specEnd C) c).twist d).H1

/-- The canonical point `Spec κ(z) → Y`. -/
abbrev resPt {Y : Scheme.{0}} (z : Y) : Spec (.of (Y.residueField z)) ⟶ Y :=
  Y.fromSpecResidueField z

variable (C : Config X) (d : ℤ)

/-- **The set `W ⊂ X × 𝔸^M`**: the points `z` at which `H¹` of the twisted restriction of `C`
to the line through `z` over the residue field `κ(z)` is not zero. -/
def locusSet : Set (prodAff X (dim C.m)) :=
  {z | Nontrivial (H1Of (lineOf (resPt z)) C (coefOf (resPt z)) d)}

/-- **Membership in `W` at any field point.** -/
theorem mem_locusSet_iff {K : Type} [Field K] (f : Spec (.of K) ⟶ prodAff X (dim C.m)) :
    f (IsLocalRing.closedPoint K) ∈ locusSet C d ↔
      Nontrivial (H1Of (lineOf f) C (coefOf f) d) := by
  obtain ⟨⟨z, ρ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K (prodAff X (dim C.m))).symm.surjective f
  rw [Scheme.SpecToEquivOfField_symm_apply]
  dsimp only
  have hz : (Spec.map ρ ≫ (prodAff X (dim C.m)).fromSpecResidueField z)
      (IsLocalRing.closedPoint K) = z :=
    (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)
  rw [hz]
  let : Algebra ((prodAff X (dim C.m)).residueField z) K := ρ.hom.toAlgebra
  have e : Spec.map ρ = Spec.map (CommRingCat.ofHom
      (algebraMap ((prodAff X (dim C.m)).residueField z) K)) := rfl
  rw [e, coefOf_comp]
  exact ((lineOf_isBase (resPt z)).nontrivial_H1_iff_of_field C _ d).symm

/-- `Spec Γ(Y, V) → Y` for an affine open `V`, with the source written as `Spec` of a type (so
that it is an `S`-point in the sense of `lineOf` without unfolding `Γ`). -/
def affOpenPt {Y : Scheme.{0}} {V : Y.Opens} (hV : IsAffineOpen V) : Spec (.of Γ(Y, V)) ⟶ Y :=
  hV.fromSpec

instance {Y : Scheme.{0}} {V : Y.Opens} (hV : IsAffineOpen V) : IsOpenImmersion (affOpenPt hV) :=
  hV.isOpenImmersion_fromSpec

theorem range_affOpenPt {Y : Scheme.{0}} {V : Y.Opens} (hV : IsAffineOpen V) :
    Set.range (affOpenPt hV) = V :=
  hV.range_fromSpec

/-- **At an `S`-point `g`, `W` pulls back to the support of a finite `S`-module.** -/
theorem mem_locusSet_ring {S : Type} [CommRing S] (g : Spec (.of S) ⟶ prodAff X (dim C.m))
    (p : PrimeSpectrum S) :
    g p ∈ locusSet C d ↔ p ∈ Module.support S (H1Of (lineOf g) C (coefOf g) d) := by
  have hp : (Spec.map (CommRingCat.ofHom (algebraMap S p.asIdeal.ResidueField)))
      (IsLocalRing.closedPoint p.asIdeal.ResidueField) = p :=
    PrimeSpectrum.ext (by
      change Ideal.comap (algebraMap _ _) (IsLocalRing.maximalIdeal _) = p.asIdeal
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
        Ideal.ker_algebraMap_residueField])
  have h2 := mem_locusSet_iff C d
    (Spec.map (CommRingCat.ofHom (algebraMap S p.asIdeal.ResidueField)) ≫ g)
  have h3 : (Spec.map (CommRingCat.ofHom (algebraMap S p.asIdeal.ResidueField)) ≫ g)
      (IsLocalRing.closedPoint p.asIdeal.ResidueField) = g p :=
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg _ hp)
  rw [h3] at h2
  refine h2.trans ?_
  rw [coefOf_comp, (lineOf_isBase g).nontrivial_H1_iff C (coefOf g) d]
  have : (⟨RingHom.ker (algebraMap S p.asIdeal.ResidueField), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum S) = p :=
    PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField _)
  rw [this]

/-- **`W` is closed.** -/
theorem isClosed_locusSet : IsClosed (locusSet C d) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  have hz' : z ∈ (⊤ : (prodAff X (dim C.m)).Opens) := trivial
  rw [← iSup_affineOpens_eq_top (prodAff X (dim C.m)), TopologicalSpace.Opens.mem_iSup] at hz'
  obtain ⟨V, hzV⟩ := hz'
  have hV : IsAffineOpen V.1 := V.2
  have hzr : z ∈ Set.range (affOpenPt hV) := by
    rw [range_affOpenPt]
    exact hzV
  obtain ⟨p, rfl⟩ := hzr
  refine ⟨affOpenPt hV '' (Module.support Γ(prodAff X (dim C.m), V.1)
      (H1Of (lineOf (affOpenPt hV)) C
        (coefOf (affOpenPt hV)) d))ᶜ, ?_, ?_, ⟨p, ?_, rfl⟩⟩
  · rintro _ ⟨q, hq, rfl⟩ hmem
    exact hq ((mem_locusSet_ring C d (affOpenPt hV) q).1 hmem)
  · exact (affOpenPt hV).isOpenEmbedding.isOpenMap _
      (isClosed_support_H1_line _ C _ d).isOpen_compl
  · exact fun h => hz ((mem_locusSet_ring C d (affOpenPt hV) p).2 h)

/-! ### `ℂ`-points -/

section Points

variable {M : ℕ} (a : unitOver ⟶ X) (N : Fin M → ℂ)

theorem pair_prX : (Locus.pair X M a N).left ≫ prX X M = a.left := by
  rw [← Over.comp_left, Locus.pair, CartesianMonoidalCategory.lift_fst]

theorem pair_prA : (Locus.pair X M a N).left ≫ prA X M =
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval N)) := by
  rw [← Over.comp_left, Locus.pair, CartesianMonoidalCategory.lift_snd]
  rfl

theorem strOf_pair : strOf (S := ℂ) (Locus.pair X M a N).left = RingHom.id ℂ :=
  (congrArg ringOf (Over.w (Locus.pair X M a N))).trans ringOf_id

theorem coefOf_pair : coefOf (S := ℂ) (Locus.pair X M a N).left = N := by
  funext i
  rw [coefOf, pair_prA, ringOf_spec, MvPolynomial.eval_X]

/-- At a `ℂ`-point `(a, N)` the line is the line through `a`. -/
theorem lineOf_pair :
    lineOf (S := ℂ) (Locus.pair X M a N).left = lineThrough a.left (Over.w a) := by
  apply Line.ext'
  · rw [lineOf_l]
    apply pullback.hom_ext
    · rw [lineOfL, pullback.lift_fst, pair_prX]
      exact (congrArg (· ≫ a.left) (congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
        Polynomial.algebraMap_eq.symm)).trans (lineAt_famX a.left (Over.w a)).symm
    · rw [lineOfL, pullback.lift_snd, strOf_pair, Polynomial.mapRingHom_id,
        CommRingCat.ofHom_id, Spec.map_id]
      exact (lineAt_famA a.left (Over.w a)).symm
  · rw [lineOf_lg]
    apply pullback.hom_ext
    · rw [lineOfLg, pullback.lift_fst, pair_prX]
      exact (congrArg (· ≫ a.left) (congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
        (RingHom.ext fun c => C_eq_algebraMap c))).trans (lineGmAt_famGmX a.left (Over.w a)).symm
    · rw [lineOfLg, pullback.lift_snd, strOf_pair, lmapL_id, CommRingCat.ofHom_id, Spec.map_id]
      exact (lineGmAt_famGmA a.left (Over.w a)).symm

end Points

/-- **The fibres of `W` over the `ℂ`-points of `𝔸^M` are the loci `C_j(N)`.** -/
theorem locus_locusSet (N : Fin (dim C.m) → ℂ) :
    Locus.locus X (dim C.m) (locusSet C d) N = cLocus C N d := by
  ext a
  change (Locus.pair X (dim C.m) a N).left (IsLocalRing.closedPoint ℂ) ∈ locusSet C d ↔ _
  rw [mem_locusSet_iff C d (Locus.pair X (dim C.m) a N).left, lineOf_pair, coefOf_pair]
  rfl

/-- **Goal (4) of H3**: `C_j(N)` is the fibre over `N` of a closed subset of `X × 𝔸^M`. -/
theorem hasClosedLocus : HasClosedLocus C d :=
  ⟨locusSet C d, isClosed_locusSet C d, locus_locusSet C d⟩

/-- The same with the number of coordinates given up to an equality. -/
theorem exists_closed_locus_cast {M : ℕ} (h : dim C.m = M) :
    ∃ W : Set (prodAff X M), IsClosed W ∧
      ∀ N : Fin M → ℂ, Locus.locus X M W N = cLocus C (N ∘ Fin.cast h) d := by
  subst h
  exact ⟨locusSet C d, isClosed_locusSet C d, fun N => locus_locusSet C d N⟩

/-- **The consumer form for `GaloisModelLocus`**: for countably many reference configurations
with the same `m` (for instance `Config.ofPencil` of each type `j ∈ J_x`), there are Galois
coordinates over a countable algebraically closed field `k₁ ⊇ k` such that every
`σ ∈ Aut(ℂ / k₁)` carries `C_j(N)` to `C_j(σ N)`. -/
theorem exists_galoisCoords_cLocus (X : Over (Spec (.of ℂ))) [GrpObj X] [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (hdim : topologicalKrullDim X.left = 2)
    (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L] {n : ℕ}
    (b : Fin n → Γ(L, ⊤)) (m : ℕ) {I : Type} [Countable I] (C : I → Config X)
    (hm : ∀ j, (C j).m = m) (d : ℤ) (k : Subfield ℂ) [Countable k] :
    ∃ G : GaloisCoords X L b, Countable G.k₁ ∧ IsAlgClosed G.k₁ ∧ k ≤ G.k₁ ∧
      ∀ (j : I) (σ : ℂ ≃ₐ[G.k₁] ℂ) (N : Fin (dim m) → ℂ),
        cLocus (C j) ((fun i => σ (N i)) ∘ Fin.cast (congrArg dim (hm j))) d =
          G.toGaloisData.act σ '' cLocus (C j) (N ∘ Fin.cast (congrArg dim (hm j))) d := by
  choose Z hZ hZN using fun j => exists_closed_locus_cast (C j) d (congrArg dim (hm j))
  obtain ⟨G, h1, h2, h3, h⟩ := exists_galoisCoords_locus_act X hdim L b (dim m) Z hZ k
  exact ⟨G, h1, h2, h3, fun j σ N => by rw [← hZN, ← hZN]; exact h j σ N⟩

end AbelianPetri.Spectral.SpecLocus
