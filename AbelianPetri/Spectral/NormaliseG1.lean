/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.Spectral.Normalise
import AbelianPetri.IncidenceRational
import AbelianPetri.Spectral.Mobius
import AbelianPetri.IncidenceCurve

/-!
# G1 at a point: from a generic Möbius relation to `NormalisationAt` (plan J v3, G1)

Target: `Normalise.NormalisationAt X L n x Z` for `Z = refZ X L n x`, the incidence
`zSet L φ₀ q₀` of one pencil over `x` chosen from `x` alone (`Classical.choice` over
`PencilAt X L n x`; `∅` if there is none, and then `NormalisationAt` is vacuous). The pencils
over `x` are bundled in `PencilAt X L n x`: exactly the binders of `NormalisationAt`.

## The reduction

Two pencils `P`, `P'` over `x`, incidences `Z = Z_φ`, `Z' = Z_{φ'}` (sets of `ℂ`-points of
`X × 𝔸¹`, `Normalise.zSet`).

1. **(B1, not proved.)** `x` is the generic point of a component `Γ_x` of `Γ' := supp 𝒯`
   (`RationalQuotientDatum.fst_subset`, `fst_image_inZ_eq_curve`, `DegreeGMinusOne.dualCurve`;
   `x` is not closed because the datum's `cover` and the infinite dual curve forbid it), and
   `Γ' = K(L)·Γ_x` (D3); some component `Z₁` of the closed incidence of `φ`
   (`isClosed_inZ`) has `genPt X Z₁ = x`.
2. **(Repair (B), not proved.)** `Z₁ → Γ_x` is birational, so `l_φ := coordOf (redA Z₁)` lies in
   `κ(x)` through `Rigidity.stalkToFF`: in characteristic `0`, `[ℂ(Z₁) : κ(x)]` is at most the
   number of closed points of a general fibre, which is `1` off `A₂ ∪ K(L)` (`A₂` finite,
   `Theta.exists_A2_finite_lmE`; one `l` per `a` with `dim Hom(P_a, E) = 1`,
   `PencilPointwise.finite_eigen_of_shortExact`). **Why (B) and not (A).** (A) needs the
   endomorphism `δ_φ δ_q⁻¹` of `𝒯` to act on an open of `Γ` by a scalar regular function whose
   value at `a` is `l`, with `𝒯|_Γ` invertible there: `Theta/Transform.lean` has the connecting
   maps `Phiδ` and their naturality, but `Theta/A2Finite.lean` gives only the dimension of a
   fibre of `𝒯` and `Theta/Bound.lean` only `I ⊆ J` (it says that `im u ≅ P ⊗ 𝒪_Γ` is not
   proved). (B) needs only commutative algebra: `DegreeFibre.finrank_le_of_infinite_fibres_of_aeval`
   (degree `≤` points of a general fibre) is proved over `ℂ[T]`; it has to be stated over the
   ring of an affine open of `Γ_x`, and the map `Z₁ → Γ_x` built from `toX`. So (B) is cheaper.
3. **(Not proved, except the algebra.)** `H_x`, the image in `Aut κ(x)` of the stabiliser of
   `Γ_x` in `K(L) ⋊ {±1}`, acts faithfully, fixes `l_φ` (a fibre of `Z_φ` over `l` is a full
   class pair `±c`, `K(L)`-stable) and `[κ(x) : ℂ(l_φ)] ≤ |H_x|`
   (`IncidenceDegree.finrank_adjoin_coordOf_le_of_closedPoints` on `Γ_x`); likewise for `φ'`.
   Then `l_{φ'} (c l_φ + d) = a l_φ + b`, `ad - bc ≠ 0`: **`exists_mobius_of_fixedPoints`
   (proved here**, from `IncidenceCurve.fixedPoints_eq_adjoin` and
   `exists_mobius_of_adjoin_eq`).
4. **(Not proved.)** Evaluated at the closed points `a` of a dense open of `Γ_x` (off `A₂`,
   `K(L)` and the poles), where `Z_φ ∩ ({a} × 𝔸¹) = {l_φ(a)}`, carried to `Γ' = K(L)·(±Γ_x)` by
   invariance, and with empty fibres off `Γ'` in both: the fibres of `Z'` over `l` and of `Z` over
   `M(l)` agree off finitely many `l` (the finitely many bad points carry finitely many `l`).
   This is **`GenericMobius Z Z'`**, and steps 1–4 for every pair are **`G1Core X L n x`**:
   the one input this file does not prove.
5. **(Proved.)** `mobius_c_eq_zero`: `c = 0`, i.e. `M(∞) = ∞`. The basis
   `(dφ - bq, aq - cφ)` of the first pencil has incidence `Z ∘ M` off the pole `l₀ = -d/c` and
   `ker q` over `l₀`, whose points lie over `K(L)` (D4, `exists_hom_kernel_q_ne_zero_iff`). It
   is closed (`isClosed_inZ`, valid for every basis of the pencil) and agrees with `Z'` off a
   finite set, so the two share a point over `l₀` (`exists_ptIn_inter_of_infinite`, `X` proper)
   which cannot lie over `K(L)` (`phi_ne_zero_of_inZ`).
6. **(Proved.)** Equality of the sets, not of closures: `inZ_iff_of_eqOn_compl_finite`. Two
   closed incidences agreeing over all but finitely many `l` share a point over EVERY `l`
   (`exists_ptIn_inter_of_infinite`: the closure of the common part dominates `𝔸¹`,
   `isDominant_redA`, and has a point over every `l`, `exists_ptIn_of_isDominant`), and one
   common point fixes the whole fibre, which is `{b : φ_L(b) = ± φ_L(p)}`
   (`phi_eq_or_eq_neg_of_inZ`, `inZ_of_phi_eq`, `inZ_inv`). The finitely many exceptional `l`
   of step 4 (in particular those over `A₂` and the branch values) are covered by this, so the
   `zSet`s are equal as `G2`/`G3` of `Normalise` consume them. `affineRelated_of_genericMobius`
   assembles 5 and 6 with `zSet_affine`.
7. **(Proved.)** `normalisationAt_of_g1Core`, and `normalisationTypes_of_g1Core` (contract
   (i) + (ii) of `Normalise`, with `branchSet_refZ_finite`).

## Is `NormalisationAt` the right statement?

Steps 5–7 use only the standing hypotheses (`hdim`, `hamp`, `2 ≤ n`, `h⁰(L) = n`, `hNS`) and
the pencil data; no general position of `φ` and no non-closedness of `x` is used by them. Steps
1–4 use the finiteness of `A₂`, which `Theta` proves only from normal forms of a pencil with
`φ - l q` and `q - l φ` epi. These two hypotheses, with the quasi-coherence instances and `hQ`,
are therefore binders of `NormalisationAt` and fields of `PencilAt` (added after the first
version of this file; `Normalise.normalisationTypes` and `Count.SpectralTypes` have them in
scope, so nothing downstream changes). The proof of step 4 from finitely many inputs is in
`NormaliseG1Core*.lean`.

## NOT proved

* `G1Core X L n x` (steps 1–4): stated as a hypothesis (`GenericMobius` for every pair of
  pencils over `x`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.Zeta
open TopologicalSpace IntermediateField
open scoped CategoryTheory.MonObj

namespace AbelianPetri.Spectral.Normalise

open Stacks.AlgebraicGeometry.ReflexiveModules
open KLVanish DegDiv ExceptionalCurveContraction PencilIncidenceFibres
open DegreeGMinusOne (dualCurve PtIn)
open AbelianPetri.PencilFamily PencilIncidence IncidenceScheme IncidenceRational
open AbelianPetri.Rigidity (genPt)

attribute [local instance] AlgebraicGeometry.modulesLinear

/-! ### The closure step: two closed incidences sharing infinitely many `l` meet over every `l` -/

section Closure

variable {X : Over (Spec (.of ℂ))} [IsProper X.hom]

/-- **Two closed sets of `X × 𝔸¹` with a common part over infinitely many `l` meet over every
`l`.** The closure `V` of the common part `T` is closed, contained in both, and dominates `𝔸¹`
(`isDominant_redA`); `X` is proper, so `V` has a `ℂ`-point over every `l`
(`exists_ptIn_of_isDominant`). This replaces "the closures of `Z_φ` agree" by a statement about
points of the sets themselves. -/
theorem exists_ptIn_inter_of_infinite {Z₁ Z₂ : Set (fam X)} (h₁ : IsClosed Z₁)
    (h₂ : IsClosed Z₂) (T : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ))
    (hT : ∀ p ∈ T, PtIn X Z₁ p.1 p.2 ∧ PtIn X Z₂ p.1 p.2) (hinf : (Prod.snd '' T).Infinite)
    (l : ℂ) : ∃ a, PtIn X Z₁ a l ∧ PtIn X Z₂ a l := by
  let V : Closeds (fam X) := ⟨closure ((fun p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ =>
    (incPt p.1 p.2).base (IsLocalRing.closedPoint ℂ)) '' T), isClosed_closure⟩
  have hsub : (V : Set (fam X)) ⊆ Z₁ ∩ Z₂ := closure_minimal (by
    rintro _ ⟨p, hp, rfl⟩
    exact hT p hp) (h₁.inter h₂)
  have : IsDominant (redA V) := isDominant_redA V (hinf.mono (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.1, subset_closure ⟨p, hp, rfl⟩⟩))
  obtain ⟨a, ha⟩ := exists_ptIn_of_isDominant V l
  exact ⟨a, (hsub ha).1, (hsub ha).2⟩

end Closure

/-! ### The field-theoretic step: two invariant generators differ by a Möbius map -/

section Field

/-- **Two generators of the same fixed field differ by a Möbius map.** For a finite group `G`
acting faithfully on `F` over `k`, and `l, l' ∈ F^G` with `[F : k(l)] ≤ |G|`,
`[F : k(l')] ≤ |G|`, `l` transcendental: `k(l) = F^G = k(l')`
(`IncidenceCurve.fixedPoints_eq_adjoin`, Artin) and `l' (c l + d) = a l + b`, `ad - bc ≠ 0`
(`exists_mobius_of_adjoin_eq`). This is the algebra of v2 G1, for `F = κ(x)` and `G = H_x`. -/
theorem exists_mobius_of_fixedPoints {k F : Type*} [Field k] [Field F] [Algebra k F]
    (G : Type*) [Group G] [Fintype G] [MulSemiringAction G F] [SMulCommClass G k F]
    [FaithfulSMul G F] {l l' : F} (hl : ∀ g : G, g • l = l) (hl' : ∀ g : G, g • l' = l')
    (htr : Transcendental k l) [FiniteDimensional k⟮l⟯ F] [FiniteDimensional k⟮l'⟯ F]
    (hdeg : Module.finrank k⟮l⟯ F ≤ Fintype.card G)
    (hdeg' : Module.finrank k⟮l'⟯ F ≤ Fintype.card G) :
    ∃ a b c d : k, a * d - b * c ≠ 0 ∧
      l' * (algebraMap k F c * l + algebraMap k F d) = algebraMap k F a * l + algebraMap k F b :=
  exists_mobius_of_adjoin_eq htr ((IncidenceCurve.fixedPoints_eq_adjoin G l' hl' hdeg').symm.trans
    (IncidenceCurve.fixedPoints_eq_adjoin G l hl hdeg))

end Field

/-! ### The pencils over a point -/

section Pencil

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **A pencil over `x`**: the data `NormalisationAt` (and `Count.SpectralTypes`) quantify over,
bundled: a smooth `C_t` of genus `n + 1`, `D` with `h⁰(D) = 2`, `deg D = n`, base-point free, a
rational quotient datum over `x`, the canonical sequence `0 → 𝒪^m → E → Q → 0` with quotient
`q ≠ 0`, `φ : E → Q` not in `ℂ q`, and the pencil in general position (`φ - l q`, `q - l φ`
epi, with the quasi-coherence instances and `hQ`, as in `Count.SpectralTypes`). -/
structure PencilAt (n : ℕ) (x : X.left) where
  /-- The section cutting out the curve. -/
  t : Γ(L, ⊤)
  [isProper : IsProper (curveOf X L t)]
  [smooth : Smooth (curveOf X L t)]
  [isCurve : IsCurve ℂ (curveOf X L t)]
  [noeth : IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
  /-- The pencil divisor. -/
  D : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ
  /-- A canonical divisor. -/
  K : ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme →₀ ℤ
  hKc : IsCanonicalDivisor (curveOf X L t) K
  /-- The sections defining the Lazarsfeld–Mukai bundle. -/
  s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections
  hD : IsBasePointFree (curveOf X L t) D
  hs : IsLMData L t D s
  h2 : h0 (curveOf X L t) D = 2
  hdeg : divDeg D = n
  hg : IsSmoothCurveOfGenus X L t (n + 1)
  datum : ∃ (Z₀ : Closeds (fam X)) (_ : IsIntegral (redSub Z₀)),
    RationalQuotientDatum X L t D K Z₀ ∧ genPt X Z₀ = x
  /-- The rank of the trivial subsheaf. -/
  m : ℕ
  /-- The trivial subsheaf. -/
  j : trivialSheaf X.left m ⟶ lmE _ s
  /-- The canonical quotient. -/
  q : lmE _ s ⟶ pushedLineBundle L t (K - D)
  w : j ≫ q = 0
  hS : (ShortComplex.mk j q w).ShortExact
  /-- The second homomorphism. -/
  φ : lmE _ s ⟶ pushedLineBundle L t (K - D)
  hq : q ≠ 0
  hφ : ∀ c : ℂ, φ ≠ c • q
  [qcE : (lmE _ s).IsQuasicoherent]
  [qcQ : (pushedLineBundle L t (K - D)).IsQuasicoherent]
  hQ : (pushedLineBundle L t (K - D)).IsFiniteType
  hepi : ∀ l : ℂ, Epi (φ - l • q)
  hepi' : ∀ l : ℂ, Epi (q - l • φ)

attribute [instance] PencilAt.isProper PencilAt.smooth PencilAt.isCurve PencilAt.noeth
  PencilAt.qcE PencilAt.qcQ

variable {X L}

/-- The incidence `Z_φ` of a pencil over `x`. -/
abbrev PencilAt.zSet {n : ℕ} {x : X.left} (P : PencilAt X L n x) :
    Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ) :=
  Normalise.zSet L P.φ P.q

/-- **The missing input of G1 (not proved here): a generic Möbius relation.** Off a finite set
of values `l` (and off the pole), the fibre of `Z'` over `l` is the fibre of `Z` over
`M(l) = (a l + b)/(c l + d)`. On paper this is what `ℂ(l) = κ(x)^{H_x} = ℂ(l')` gives when it
is evaluated at the closed points of a dense open of `Γ_x` (module docstring, step 3). -/
def GenericMobius (Z Z' : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ)) : Prop :=
  ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∃ S : Set ℂ, S.Finite ∧
    ∀ l ∉ S, c * l + d ≠ 0 → ∀ p, (p, (a * l + b) / (c * l + d)) ∈ Z ↔ (p, l) ∈ Z'

omit [GrpObj X] [IsAbelianVariety ℂ X] in
/-- `u • φ + v • q = 0` forces `u = v = 0` when `q ≠ 0` and `φ ∉ ℂ q`. -/
theorem eq_zero_of_smul_add_smul {E Q : X.left.Modules} {φ q : E ⟶ Q} (hq : q ≠ 0)
    (hφ : ∀ c : ℂ, φ ≠ c • q) {u v : ℂ} (h : u • φ + v • q = 0) : u = 0 ∧ v = 0 := by
  have hu : u = 0 := by
    by_contra hu
    refine hφ (-v / u) ?_
    have e : u • φ = (-v) • q := by rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, h]
    calc φ = u⁻¹ • (u • φ) := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
      _ = (-v / u) • q := by rw [e, smul_smul, div_eq_inv_mul]
  subst hu
  rw [zero_smul, zero_add] at h
  exact ⟨rfl, (smul_eq_zero.1 h).resolve_right hq⟩

end Pencil


/-! ### One pencil: closedness, the fibre structure, D4 -/

section One

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ}
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)
  {x : X.left}

include hdim hamp hn hh0 hNS

/-- **`Z` is closed**, for any basis `(φ'', q'')` of a pencil on the curve of `P`
(`PencilIncidenceFibres.isClosed_inZ`; no exactness, no epimorphism is used). -/
theorem PencilAt.exists_isClosed (P : PencilAt X L n x)
    (φ'' q'' : lmE _ P.s ⟶ pushedLineBundle L P.t (P.K - P.D)) (hq'' : q'' ≠ 0)
    (hφ'' : ∀ c : ℂ, φ'' ≠ c • q'') :
    ∃ W : Set (fam X), IsClosed W ∧ ∀ a l, PtIn X W a l ↔ InZ L φ'' q'' a l :=
  isClosed_inZ hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs q'' φ'' hq'' hφ''

/-- **The fibre of `Z` over `l` is a union of classes `±c`**: `(a, l) ∈ Z` and
`φ_L(b) = ± φ_L(a)` give `(b, l) ∈ Z` (`inZ_of_phi_eq`, and `inZ_inv` when `2 φ_L(a) ≠ 0`). -/
theorem PencilAt.inZ_of_phi (P : PencilAt X L n x)
    (φ'' q'' : lmE _ P.s ⟶ pushedLineBundle L P.t (P.K - P.D)) (hφ'' : ∀ c : ℂ, φ'' ≠ c • q'')
    {a b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l : ℂ} (ha : InZ L φ'' q'' a l)
    (hb : KL.phi X L b = KL.phi X L a ∨ KL.phi X L b = -KL.phi X L a) : InZ L φ'' q'' b l := by
  rcases hb with hb | hb
  · exact inZ_of_phi_eq L φ'' q'' hb ha
  · by_cases h2a : 2 • KL.phi X L a = 0
    · refine inZ_of_phi_eq L φ'' q'' (hb.trans ?_) ha
      rw [two_nsmul] at h2a
      exact (eq_neg_of_add_eq_zero_left h2a).symm
    · have hi := inZ_inv hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2 q'' φ'' hφ''
        ha h2a
      exact inZ_of_phi_eq L φ'' q'' (hb.trans (phi_inv L a).symm) hi

/-- **One fibre carries one pair of classes** (`phi_eq_or_eq_neg_of_inZ`). -/
theorem PencilAt.phi_of_inZ (P : PencilAt X L n x)
    (φ'' q'' : lmE _ P.s ⟶ pushedLineBundle L P.t (P.K - P.D)) (hφ'' : ∀ c : ℂ, φ'' ≠ c • q'')
    {a b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l : ℂ} (ha : InZ L φ'' q'' a l)
    (hb : InZ L φ'' q'' b l) : KL.phi X L b = KL.phi X L a ∨ KL.phi X L b = -KL.phi X L a :=
  phi_eq_or_eq_neg_of_inZ hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2 q'' φ''
    hφ'' l ha hb

/-- **The eigenvalue takes infinitely many values** on `Z_φ ∖ (K(L) × 𝔸¹)`
(`infinite_snd_image_inZ`, with the dual curve infinite,
`DualCurveInfinite.globalDualCurveInfinite`). -/
theorem PencilAt.infinite_snd (P : PencilAt X L n x) :
    (Prod.snd '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
      KL.phi X L p.1 ≠ 0 ∧ InZ L P.φ P.q p.1 p.2}).Infinite := by
  have hinf : (KL.phi X L '' dualCurve X L P.t P.D P.K).Infinite :=
    DualCurveInfinite.globalDualCurveInfinite L hdim hamp n hn hh0 hNS P.t P.hg P.D P.K P.hKc
      P.hD P.h2 P.hdeg
  have hcurve : {y | KL.phi X L y ≠ 0 ∧ ∃ u : fibreBundle L y ⟶ lmE _ P.s, u ≠ 0} =
      dualCurve X L P.t P.D P.K :=
    (fst_image_inZ_eq hdim hamp n hn hh0 hNS P.t P.D P.K P.s P.hD P.hs P.j P.q P.w P.hS
      P.φ).symm.trans
      (fst_image_inZ_eq_curve hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.j P.q
        P.w P.hS P.φ)
  exact infinite_snd_image_inZ hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.j P.q
    P.w P.hS P.φ P.hφ (by rwa [hcurve])

/-- **D4 at `∞` for `P`**: `Hom(P_a, ker q) ≠ 0 ↔ φ_L(a) = 0`. -/
theorem PencilAt.hom_kernel_q_iff (P : PencilAt X L n x) (a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
    (∃ u : fibreBundle L a ⟶ kernel P.q, u ≠ 0) ↔ KL.phi X L a = 0 :=
  exists_hom_kernel_q_ne_zero_iff hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2
    P.j P.q P.w P.hS P.hq P.φ P.hφ P.hdeg P.hg a

/-- **D4 at finite `l` for `P`**: no point of `Z_φ` lies over `K(L)`. -/
theorem PencilAt.phi_ne_zero (P : PencilAt X L n x) {a : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X}
    {l : ℂ} (h : InZ L P.φ P.q a l) : KL.phi X L a ≠ 0 :=
  phi_ne_zero_of_inZ hdim hamp n hn hh0 hNS P.t P.D P.K P.hKc P.s P.hD P.hs P.h2 P.j P.q P.w P.hS
    P.hq P.φ P.hφ P.hdeg P.hg h

end One


/-! ### Two pencils: G1 from the generic Möbius relation -/

section Two

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X] {L : X.left.Modules}
  [Stacks.Ample.IsInvertibleModule X.left L]
  (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ}
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)
  {x : X.left}

include hdim hamp hn hh0 hNS

/-- **Equality of fibres from one common point.** If two incidences (bases `(φ₁, q₁)` of a
pencil on the curve of `P₁`, `(φ₂, q₂)` on that of `P₂`) share the point `(p, l)`, their fibres
over `l` agree: each is `{b : φ_L(b) = ± φ_L(p)}` (`phi_of_inZ`, `inZ_of_phi`). -/
theorem inZ_iff_of_common (P₁ P₂ : PencilAt X L n x)
    (φ₁ q₁ : lmE _ P₁.s ⟶ pushedLineBundle L P₁.t (P₁.K - P₁.D)) (hφ₁ : ∀ c : ℂ, φ₁ ≠ c • q₁)
    (φ₂ q₂ : lmE _ P₂.s ⟶ pushedLineBundle L P₂.t (P₂.K - P₂.D)) (hφ₂ : ∀ c : ℂ, φ₂ ≠ c • q₂)
    {p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X} {l : ℂ} (h₁ : InZ L φ₁ q₁ p l) (h₂ : InZ L φ₂ q₂ p l)
    (b : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) : InZ L φ₁ q₁ b l ↔ InZ L φ₂ q₂ b l :=
  ⟨fun hb => P₂.inZ_of_phi hdim hamp hn hh0 hNS φ₂ q₂ hφ₂ h₂
      (P₁.phi_of_inZ hdim hamp hn hh0 hNS φ₁ q₁ hφ₁ h₁ hb),
    fun hb => P₁.inZ_of_phi hdim hamp hn hh0 hNS φ₁ q₁ hφ₁ h₁
      (P₂.phi_of_inZ hdim hamp hn hh0 hNS φ₂ q₂ hφ₂ h₂ hb)⟩

/-- **Equality of incidences from equality off finitely many `l`.** If the incidences of
`(φ₁, q₁)` (on `P₁`) and `(φ₂, q₂)` (on `P₂`) have the same fibres over every `l ∉ S`, `S`
finite, and the first has points over infinitely many `l`, they are equal: the common part is
closed in both and has a point over every `l` (`exists_ptIn_inter_of_infinite`), and one common
point fixes a fibre (`inZ_iff_of_common`). -/
theorem inZ_iff_of_eqOn_compl_finite (P₁ P₂ : PencilAt X L n x)
    (φ₁ q₁ : lmE _ P₁.s ⟶ pushedLineBundle L P₁.t (P₁.K - P₁.D)) (hq₁ : q₁ ≠ 0)
    (hφ₁ : ∀ c : ℂ, φ₁ ≠ c • q₁)
    (φ₂ q₂ : lmE _ P₂.s ⟶ pushedLineBundle L P₂.t (P₂.K - P₂.D)) (hq₂ : q₂ ≠ 0)
    (hφ₂ : ∀ c : ℂ, φ₂ ≠ c • q₂) {S : Set ℂ} (hS : S.Finite)
    (heq : ∀ l ∉ S, ∀ p, InZ L φ₁ q₁ p l ↔ InZ L φ₂ q₂ p l)
    (hinf : (Prod.snd '' {p : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
      InZ L φ₁ q₁ p.1 p.2}).Infinite)
    (p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) (l : ℂ) : InZ L φ₁ q₁ p l ↔ InZ L φ₂ q₂ p l := by
  obtain ⟨W₁, hW₁, hm₁⟩ := P₁.exists_isClosed hdim hamp hn hh0 hNS φ₁ q₁ hq₁ hφ₁
  obtain ⟨W₂, hW₂, hm₂⟩ := P₂.exists_isClosed hdim hamp hn hh0 hNS φ₂ q₂ hq₂ hφ₂
  let T := {r : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ | InZ L φ₁ q₁ r.1 r.2 ∧ r.2 ∉ S}
  have hT : ∀ r ∈ T, PtIn X W₁ r.1 r.2 ∧ PtIn X W₂ r.1 r.2 := fun r hr =>
    ⟨(hm₁ _ _).2 hr.1, (hm₂ _ _).2 ((heq r.2 hr.2 r.1).1 hr.1)⟩
  have hTinf : (Prod.snd '' T).Infinite := by
    refine (hinf.sdiff hS).mono ?_
    rintro _ ⟨⟨r, hr, rfl⟩, hrS⟩
    exact ⟨r, ⟨hr, hrS⟩, rfl⟩
  obtain ⟨p₀, h₁, h₂⟩ := exists_ptIn_inter_of_infinite hW₁ hW₂ T hT hTinf l
  exact inZ_iff_of_common hdim hamp hn hh0 hNS P₁ P₂ φ₁ q₁ hφ₁ φ₂ q₂ hφ₂ ((hm₁ _ _).1 h₁)
    ((hm₂ _ _).1 h₂) p

/-- **G1, the Möbius map is affine (D4).** In a generic Möbius relation between the incidences
of two pencils over `x`, the coefficient `c` vanishes. Otherwise the basis
`(d φ - b q, a q - c φ)` of the first pencil has incidence `Z_φ ∘ M` off the pole
`l₀ = -d/c`, and `ker q` over `l₀`, whose points are those over `K(L)` (D4,
`exists_hom_kernel_q_ne_zero_iff`); it agrees with `Z_{φ'}` over all but finitely many `l`, so
the two closed sets share a point over `l₀` (`exists_ptIn_inter_of_infinite`), which would lie
over `K(L)` and, being in `Z_{φ'}`, not over `K(L)` (`phi_ne_zero_of_inZ`). -/
theorem mobius_c_eq_zero (P P' : PencilAt X L n x) {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    {S : Set ℂ} (hS : S.Finite)
    (hrel : ∀ l ∉ S, c * l + d ≠ 0 →
      ∀ p, (p, (a * l + b) / (c * l + d)) ∈ P.zSet ↔ (p, l) ∈ P'.zSet) : c = 0 := by
  by_contra hc
  set l₀ : ℂ := -d / c with hl₀
  have hpole : c * l₀ + d = 0 := by rw [hl₀]; field_simp; ring
  have hval : a * l₀ + b ≠ 0 := by
    intro h0
    apply hdet
    have : c * (a * l₀ + b) = 0 := by rw [h0, mul_zero]
    rw [hl₀] at this
    field_simp at this
    linear_combination -this
  let φ'' := d • P.φ - b • P.q
  let q'' := a • P.q - c • P.φ
  have hq'' : q'' ≠ 0 := fun h0 => hc (by
    have h1 : (-c) • P.φ + a • P.q = 0 := by rw [← h0]; simp only [q'']; module
    exact neg_eq_zero.1 (eq_zero_of_smul_add_smul P.hq P.hφ h1).1)
  have hφ'' : ∀ e : ℂ, φ'' ≠ e • q'' := fun e h0 => hdet (by
    have h1 : (d + e * c) • P.φ + (-b - e * a) • P.q = 0 := by
      have h2 : φ'' - e • q'' = 0 := by rw [h0, sub_self]
      rw [← h2]; simp only [φ'', q'']; module
    obtain ⟨h3, h4⟩ := eq_zero_of_smul_add_smul P.hq P.hφ h1
    linear_combination a * h3 + c * h4)
  have hlin : ∀ l : ℂ, φ'' - l • q'' = (c * l + d) • P.φ - (a * l + b) • P.q := fun l => by
    simp only [φ'', q'']; module
  -- the basis `(φ'', q'')` has incidence `Z_φ ∘ M` off the pole
  have hgen : ∀ l : ℂ, c * l + d ≠ 0 → ∀ p,
      InZ L φ'' q'' p l ↔ InZ L P.φ P.q p ((a * l + b) / (c * l + d)) := fun l hl p => by
    have e : φ'' - l • q'' = (c * l + d) • (P.φ - ((a * l + b) / (c * l + d)) • P.q) := by
      rw [hlin, smul_sub, smul_smul, mul_div_cancel₀ _ hl]
    exact (exists_ne_zero_iff_of_iso (kernelIsoOfEq e)).trans
      (exists_ne_zero_iff_of_iso (kernelSmulIso _ hl))
  -- and `ker q` over the pole
  have hinf_pt : ∀ p, InZ L φ'' q'' p l₀ → KL.phi X L p = 0 := fun p h => by
    have e : φ'' - l₀ • q'' = (-(a * l₀ + b)) • P.q := by
      rw [hlin, hpole, zero_smul, zero_sub, neg_smul]
    exact (P.hom_kernel_q_iff hdim hamp hn hh0 hNS p).1
      ((exists_ne_zero_iff_of_iso ((kernelIsoOfEq e).trans
        (kernelSmulIso _ (neg_ne_zero.2 hval)))).1 h)
  obtain ⟨W'', hW'', hm''⟩ := P.exists_isClosed hdim hamp hn hh0 hNS φ'' q'' hq'' hφ''
  obtain ⟨W', hW', hm'⟩ := P'.exists_isClosed hdim hamp hn hh0 hNS P'.φ P'.q P'.hq P'.hφ
  let T := {r : (𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ |
    InZ L P'.φ P'.q r.1 r.2 ∧ r.2 ∉ S ∧ c * r.2 + d ≠ 0}
  have hT : ∀ r ∈ T, PtIn X W' r.1 r.2 ∧ PtIn X W'' r.1 r.2 := fun r hr =>
    ⟨(hm' _ _).2 hr.1, (hm'' _ _).2 ((hgen r.2 hr.2.2 r.1).2 ((hrel r.2 hr.2.1 hr.2.2 r.1).2 hr.1))⟩
  have hTinf : (Prod.snd '' T).Infinite := by
    refine ((P'.infinite_snd hdim hamp hn hh0 hNS).sdiff (hS.union (Set.finite_singleton l₀))).mono
      ?_
    rintro _ ⟨⟨r, hr, rfl⟩, hrS⟩
    refine ⟨r, ⟨hr.2, fun h => hrS (Or.inl h), fun h => hrS (Or.inr ?_)⟩, rfl⟩
    rw [Set.mem_singleton_iff, hl₀]
    field_simp
    linear_combination h
  obtain ⟨p, h', h''⟩ := exists_ptIn_inter_of_infinite hW' hW'' T hT hTinf l₀
  exact P'.phi_ne_zero hdim hamp hn hh0 hNS ((hm' _ _).1 h') (hinf_pt p ((hm'' _ _).1 h''))

/-- **G1 from the generic Möbius relation.** If the incidences of two pencils over `x` are
related by a Möbius map off finitely many `l` (`GenericMobius`, the input not proved here), they
are related by an affine map, as sets (`AffineRelated`, no closure taken): the map is affine
(`mobius_c_eq_zero`), `Z_{αφ' + βq'}` is the affine image of `Z_{φ'}` (`zSet_affine`), and it
agrees with `Z_φ` off finitely many `l`, hence everywhere (`inZ_iff_of_eqOn_compl_finite`). -/
theorem affineRelated_of_genericMobius (P P' : PencilAt X L n x)
    (h : GenericMobius P.zSet P'.zSet) : AffineRelated P.zSet P'.zSet := by
  obtain ⟨a, b, c, d, hdet, S, hS, hrel⟩ := h
  have hc := mobius_c_eq_zero hdim hamp hn hh0 hNS P P' hdet hS hrel
  subst hc
  have hd : d ≠ 0 := fun h0 => hdet (by rw [h0]; ring)
  have ha : a ≠ 0 := fun h0 => hdet (by rw [h0]; ring)
  set α := a / d with hα
  set β := b / d with hβ
  have hα0 : α ≠ 0 := div_ne_zero ha hd
  let φ₃ := α • P'.φ + β • P'.q
  have hφ₃ : ∀ e : ℂ, φ₃ ≠ e • P'.q := fun e h0 => P'.hφ ((e - β) / α) (by
    have e' : α • P'.φ = (e - β) • P'.q := by rw [sub_smul, ← h0]; simp only [φ₃]; abel
    calc P'.φ = α⁻¹ • (α • P'.φ) := by rw [smul_smul, inv_mul_cancel₀ hα0, one_smul]
      _ = ((e - β) / α) • P'.q := by rw [e', smul_smul, div_eq_inv_mul])
  have hgen : ∀ l ∉ (fun l => α * l + β) '' S, ∀ p,
      InZ L P.φ P.q p l ↔ InZ L φ₃ P'.q p l := fun l hl p => by
    rw [inZ_affine_iff P'.φ P'.q p hα0 β l]
    have hlS : (l - β) / α ∉ S := fun h0 => hl ⟨_, h0, by field_simp; ring⟩
    have h1 := hrel _ hlS (by rw [zero_mul, zero_add]; exact hd) p
    have h2 : (a * ((l - β) / α) + b) / (0 * ((l - β) / α) + d) = l := by
      rw [hα, hβ]; field_simp; ring
    rw [h2] at h1
    exact h1
  have heq : ∀ p l, InZ L P.φ P.q p l ↔ InZ L φ₃ P'.q p l := fun p l =>
    inZ_iff_of_eqOn_compl_finite hdim hamp hn hh0 hNS P P' P.φ P.q P.hq P.hφ φ₃ P'.q P'.hq hφ₃
      (hS.image _) hgen ((P.infinite_snd hdim hamp hn hh0 hNS).mono (by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨r, hr.2, rfl⟩)) p l
  refine ⟨α, β, hα0, ?_⟩
  rw [← zSet_affine P'.φ P'.q hα0 β]
  ext ⟨p, l⟩
  exact heq p l

end Two


/-! ### The reference incidence of `x`, and `NormalisationAt` -/

section Reference

variable (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

/-- **The reference incidence `Z_x`**, chosen from `x` alone: the incidence of one pencil over
`x` (`Classical.choice`), or `∅` if there is none (then `NormalisationAt` is vacuous). -/
noncomputable def refZ (n : ℕ) (x : X.left) : Set ((𝟙_ (Over (Spec (.of ℂ))) ⟶ X) × ℂ) :=
  open Classical in
  if h : Nonempty (PencilAt X L n x) then h.some.zSet else ∅

/-- **The missing input of G1 at `x` (not proved here)**: any two pencils over `x` have
incidences related by a Möbius map off finitely many `l`. -/
def G1Core (n : ℕ) (x : X.left) : Prop :=
  ∀ P P' : PencilAt X L n x, GenericMobius P.zSet P'.zSet

variable {X L}

/-- The data of `NormalisationAt` as a `PencilAt`. -/
theorem refZ_eq {n : ℕ} {x : X.left} (h : Nonempty (PencilAt X L n x)) :
    refZ X L n x = h.some.zSet := by
  simp only [refZ, h, ↓reduceDIte]

variable (hdim : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L) {n : ℕ}
  (hn : 2 ≤ n) (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
  (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
    c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
      Faltings.picZero ℂ X)

include hdim hamp hn hh0 hNS

/-- **G1 at `x`, conditional on `G1Core` only.** `NormalisationAt X L n x Z` holds for the
reference `Z = refZ X L n x` (the incidence of one pencil over `x`, chosen from `x` alone) as
soon as any two pencils over `x` are related by a Möbius map off finitely many `l`: the rest
(the map is affine by D4, and the sets themselves agree, not only their closures) is
`affineRelated_of_genericMobius`. No hypothesis is added to `NormalisationAt`. -/
theorem normalisationAt_of_g1Core (x : X.left) (hG : G1Core X L n x) :
    NormalisationAt X L n x (refZ X L n x) := by
  intro t _ _ _ _ D K hKc s hD hs h2 hdeg hg hZ₀ m j q w hS φ hq hφ _ _ hQ h h'
  let P' : PencilAt X L n x :=
    { t := t, D := D, K := K, hKc := hKc, s := s, hD := hD, hs := hs, h2 := h2, hdeg := hdeg,
      hg := hg, datum := hZ₀, m := m, j := j, q := q, w := w, hS := hS, φ := φ, hq := hq,
      hφ := hφ, hQ := hQ, hepi := h, hepi' := h' }
  have hne : Nonempty (PencilAt X L n x) := ⟨P'⟩
  rw [refZ_eq hne]
  exact affineRelated_of_genericMobius hdim hamp hn hh0 hNS hne.some P' (hG _ _)

/-- **The branch values of `Z_x` are finitely many** (`branchSet_zSet_finite` for the reference
pencil; `∅` otherwise): the hypothesis `hZ` of `normalisationTypes`. -/
theorem branchSet_refZ_finite (x : X.left) : (branchSet L (refZ X L n x)).Finite := by
  by_cases h : Nonempty (PencilAt X L n x)
  · rw [refZ_eq h]
    let P := h.some
    exact branchSet_zSet_finite hdim hamp n hn hh0 hNS P.j P.q P.w P.hS
      (KernelsEigen.isCoherent_lmE hdim hamp n hn hh0 hNS P.t P.D P.s P.hD P.hs) P.φ
  · simp only [refZ, h, ↓reduceDIte]
    exact Set.finite_empty.subset fun l ⟨_, _, _, h0⟩ => h0

/-- **Contract (i) + (ii) of `Normalise`, conditional on `G1Core` only**: `normalisationTypes`
with `Z = refZ X L n x`. -/
theorem normalisationTypes_of_g1Core (x : X.left) (hG : G1Core X L n x) :
    NormalisationTypes X L n x (refZ X L n x) :=
  normalisationTypes hdim hamp n hn hh0 hNS x _ (branchSet_refZ_finite hdim hamp hn hh0 hNS x)
    (normalisationAt_of_g1Core hdim hamp hn hh0 hNS x hG)

end Reference

end AbelianPetri.Spectral.Normalise
