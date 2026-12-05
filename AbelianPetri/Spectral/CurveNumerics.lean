/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.DegDual
import AbelianPetri.StructureChi
import StacksFrontier.AlgebraicGeometry.CurveDegreeInvariance.Morphism
import StacksFrontier.AlgebraicGeometry.AffineMorphismEuler.Basic

/-!
# Euler characteristics under finite locally free covers of proper curves

`S`, `S'` schemes over `ℂ`, `g : S → Spec ℂ` proper, `ρ : S' → S` finite; `S'` is given the
structure morphism `ρ ≫ g`. No hypothesis of integrality or reducedness is made on `S` or `S'`:
where a dimension is needed it is `dim S ≤ 1`. Everything is stated with the project's `chiOn`
(`PushedDegree.lean`), so it combines with `Spectral/ChiPowers.lean` for closed subschemes of
the abelian surface. Used in Part F (F3) of the spectral argument.

## Proved here

The degree of a locally free sheaf of rank `r` is `degOn g M r = χ(M) - r χ(𝒪)` (Stacks 0AYR).

* `chiOn_pushforward_of_isAffineHom`: `χ(S, ρ_* G) = χ(S', G)` for `ρ` affine, `G` quasi-coherent.
* `chiOn_pullback_eq_tensor`: **`χ(S', ρ^* V) = χ(S, ρ_* 𝒪_{S'} ⊗ V)`** for `ρ` finite and `V`
  locally free of any finite rank (projection formula, `ρ` affine). No dimension hypothesis.
* `degOn_tens`: `deg(E ⊗ V) = rk V · deg E + rk E · deg V` on a proper scheme of dimension `≤ 1`
  (Stacks 0AYX), `degOn_tens_invertible` (rank one: additivity), `degOn_unit`,
  `degOn_of_tens_iso_unit` (`deg A⁻¹ = -deg A`), `chiOn_tens_eq`:
  `χ(V ⊗ W) = rk W · χ(V) + rk V · deg W`.
* `chiOn_pullback_of_finiteLocallyFree`: for `ρ_* 𝒪_{S'}` locally free of rank `d` and
  `dim S ≤ 1`, **`χ(S', ρ^* V) = d · deg V + rk V · χ(𝒪_{S'})`**; equivalently
  `degOn_pullback`: `deg(ρ^* V) = d · deg V`.
* `chiOn_unit_eq_mul_iff`: for `d ≠ 0`, `χ(𝒪_{S'}) = d χ(𝒪_S)` (that is, `deg ρ_* 𝒪_{S'} = 0`)
  if and only if `χ(S', ρ^* ρ_* 𝒪_{S'}) = d χ(𝒪_{S'})`.
* `chiOn_pullback_eq_mul`: **`χ(S', ρ^* V) = d · χ(S, V)`** as soon as `χ(𝒪_{S'}) = d χ(𝒪_S)`;
  `chiOn_pullback_eq_mul_of_trivial`: the same when `ρ^* ρ_* 𝒪_{S'} ≅ 𝒪_{S'}^d`, with
  `chiOn_unit_eq_mul_of_trivial`: `χ(𝒪_{S'}) = d χ(𝒪_S)`, and `dvd_chiOn_unit_of_trivial`.
* `chiOn_trivialSheaf`: `χ(𝒪_Y^m) = m χ(𝒪_Y)` on any proper `Y`.
* On an integral proper surface `X` with `L` ample (F4): `chi_twist_sub_pos_of_supp_one` and
  `degH_pos_of_supp_one`, **`c₁(Q) · H > 0` for `Q` coherent of rank `0` with one-dimensional
  support** (the strict form of `TorsionDegreeNonneg`), and
  `supp_dim_le_zero_of_degH_eq_zero`: **rank `0` and `c₁(Q) · H = 0` give `dim Supp Q ≤ 0`**.

## Not proved here

* **That `deg ρ_* 𝒪_{S'} = 0` for every finite étale `ρ`.** The statement
  `χ(S', ρ^* V) = d χ(S, V)` is proved under the hypothesis `ρ^* ρ_* 𝒪_{S'} ≅ 𝒪_{S'}^d`
  (or the weaker numerical one). This holds when `S' → S` is a torsor under a finite group `H`
  of order `d` (then `S' ×_S S' ≅ H × S'` and `ρ^* ρ_* 𝒪_{S'} = pr₁_* 𝒪_{S' ×_S S'}` by affine base
  change), which is the case of `ρ : Σ' → Σ` in F3, a pull-back of `φ_L`. Neither the base
  change isomorphism nor the trivialisation is constructed here: they are the hypothesis `e`.
  For a general finite étale `ρ` one needs the trace form (`det(ρ_* 𝒪)^2 ≅ 𝒪`) or an induction on
  `d` through `S' ×_S S' = Δ ⊔ S''`; neither is in the libraries.
* "Finite length" in `supp_dim_le_zero_of_degH_eq_zero` is stated as `dim Supp Q ≤ 0`; no
  length is computed.
* Nothing is said about quotients by a free action of a finite group: the count of Part E is
  now pointwise (`Spectral/FiniteOrbitLength.lean`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbelianPetri.Spectral

/-- `ρ_* 𝒪_{S'}`. -/
noncomputable abbrev pushUnit {S' S : Scheme.{0}} (ρ : S' ⟶ S) : S.Modules :=
  (Scheme.Modules.pushforward ρ).obj (SheafOfModules.unit S'.ringCatSheaf)

/-- `deg M = χ(M) - r χ(𝒪)`, the degree of a locally free sheaf of rank `r` on a proper scheme
of dimension `≤ 1` over `ℂ` (Stacks 0AYR). The rank is an argument, not a hypothesis. -/
noncomputable def degOn {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) (M : Y.Modules) (r : ℕ) : ℤ :=
  chiOn g M - (r : ℤ) * chiOn g (SheafOfModules.unit Y.ringCatSheaf)

/-- Riemann–Roch as a definition: `χ(M) = deg M + r χ(𝒪)`. -/
theorem chiOn_eq_degOn_add {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) (M : Y.Modules) (r : ℕ) :
    chiOn g M = degOn g M r + (r : ℤ) * chiOn g (SheafOfModules.unit Y.ringCatSheaf) := by
  unfold degOn
  ring

/-- The degree is invariant under isomorphism. -/
theorem degOn_congr {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) {M N : Y.Modules} (e : M ≅ N)
    (r : ℕ) : degOn g M r = degOn g N r := by
  unfold degOn
  rw [chiOn_congr g e]

/-- `deg 𝒪 = 0`. -/
theorem degOn_unit {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) :
    degOn g (SheafOfModules.unit Y.ringCatSheaf) 1 = 0 := by
  unfold degOn
  push_cast
  ring

section Degree

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) [IsProper g] (hdim : topologicalKrullDim Y ≤ 1)

include hdim in
/-- **`deg(E ⊗ V) = rk V · deg E + rk E · deg V`** on a proper scheme of dimension `≤ 1`
(Stacks 0AYX), possibly singular and reducible. -/
theorem degOn_tens (E V : Y.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} E n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} V m] :
    degOn g (tens Y E V) (n * m) = (m : ℤ) * degOn g E n + (n : ℤ) * degOn g V m := by
  have s4 := curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one ℂ g hdim E V n m
  unfold curveDegree at s4
  exact s4

include hdim in
/-- **The degree of invertible sheaves is additive**: `deg(A ⊗ B) = deg A + deg B`. -/
theorem degOn_tens_invertible (A B : Y.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} B 1] :
    degOn g (tens Y A B) 1 = degOn g A 1 + degOn g B 1 := by
  have h := degOn_tens g hdim A B 1 1
  push_cast at h
  linarith

include hdim in
/-- `deg B = -deg A` when `A ⊗ B ≅ 𝒪`. -/
theorem degOn_of_tens_iso_unit (A B : Y.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} A 1]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} B 1]
    (e : tens Y A B ≅ SheafOfModules.unit Y.ringCatSheaf) :
    degOn g B 1 = -degOn g A 1 := by
  have h := degOn_tens_invertible g hdim A B
  rw [degOn_congr g e, degOn_unit] at h
  linarith

include hdim in
/-- **`χ(V ⊗ W) = rk W · χ(V) + rk V · deg W`** for `V`, `W` locally free of ranks `n`, `m` on a
proper scheme of dimension `≤ 1`. -/
theorem chiOn_tens_eq (V W : Y.Modules) (n m : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} V n]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} W m] :
    chiOn g (tens Y V W) = (m : ℤ) * chiOn g V + (n : ℤ) * degOn g W m := by
  have h := degOn_tens g hdim V W n m
  unfold degOn at h ⊢
  push_cast at h
  linarith

end Degree

/-- **`χ(𝒪_Y^m) = m χ(𝒪_Y)`** on a proper scheme over `ℂ`. -/
theorem chiOn_trivialSheaf {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) [IsProper g] (m : ℕ) :
    chiOn g (trivialSheaf Y m) = (m : ℤ) * chiOn g (SheafOfModules.unit Y.ringCatSheaf) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have hfin : ∀ k i, FiniteDimensional ℂ (cohomologyOverField ℂ g (trivialSheaf Y k) i) :=
    fun k i => by
      have := trivialSheaf_isCoherent Y k
      exact finiteDimensional_cohomologyOverField_of_isProper ℂ g _ i
  have hU : ∀ i, FiniteDimensional ℂ (cohomologyOverField ℂ g (structureModule Y) i) :=
    fun i => by
      have := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Y
      exact finiteDimensional_cohomologyOverField_of_isProper ℂ g _ i
  have key : ∀ k i, Module.finrank ℂ (cohomologyOverField ℂ g (trivialSheaf Y k) i) =
      k * Module.finrank ℂ (cohomologyOverField ℂ g (structureModule Y) i) := by
    intro k i
    induction k with
    | zero =>
      have hZ := isZero_trivialSheaf_zero Y
      obtain ⟨e⟩ := nonempty_cohomologyOverField_biprod_linearEquiv ℂ g
        (trivialSheaf Y 0) (trivialSheaf Y 0) i
      have h1 := finrank_cohomologyOverField_eq_of_iso ℂ g
        (hZ.iso ((biprod_isZero_iff _ _).2 ⟨hZ, hZ⟩) : trivialSheaf Y 0 ≅ _ ⊞ _) i
      have h2 := e.finrank_eq
      have := hfin 0 i
      rw [Module.finrank_prod] at h2
      omega
    | succ k ih =>
      obtain ⟨e⟩ := nonempty_cohomologyOverField_biprod_linearEquiv ℂ g
        (structureModule Y) (trivialSheaf Y k) i
      have h1 := finrank_cohomologyOverField_eq_of_iso ℂ g (trivialSheafSuccIso Y k) i
      have h2 := e.finrank_eq
      have := hfin k i
      have := hU i
      rw [Module.finrank_prod] at h2
      rw [h1, h2, ih]
      ring
  unfold chiOn
  rw [mul_finsum]
  refine finsum_congr fun i => ?_
  rw [key m i]
  push_cast
  ring

section Cover

variable {S' S : Scheme.{0}} (g : S ⟶ Spec (.of ℂ)) (ρ : S' ⟶ S)

/-- `χ(S, ρ_* G) = χ(S', G)` for `ρ` affine and `G` quasi-coherent (Stacks 089W). -/
theorem chiOn_pushforward_of_isAffineHom [IsAffineHom ρ] (G : S'.Modules) [G.IsQuasicoherent] :
    chiOn g ((Scheme.Modules.pushforward ρ).obj G) = chiOn (ρ ≫ g) G :=
  finsum_congr fun n => by
    rw [finrank_cohomologyOverField_pushforward_of_isAffineHom ℂ ρ g G n]

/-- `χ(S, ρ_* 𝒪_{S'}) = χ(S', 𝒪_{S'})` for `ρ` affine. -/
theorem chiOn_pushUnit [IsAffineHom ρ] :
    chiOn g (pushUnit ρ) = chiOn (ρ ≫ g) (SheafOfModules.unit S'.ringCatSheaf) :=
  chiOn_pushforward_of_isAffineHom g ρ _

variable [IsProper g] [IsFinite ρ]

/-- **`χ(S', ρ^* V) = χ(S, ρ_* 𝒪_{S'} ⊗ V)`** for `ρ` finite and `V` locally free of rank `r`:
the projection formula, and `ρ` affine. -/
theorem chiOn_pullback_eq_tensor (V : S.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} V r] :
    chiOn (ρ ≫ g) ((Scheme.Modules.pullback ρ).obj V) = chiOn g (tens S (pushUnit ρ) V) := by
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback ρ).obj V) r := isFiniteLocallyFreeOfRank_pullback ρ V r
  have hQ : ((Scheme.Modules.pullback ρ).obj V).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank ℂ
      (ρ ≫ g) _ r
  have : ((Scheme.Modules.pullback ρ).obj V).IsQuasicoherent :=
    @_root_.isQuasicoherent_of_isCoherent _ _ _ _ hQ
  rw [← chiOn_pushforward_of_isAffineHom g ρ]
  exact (chiOn_congr g (projectionFormula_iso_of_isFiniteLocallyFreeOfRank ρ V r)).symm

variable (hdim : topologicalKrullDim S ≤ 1) (d : ℕ)
  [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} (pushUnit ρ) d]

include hdim in
/-- **`χ(S', ρ^* V) = d · deg V + rk V · χ(𝒪_{S'})`** for `ρ` finite locally free of rank `d`
onto a proper scheme of dimension `≤ 1` and `V` locally free of rank `r`. -/
theorem chiOn_pullback_of_finiteLocallyFree (V : S.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} V r] :
    chiOn (ρ ≫ g) ((Scheme.Modules.pullback ρ).obj V) =
      (d : ℤ) * degOn g V r + (r : ℤ) * chiOn (ρ ≫ g) (SheafOfModules.unit S'.ringCatSheaf) := by
  have h := chiOn_tens_eq g hdim (pushUnit ρ) V d r
  rw [← chiOn_pullback_eq_tensor g ρ V r, chiOn_pushUnit] at h
  unfold degOn at h ⊢
  linarith

include hdim in
/-- **`deg(ρ^* V) = d · deg V`** for `ρ` finite locally free of rank `d`. -/
theorem degOn_pullback (V : S.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} V r] :
    degOn (ρ ≫ g) ((Scheme.Modules.pullback ρ).obj V) r = (d : ℤ) * degOn g V r := by
  have h := chiOn_pullback_of_finiteLocallyFree g ρ hdim d V r
  unfold degOn at h ⊢
  linarith

include hdim in
/-- For `d ≠ 0`: `χ(𝒪_{S'}) = d χ(𝒪_S)` (that is, `deg ρ_* 𝒪_{S'} = 0`) if and only if
`χ(S', ρ^* ρ_* 𝒪_{S'}) = d χ(𝒪_{S'})`. -/
theorem chiOn_unit_eq_mul_iff (hd : d ≠ 0) :
    chiOn (ρ ≫ g) (SheafOfModules.unit S'.ringCatSheaf) =
        (d : ℤ) * chiOn g (SheafOfModules.unit S.ringCatSheaf) ↔
      chiOn (ρ ≫ g) ((Scheme.Modules.pullback ρ).obj (pushUnit ρ)) =
        (d : ℤ) * chiOn (ρ ≫ g) (SheafOfModules.unit S'.ringCatSheaf) := by
  have h := chiOn_pullback_of_finiteLocallyFree g ρ hdim d (pushUnit ρ) d
  have h2 := chiOn_pushUnit g ρ
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  unfold degOn at h
  rw [h, h2]
  constructor
  · intro e
    rw [e]
    ring
  · intro e
    have : (d : ℤ) * (chiOn (ρ ≫ g) (SheafOfModules.unit S'.ringCatSheaf) -
        (d : ℤ) * chiOn g (SheafOfModules.unit S.ringCatSheaf)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hd'
    · linarith

include hdim in
/-- **`χ(S', ρ^* V) = d · χ(S, V)`** for `ρ` finite locally free of rank `d` with
`χ(𝒪_{S'}) = d χ(𝒪_S)`, and `V` locally free of any rank `r`. -/
theorem chiOn_pullback_eq_mul
    (h : chiOn (ρ ≫ g) (SheafOfModules.unit S'.ringCatSheaf) =
      (d : ℤ) * chiOn g (SheafOfModules.unit S.ringCatSheaf))
    (V : S.Modules) (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} V r] :
    chiOn (ρ ≫ g) ((Scheme.Modules.pullback ρ).obj V) = (d : ℤ) * chiOn g V := by
  rw [chiOn_pullback_of_finiteLocallyFree g ρ hdim d V r, h]
  unfold degOn
  ring

include hdim in
/-- **`χ(𝒪_{S'}) = d χ(𝒪_S)`** when `ρ^* ρ_* 𝒪_{S'} ≅ 𝒪_{S'}^d`, `d ≠ 0` (a cover trivialised by
itself, e.g. a torsor under a finite group of order `d`). -/
theorem chiOn_unit_eq_mul_of_trivial (hd : d ≠ 0)
    (e : (Scheme.Modules.pullback ρ).obj (pushUnit ρ) ≅ trivialSheaf S' d) :
    chiOn (ρ ≫ g) (SheafOfModules.unit S'.ringCatSheaf) =
      (d : ℤ) * chiOn g (SheafOfModules.unit S.ringCatSheaf) :=
  (chiOn_unit_eq_mul_iff g ρ hdim d hd).2
    ((chiOn_congr (ρ ≫ g) e).trans (chiOn_trivialSheaf (ρ ≫ g) d))

include hdim in
/-- **`χ(S', ρ^* V) = d · χ(S, V)`** when `ρ^* ρ_* 𝒪_{S'} ≅ 𝒪_{S'}^d`, `d ≠ 0`, for `V` locally
free of any rank. -/
theorem chiOn_pullback_eq_mul_of_trivial (hd : d ≠ 0)
    (e : (Scheme.Modules.pullback ρ).obj (pushUnit ρ) ≅ trivialSheaf S' d)
    (V : S.Modules) (r : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} V r] :
    chiOn (ρ ≫ g) ((Scheme.Modules.pullback ρ).obj V) = (d : ℤ) * chiOn g V :=
  chiOn_pullback_eq_mul g ρ hdim d (chiOn_unit_eq_mul_of_trivial g ρ hdim d hd e) V r

include hdim in
/-- `d` divides `χ(𝒪_{S'})` when `ρ^* ρ_* 𝒪_{S'} ≅ 𝒪_{S'}^d`, `d ≠ 0`. -/
theorem dvd_chiOn_unit_of_trivial (hd : d ≠ 0)
    (e : (Scheme.Modules.pullback ρ).obj (pushUnit ρ) ≅ trivialSheaf S' d) :
    (d : ℤ) ∣ chiOn (ρ ≫ g) (SheafOfModules.unit S'.ringCatSheaf) :=
  ⟨_, chiOn_unit_eq_mul_of_trivial g ρ hdim d hd e⟩

end Cover

section Positivity

variable {X : Over (Spec (.of ℂ))} [IsIntegral X.left] (L : X.left.Modules)
  [Stacks.Ample.IsInvertibleModule X.left L]

omit [IsIntegral X.left] in
/-- **`χ(L ⊗ F) - χ(F) > 0` for `F` coherent with one-dimensional support** and `L` ample:
Stacks 0BEN writes it as `Σ_Z m_Z (L · Z)` over the one-dimensional components `Z` of `Supp F`,
there is at least one, `m_Z > 0` and `(L · Z) > 0` (Stacks 0BEV). The strict form of
`chi_twist_sub_nonneg_of_supp_one`. -/
theorem chi_twist_sub_pos_of_supp_one [IsProper X.hom]
    (hamp : Scheme.Modules.IsAmple X.left L) {F : X.left.Modules} (hF : F.IsCoherent)
    (hd : topologicalKrullDim (SheafOfModules.supp F) = 1) :
    0 < chi X (Scheme.Modules.tensorProductModule X.left L F) - chi X F := by
  have := hF
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 L := inferInstance
  let Lf : Fin 1 → X.left.Modules := fun _ => L
  have : ∀ j, AlgebraicGeometry.SheafOfModules.IsInvertible X.left.presheaf
      X.left.ringCatSheaf.2 (Lf j) := fun _ => hA
  obtain ⟨P, hP, hev⟩ :=
    exists_eulerPolynomial_sub_topDimComponents_totalDegree_lt ℂ X.hom Lf F
  have hconst : ∀ x y : Fin 1 → ℚ, MvPolynomial.eval x P = MvPolynomial.eval y P := by
    rcases hP with h | h
    · simp [h]
    · rw [hd] at h
      have h0 : P.totalDegree = 0 := by
        have h' : (P.totalDegree : WithBot ℕ∞) < ((1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
        have := WithBot.coe_lt_coe.1 h'
        exact Nat.lt_one_iff.1 (by exact_mod_cast this)
      intro x y
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0]
      simp
  let n1 : Fin 1 → ℤ := Function.update 0 0 ((0 : Fin 1 → ℤ) 0 + 1)
  have e1 := hev n1
  have e0 := hev 0
  rw [hconst (fun j => (n1 j : ℚ)) (fun j => ((0 : Fin 1 → ℤ) j : ℚ)), e0] at e1
  have : IsNoetherian X.left :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field ℂ X.hom
  have hfin := finite_topDimIntegralSubscheme ℂ X.hom F
  let := Fintype.ofFinite (TopDimIntegralSubscheme F)
  have hne : Nonempty (TopDimIntegralSubscheme F) :=
    nonempty_topDimIntegralSubscheme F
      (Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent F hF)
      (d := 1) (by rw [hd]; rfl)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at e1
  have hcomp : ∀ Z : TopDimIntegralSubscheme F,
      (0 : ℚ) < (componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 : ℚ) -
        componentTwistEulerCharacteristic ℂ X.hom Lf Z 0 := by
    intro Z
    have hdimZ : topologicalKrullDim Z.1.subscheme = ((1 : ℕ) : WithBot ℕ∞) := by
      rw [Z.2.2.2, hd]; rfl
    have hpos := intersectionNumber_pos ℂ X.hom Z.1.subschemeι 1 hdimZ Lf (fun _ => hamp)
    have hsum : intersectionNumber ℂ X.hom Z.1.subschemeι 1 hdimZ.le Lf =
        ∑ T : Finset (Fin 1), (-1 : ℤ) ^ (1 - T.card) *
          componentTwistEulerCharacteristic ℂ X.hom Lf Z (fun j => if j ∈ T then 1 else 0) := by
      rw [intersectionNumber_eq_sum_eulerCharacteristic]
      exact Finset.sum_congr rfl fun T _ => rfl
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    have hmem : (∅ : Finset (Fin 1)) ∉ ({{0}} : Finset (Finset (Fin 1))) := by decide
    have hz : (fun j : Fin 1 => if j ∈ (∅ : Finset (Fin 1)) then (1 : ℤ) else 0) = 0 := by
      funext j; simp
    have ho : (fun j : Fin 1 => if j ∈ ({0} : Finset (Fin 1)) then (1 : ℤ) else 0) = n1 := by
      funext j; fin_cases j; simp [n1]
    rw [huniv, Finset.sum_insert hmem, Finset.sum_singleton, hz, ho] at hsum
    simp only [Finset.card_empty, Finset.card_singleton] at hsum
    rw [hsum] at hpos
    norm_num at hpos
    have : (0 : ℤ) < componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 -
        componentTwistEulerCharacteristic ℂ X.hom Lf Z 0 := by linarith
    exact_mod_cast this
  have hS : 0 < ∑ Z : TopDimIntegralSubscheme F,
      (Stacks.Chow.sheafMultiplicity F Z.genericPt : ℚ) *
        ((componentTwistEulerCharacteristic ℂ X.hom Lf Z n1 : ℚ) -
          componentTwistEulerCharacteristic ℂ X.hom Lf Z 0) :=
    Finset.sum_pos (fun Z _ => mul_pos
      (by exact_mod_cast sheafMultiplicity_genericPt_pos ℂ X.hom F Z) (hcomp Z))
      Finset.univ_nonempty
  simp only [mul_sub, Finset.sum_sub_distrib] at hS
  have iso1 : twistedSheaf F Lf n1 ≅ Scheme.Modules.tensorProductModule X.left L F :=
    twistedSheafUpdateIso F Lf 0 0 ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso (twistedSheafZeroIso F Lf)).app L ≪≫
      Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap X.left.toRingedSpace F L
  have h1 : chi X (twistedSheaf F Lf n1) = chi X (Scheme.Modules.tensorProductModule X.left L F) :=
    chi_congr X iso1
  have h0 : chi X (twistedSheaf F Lf 0) = chi X F := chi_congr X (twistedSheafZeroIso F Lf)
  have q : ∀ (G : X.left.Modules) [G.IsCoherent],
      (eulerCharacteristic ℂ X.hom G : ℤ) = chi X G := fun _ _ => rfl
  rw [q, q, h1, h0] at e1
  have : (0 : ℚ) < (chi X (Scheme.Modules.tensorProductModule X.left L F) : ℚ) - chi X F := by
    linarith
  exact_mod_cast this

/-- A coherent sheaf of rank `0` on a surface has support of dimension `< 2`. -/
theorem supp_dim_lt_two_of_rk_eq_zero [IsLocallyNoetherian X.left]
    (hdimX : topologicalKrullDim X.left = 2) {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hr : rk X Q = 0) : topologicalKrullDim (SheafOfModules.supp Q) < 2 := by
  have hlt := rank_lt_aleph0_of_isCoherent Q hQ
  have hr0 : Scheme.Modules.rank Q = 0 := by
    unfold rk at hr
    rcases Cardinal.toNat_eq_zero.1 hr with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  have hgen : genericPoint X.left ∉ SheafOfModules.supp Q := by
    intro hm
    obtain ⟨a, ha⟩ := hm
    have hs : Subsingleton (Q.presheaf.stalk (genericPoint X.left)) := rank_zero_iff.1 hr0
    exact ha (@Subsingleton.elim _ hs _ _)
  have hcl := Stacks.AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent Q hQ
  have hne : SheafOfModules.supp Q ≠ Set.univ := fun h => hgen (h ▸ Set.mem_univ _)
  have hdlt := topologicalKrullDim_lt_of_isClosed_ne_univ hcl hne (by rw [hdimX]; decide)
  rwa [hdimX] at hdlt

/-- **`c₁(Q) · H > 0`** for `Q` coherent of rank `0` with one-dimensional support, `L` ample. -/
theorem degH_pos_of_supp_one [IsProper X.hom]
    (hamp : Scheme.Modules.IsAmple X.left L) {Q : X.left.Modules} (hQ : Q.IsCoherent)
    (hr : rk X Q = 0) (h1 : topologicalKrullDim (SheafOfModules.supp Q) = 1) :
    0 < degH X L Q := by
  have := chi_twist_sub_pos_of_supp_one L hamp hQ h1
  unfold degH
  rw [hr]
  simpa using this

/-- **Rank `0` and `c₁ · H = 0` give finite length**: a coherent sheaf `Q` of rank `0` on a
surface with `c₁(Q) · H = 0`, `L` ample, has support of dimension `≤ 0`. -/
theorem supp_dim_le_zero_of_degH_eq_zero [IsProper X.hom] [IsLocallyNoetherian X.left]
    (hdimX : topologicalKrullDim X.left = 2) (hamp : Scheme.Modules.IsAmple X.left L)
    {Q : X.left.Modules} (hQ : Q.IsCoherent) (hr : rk X Q = 0) (h0 : degH X L Q = 0) :
    topologicalKrullDim (SheafOfModules.supp Q) ≤ 0 := by
  refine le_zero_of_lt_two_of_ne_one _ (supp_dim_lt_two_of_rk_eq_zero hdimX hQ hr) fun h1 => ?_
  have := degH_pos_of_supp_one L hamp hQ hr h1
  omega

end Positivity


end AbelianPetri.Spectral
