/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.KernelsHigherRank
import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints

/-!
# The kernels `ker(E → i_* B)` are vector bundles

`E` finite locally free on the abelian surface `X`, `C = Z(t) ∈ |L|` the smooth curve,
`Q = i_* B` a line bundle on `C` pushed to `X`, `ψ : E → Q` an epimorphism. Then the elementary
modification `ker ψ` is finite locally free (`isFiniteLocallyFree_kernel_of_epi`). In particular,
for the kernels of the second proof (`ψ : E_{C,A} → i_*(K_C - A)` nonzero, the setting of
`KernelsChiZero.kernel_invariants`), `ker ψ` is a vector bundle (`isFiniteLocallyFree_kernel`),
and the hypothesis `hKf` of `KernelsDet.nonempty_det_kernel_iso_unit` and of
`KernelsHigherRank.sum_cls_eq_zero_kernel` is discharged for every `h⁰(A)`
(`nonempty_det_kernel_iso_unit'`, `sum_cls_eq_zero_kernel'`).

The proof is local and avoids depth. At a point `x`, with `R = 𝒪_{X,x}`, the restriction sequence
`0 → 𝒪_X → L → i_* i^* L → 0` (Stacks 0C6K, `t` regular) gives a resolution `0 → R → L_x → Q'_x → 0`
by free modules of rank one, and `Q_x ≅ Q'_x` as `R`-modules: both vanish off `C`, and at `x = i(z)`
both are `𝒪_{C,z}`-free of rank one (`B` and `i^* L` are invertible on `C`), transported along the
stalk of the closed immersion (`pushStalkEquiv`). Schanuel's lemma (`projective_of_exact`) on
`0 → K_x → E_x → Q_x → 0` then makes `K_x` projective, hence free over the local ring
(`free_of_exact`), and a coherent sheaf with free stalks is finite locally free (Stacks 05P2 in
the form `Scheme.Modules.flat_finitePresentation_locallyFree_fiberRank_tfae`).

Nothing is left open here: no `sorry`, no hypothesis beyond those of `KernelsChiZero`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafOfModules.SheafHomStalk

namespace AbelianPetri
namespace KernelsLocallyFree

section Algebra

variable {R : Type*} [CommRing R] {K E Q J F : Type*} [AddCommGroup K] [Module R K]
  [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q] [AddCommGroup J] [Module R J]
  [AddCommGroup F] [Module R F]

/-- **Schanuel's lemma, projective form.** If `0 → K → E → Q → 0` and `0 → J → F → Q → 0` are
exact with `E`, `J`, `F` projective, then `K` is projective: the fibre product `P = E ×_Q F` is
`K ⊕ F` and `J ⊕ E`. -/
theorem projective_of_exact [Module.Projective R E] [Module.Projective R J]
    [Module.Projective R F] {ι : K →ₗ[R] E} {ψ : E →ₗ[R] Q} (h₁ : Function.Exact ι ψ)
    (hι : Function.Injective ι) (hψ : Function.Surjective ψ) {j : J →ₗ[R] F} {q : F →ₗ[R] Q}
    (h₂ : Function.Exact j q) (hj : Function.Injective j) (hq : Function.Surjective q) :
    Module.Projective R K := by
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
  have : Module.Projective R P := Module.Projective.of_equiv SJ.1.symm
  refine Module.Projective.of_split iK (LinearMap.fst R K F ∘ₗ SK.1.toLinearMap) ?_
  ext k
  have h := congrArg (fun g : K →ₗ[R] P => SK.1 (g k)) SK.2.1
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.inl_apply] at h
  simp [h]

/-- **A kernel as in Schanuel's lemma is free** over a Noetherian local ring, if `E` is finite. -/
theorem free_of_exact [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R E]
    [Module.Projective R E] [Module.Projective R J] [Module.Projective R F]
    {ι : K →ₗ[R] E} {ψ : E →ₗ[R] Q} (h₁ : Function.Exact ι ψ)
    (hι : Function.Injective ι) (hψ : Function.Surjective ψ) {j : J →ₗ[R] F} {q : F →ₗ[R] Q}
    (h₂ : Function.Exact j q) (hj : Function.Injective j) (hq : Function.Surjective q) :
    Module.Free R K := by
  have := projective_of_exact h₁ hι hψ h₂ hj hq
  have : Module.Finite R K := Module.Finite.of_injective ι hι
  exact Module.free_of_flat_of_isLocalRing

end Algebra

section Stalks

/-- An exact sequence of `𝒪_X`-modules is exact on stalks. -/
theorem stalk_exact {Y : Scheme.{0}} {A B C : Y.Modules} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hex : (ShortComplex.mk f g w).Exact) (x : Y) :
    Function.Exact (stalkHom f x) (stalkHom g x) := fun m =>
  ⟨fun hm => exists_stalkHom_eq_of_exact f g w hex x m hm, by
    rintro ⟨a, rfl⟩
    rw [← LinearMap.comp_apply, ← stalkHom_comp, w, stalkHom_zero, LinearMap.zero_apply]⟩

variable {Y C : Scheme.{0}} (i : C ⟶ Y) [IsClosedImmersion i]

/-- An `𝒪_{C,z}`-linear isomorphism of stalks on `C` gives an `𝒪_{Y,i(z)}`-linear isomorphism of
the stalks of the pushforwards along the closed immersion `i`. -/
noncomputable def pushStalkEquiv (A B : C.Modules) (z : C)
    (φ : modStalk A z ≃ₗ[ringStalk C.sheaf z] modStalk B z) :
    modStalk ((Scheme.Modules.pushforward i).obj A) (i z) ≃ₗ[ringStalk Y.sheaf (i z)]
      modStalk ((Scheme.Modules.pushforward i).obj B) (i z) :=
  let tA := AddEquiv.ofBijective (CanSeq.TwistFam.theta i A z)
    (CanSeq.TwistFam.bijective_theta i A z)
  let tB := AddEquiv.ofBijective (CanSeq.TwistFam.theta i B z)
    (CanSeq.TwistFam.bijective_theta i B z)
  { toFun := fun w => tB.symm (φ (tA w))
    invFun := fun v => tA.symm (φ.symm (tB v))
    left_inv := fun w => by simp
    right_inv := fun v => by simp
    map_add' := fun a b => by simp
    map_smul' := fun r w => by
      apply tB.injective
      rw [AddEquiv.apply_symm_apply]
      change _ = CanSeq.TwistFam.theta i B z (r • tB.symm (φ (tA w)))
      rw [CanSeq.TwistFam.theta_smul]
      change φ (CanSeq.TwistFam.theta i A z (r • w)) = _
      rw [CanSeq.TwistFam.theta_smul, φ.map_smul]
      exact congrArg _ (tB.apply_symm_apply _).symm }

end Stalks

section Kernel

open KLVanish DegDiv ExceptionalCurveContraction

variable {X : Over (Spec (.of ℂ))} [GrpObj X] [IsAbelianVariety ℂ X]
  {L : X.left.Modules} [Stacks.Ample.IsInvertibleModule X.left L]

/-- **An elementary modification along `C` is locally free.** For `E` finite locally free on `X`
and an epimorphism `ψ : E → i_* B` onto a line bundle `B` on the smooth curve `C = Z(t)` pushed
to `X`, `ker ψ` is finite locally free. -/
theorem isFiniteLocallyFree_kernel_of_epi (hdim : topologicalKrullDim X.left = 2) (t : Γ(L, ⊤))
    [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D' : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    {E : X.left.Modules} (hEf : SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} E)
    (ψ : E ⟶ pushedLineBundle L t D') [Epi ψ] :
    SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel ψ) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have ht : t ≠ 0 := ne_zero_of_curve X hdim L t
  have hEc : E.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hEf
  have hQc := pushedCoherent X L t D'
  have hKc : (kernel ψ).IsCoherent := @SheafOfModules.kernel_isCoherent _ _ _ _ _ hEc hQc ψ
  have hKp : (kernel ψ).IsFinitePresentation := _root_.isFinitePresentation_of_isCoherent _
  have htfae := (Scheme.Modules.flat_finitePresentation_locallyFree_fiberRank_tfae
    (kernel ψ)).out 2 4
  refine htfae.mp ⟨hKp, fun x => ?_⟩
  -- the restriction sequence `0 → 𝒪_X → L → i_* i^* L → 0`
  obtain ⟨s, rfl⟩ : ∃ s : L.sections, s.eval (Opposite.op ⊤) = t :=
    ⟨_, Stacks.Divisors.sectionsOfTop_eval_top L t⟩
  have hLst : Stacks.SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X.left L›
  have hLag : SheafOfModules.IsInvertible X.left.sheaf.obj X.left.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hLst
  have : Mono (L.unitHomEquiv.symm s) := isRegularSection_of_eval_top_ne_zero L s ht
  obtain ⟨hz, hS⟩ := Stacks.Tag0C6KSectionIdeal.shortExact_zeroScheme X.left L s
  -- the stalks at `x`
  have hE := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree E x
  have : Module.Free (ringStalk X.left.sheaf x) (modStalk E x) := hE.1
  have : Module.Finite (ringStalk X.left.sheaf x) (modStalk E x) := hE.2
  have : Module.Projective (ringStalk X.left.sheaf x)
      (modStalk (SheafOfModules.unit X.left.ringCatSheaf) x) :=
    Module.Projective.of_equiv (unitStalkEquiv X.left x)
  obtain ⟨eL⟩ := Stacks.Divisors.nonempty_stalk_linearEquiv_of_isInvertible L x
  have : Module.Projective (ringStalk X.left.sheaf x) (modStalk L x) :=
    let eL' : modStalk L x ≃ₗ[ringStalk X.left.sheaf x] ringStalk X.left.sheaf x := eL
    Module.Projective.of_equiv eL'.symm
  -- `Q_x ≅ (i_* i^* L)_x`: both are zero off `C`, and `𝒪_{C,z}`-free of rank one at `z ∈ C`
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
      let φ := eB'.trans eM'.symm
      exact ⟨pushStalkEquiv i B M z φ⟩
    · have : Subsingleton (modStalk (pushedLineBundle L (s.eval (Opposite.op ⊤)) D') x) :=
        ⟨fun a b => (CanSeq.TwistFam.pushStalk_eq_zero i B x hx a).trans
          (CanSeq.TwistFam.pushStalk_eq_zero i B x hx b).symm⟩
      have : Subsingleton (modStalk ((Scheme.Modules.pushforward i).obj M) x) :=
        ⟨fun a b => (CanSeq.TwistFam.pushStalk_eq_zero i M x hx a).trans
          (CanSeq.TwistFam.pushStalk_eq_zero i M x hx b).symm⟩
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  obtain ⟨eQ⟩ := eQ
  have : IsNoetherianRing (ringStalk X.left.sheaf x) :=
    (inferInstance : IsNoetherianRing (X.left.presheaf.stalk x))
  have h₁ := stalk_exact (kernel.ι ψ) ψ (kernel.condition ψ) (ShortComplex.exact_kernel ψ) x
  have hfree : Module.Free (ringStalk X.left.sheaf x) (modStalk (kernel ψ) x) :=
    free_of_exact (R := ringStalk X.left.sheaf x) (ι := stalkHom (kernel.ι ψ) x)
    (ψ := eQ.toLinearMap ∘ₗ stalkHom ψ x)
    (fun y => (eQ.map_eq_zero_iff).trans (h₁ y)) (injective_stalkHom _ inferInstance x)
    (eQ.surjective.comp (surjective_stalkHom ψ inferInstance x))
    (stalk_exact _ _ hz hS.exact x) (injective_stalkHom _ hS.mono_f x)
    (surjective_stalkHom _ hS.epi_g x)
  exact hfree

/-- **The kernels are vector bundles**: for `ψ : E_{C,A} → i_*(K_C - A)` nonzero, `ker ψ` is
finite locally free. -/
theorem isFiniteLocallyFree_kernel (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0) :
    SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} (kernel ψ) := by
  obtain ⟨hepi, -⟩ :=
    KernelsChiZero.kernel_invariants hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hdual := isFiniteLocallyFree_lmDual_of_isLMData hdim L t D s hs
  have hdc : (lmDual _ s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X.left _ _ hdual
  exact isFiniteLocallyFree_kernel_of_epi hdim t (K - D) (isFiniteLocallyFree_lmE X hdim s hdc) ψ

/-- **(D1) for the kernels, unconditionally**: for `ψ : E → Q` nonzero, `det (ker ψ) ≅ 𝒪_X`
(`KernelsDet.nonempty_det_kernel_iso_unit` without its local freeness hypothesis). -/
theorem nonempty_det_kernel_iso_unit' (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0) :
    Nonempty (Scheme.Modules.exteriorPower (kernel ψ) (h0 (curveOf X L t) D : ℤ) ≅
      SheafOfModules.unit X.left.ringCatSheaf) :=
  KernelsDet.nonempty_det_kernel_iso_unit hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ
    (isFiniteLocallyFree_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ)

/-- **`∑ [Pᵢ] = 0` for `h⁰(A)` classes of `Pic⁰(X)` in a kernel, unconditionally**
(`KernelsHigherRank.sum_cls_eq_zero_kernel` without its local freeness hypothesis). -/
theorem sum_cls_eq_zero_kernel' (hdim : topologicalKrullDim X.left = 2)
    (hamp : Scheme.Modules.IsAmple X.left L) (n : ℕ) (hn : 2 ≤ n)
    (hh0 : Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n)
    (hNS : ∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
        c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
          Faltings.picZero ℂ X)
    (t : Γ(L, ⊤)) [IsProper (curveOf X L t)] [Smooth (curveOf X L t)] [IsCurve ℂ (curveOf X L t)]
    [IsLocallyNoetherian (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme]
    (D K : Stacks.Zeta.ClosedPoint (Stacks.RegularSectionSequence.zeroScheme X.left L t).subscheme
      →₀ ℤ)
    (hKc : IsCanonicalDivisor (curveOf X L t) K)
    (s : Fin (h0 (curveOf X L t) D) → (pushedLineBundle L t D).sections)
    (hD : IsBasePointFree (curveOf X L t) D) (hs : IsLMData L t D s)
    (ψ : lmE _ s ⟶ pushedLineBundle L t (K - D)) (hψ : ψ ≠ 0) (k : ℕ)
    (hk : k + 1 = h0 (curveOf X L t) D)
    (P : Fin (k + 1) → X.left.Modules) [∀ i, Stacks.Ample.IsInvertibleModule X.left (P i)]
    (hp : ∀ i, cls (P i) ∈ Faltings.picZero ℂ X) (hinj : Function.Injective (fun i => cls (P i)))
    (u : ∀ i, P i ⟶ kernel ψ) (hu : ∀ i, u i ≠ 0) :
    ∑ i, cls (P i) = 0 :=
  KernelsHigherRank.sum_cls_eq_zero_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ
    (isFiniteLocallyFree_kernel hdim hamp n hn hh0 hNS t D K hKc s hD hs ψ hψ) k hk P hp hinj u hu

end Kernel

end KernelsLocallyFree
end AbelianPetri
