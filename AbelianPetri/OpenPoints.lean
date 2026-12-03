/-
Copyright (c) 2026 Marcello Paris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Paris
-/
import AbelianPetri.LMGenerationProof
import AbelianPetri.StructureChi
import AbelianPetri.HodgeSymmetry
import AbelianPetri.LMStable
import AbelianPetri.HomCountProof
import AbelianPetri.LMStabilityProof
import AbelianPetri.FlatInTrivialProof
import AbelianPetri.DegreeDivisibleProof
import AbelianPetri.ExtensionStableProof
import AbelianPetri.CanonicalMapProof
import AbelianPetri.Prop315Proof
import AbelianPetri.BogomolovProof
import AbelianPetri.CanonicalSequenceProof
import AbelianPetri.InfinitesimalProof
import AbelianPetri.ChiEndProof
import AbelianPetri.CokernelImage
import AbelianPetri.NormalSections
import AbelianPetri.CanonicalNormal
import AbelianPetri.CharZeroBertini
import AbelianPetri.SardDecomposition
import AbelianPetri.CokernelInvertible
import AbelianPetri.SimpleBasePoints
import AbelianPetri.SardStrata
import AbelianPetri.CokernelPairing
import AbelianPetri.BaseLocusCount
import AbelianPetri.SardBN
import AbelianPetri.CokernelTwist
import AbelianPetri.KLGroup
import AbelianPetri.PareschiExplicit
import AbelianPetri.BasePointsClosed
import AbelianPetri.KLRiemannRoch
import AbelianPetri.LengthBound
import AbelianPetri.LocalLength
import AbelianPetri.ZeroDim
import AbelianPetri.Koszul
import AbelianPetri.TwistFamilyProof
import AbelianPetri.SardUniversal
import AbelianPetri.CurveCut
import AbelianPetri.StalkTwist
import AbelianPetri.KLLeray
import AbelianPetri.SardFamily
import AbelianPetri.KLEdge
import AbelianPetri.KLMumford
import AbelianPetri.KLVanish
import AbelianPetri.SardGrauert
import AbelianPetri.KLBaseChange
import AbelianPetri.MumfordStalks
import AbelianPetri.SardH0BaseChange
import AbelianPetri.SardH0Proof
import AbelianPetri.KLClosed
import AbelianPetri.KLFinite
import AbelianPetri.KLSeesaw

/-!
# The named statements as closed propositions

Each named statement of `SurfaceBackground38` depends on the surface `X`, the polarization `L`
and `n`. Here each is closed off over the setting of `MainTheorem` (an abelian surface, `L` ample
with `h⁰(L) = n ≥ 2` and `Pic X = ℤ[L] + Pic⁰ X`), so that it is a single `Prop` with a content
address, published as a CA open point (`Registry.lean`). `openLMGeneration` proves one of them;
`openChiStructureZero_of_h1` reduces `ChiStructureZero` to `H1StructureTwo` (`h¹(𝒪_X) ≥ 2`), and
`openH1StructureTwo`, `openChiStructureZero` prove both; `mainTheorem_of_openPoints` states the
theorem as conditional on exactly 6 (`OpenFlatInTrivial`, `OpenDegreeDivisible`, `OpenLMStability` and `OpenExtensionStable` are proved, `OpenHomCount` is proved too, and `OpenLMStability` follows
from `OpenDegreeDivisible` and `OpenFlatInTrivial`, `openLMStability_of`): `OpenImageOnCurve` is proved (`openImageOnCurve`) and
`OpenLMStableE` is reduced to `OpenLMStability` (`openLMStableE_of`).
-/

open AlgebraicGeometry CategoryTheory

namespace AbelianPetri

/-- The setting of `MainTheorem`: `P X L n` for every abelian surface `X`, ample `L` with
`h⁰(L) = n ≥ 2` and `Pic X = ℤ[L] + Pic⁰ X`. -/
def OnEverySetting
    (P : (X : Over (Spec (.of ℂ))) → [GrpObj X] → [IsAbelianVariety ℂ X] →
      (L : X.left.Modules) → [Stacks.Ample.IsInvertibleModule X.left L] → ℕ → Prop) : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [GrpObj X] [IsAbelianVariety ℂ X],
    topologicalKrullDim X.left = 2 →
    ∀ (L : X.left.Modules) [Stacks.Ample.IsInvertibleModule X.left L],
    Scheme.Modules.IsAmple X.left L →
    ∀ n : ℕ, 2 ≤ n → Module.finrank ℂ (cohomologyOverField ℂ X.hom L 0) = n →
    (∀ c : Stacks.Picard.ofScheme X.left, ∃ m : ℤ,
      c - m • Stacks.SheafOfModules.picardClass X.left.presheaf
        (Stacks.RingedSpace.structureIsSheaf X.left.toRingedSpace) L inferInstance ∈
        Faltings.picZero ℂ X) →
    P X L n

/-- `ChiStructureZero`, closed over the setting. -/
def OpenChiStructureZero : Prop := OnEverySetting fun X _ _ _ _ _ => ChiStructureZero X
/-- `H1StructureTwo` (`h¹(𝒪_X) ≥ 2`), closed over the setting. -/
def OpenH1StructureTwo : Prop := OnEverySetting fun X _ _ _ _ _ => H1StructureTwo X
/-- `DegreeDivisible`, closed over the setting. -/
def OpenDegreeDivisible : Prop := OnEverySetting fun X _ _ L _ _ => DegreeDivisible X L
/-- `FlatInTrivial`, closed over the setting. -/
def OpenFlatInTrivial : Prop := OnEverySetting fun X _ _ L _ _ => FlatInTrivial X L
/-- `LMGeneration`, closed over the setting. -/
def OpenLMGeneration : Prop := OnEverySetting fun X _ _ L _ _ => LMGeneration X L
/-- `ImageOnCurve`, closed over the setting. -/
def OpenImageOnCurve : Prop := OnEverySetting fun X _ _ L _ _ => ImageOnCurve X L
/-- `CanonicalMap`, closed over the setting. -/
def OpenCanonicalMap : Prop := OnEverySetting fun X _ _ L _ _ => CanonicalMap X L
/-- `CanonicalQuotientOnCurve`, closed over the setting. -/
def OpenCanonicalQuotientOnCurve : Prop :=
  OnEverySetting fun X _ _ L _ _ => CanonicalQuotientOnCurve X L
/-- `CanonicalSequence` (the canonical map is onto with kernel `𝒪^h`), closed over the setting. -/
def OpenCanonicalSequence : Prop :=
  OnEverySetting fun X _ _ L _ _ => P315.CanonicalSequence X L
/-- `ChiEndFormula` (Riemann–Roch for `End F`), closed over the setting. -/
def OpenChiEndFormula : Prop := OnEverySetting fun X _ _ L _ _ => Bogo.ChiEndFormula X L
/-- `CokernelOnCurve` (the cokernel of `𝒪^h → E` is `i_*N`, `[N] + [A] = [L|_C]`), closed over
the setting. -/
def OpenCokernelOnCurve : Prop := OnEverySetting fun X _ _ L _ _ => CanSeq.CokernelOnCurve X L
/-- `CokernelClass` (the sheaf `N` on `C` with `i_*N ≅ coker ι` is invertible of class
`[L|_C] - [A]`), closed over the setting. -/
def OpenCokernelClass : Prop := OnEverySetting fun X _ _ L _ _ => CanSeq.CokernelClass X L
/-- Proposizione 1.8 on normal sections (`ν` through Serre duality), closed over the setting. -/
def OpenPareschi18Normal : Prop :=
  OnEverySetting fun X _ _ L _ n => InfBN.Pareschi18Normal X L n
/-- Bertini's input (`|L|` base-point-free for `n ≥ 3`, the generic curve smooth for `n = 2`),
closed over the setting. -/
def OpenBertiniInput : Prop := OnEverySetting fun X _ _ L _ n => BertiniInput X L n
/-- The class of the invertible `N` with `i_*N ≅ coker ι`, closed over the setting. -/
def OpenCokernelClassInv : Prop := OnEverySetting fun X _ _ L _ _ => CanSeq.CokernelClassInv X L
/-- The base locus of `|L|` (none for `n ≥ 3`, simple for `n = 2`), closed over the setting. -/
def OpenBaseLocus : Prop := OnEverySetting fun X _ _ L _ n => BaseLocus X L n
/-- A nonzero pairing `N ⊗ A → i^*L` for the `N` of the cokernel, closed over the setting. -/
def OpenCokernelPairing : Prop := OnEverySetting fun X _ _ L _ _ => CanSeq.CokernelPairing X L
/-- The base points of `|L|` are closed, closed over the setting. -/
def OpenBasePointsClosed : Prop := OnEverySetting fun X _ _ L _ _ => BasePointsClosed X L
/-- Multiplicities on `Bs|L|` sum to at most `2n`, closed over the setting. -/
def OpenBaseLengthBound : Prop := OnEverySetting fun X _ _ L _ n => BaseLengthBound X L n
/-- `K(L)`, of order `n²`, acts freely on `Bs|L|`, closed over the setting. -/
def OpenKLTranslations : Prop := OnEverySetting fun X _ _ L _ n => KLTranslations X L n
/-- Every linear deformation of `C_t` is `V(t + εu)`, closed over the setting. -/
def OpenLinearIsDirection : Prop := OnEverySetting fun X _ _ L _ n => Sard.LinearIsDirection X L n
/-- The Brill–Noether pieces with their tangent data, closed over the setting. -/
def OpenExistsPiecesWithTangents : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ExistsPiecesWithTangents X L n
/-- A family `φ_k : N → i^*L` whose twist kills `E^∨`, closed over the setting. -/
def OpenTwistFamily : Prop := OnEverySetting fun X _ _ L _ _ => CanSeq.TwistFamily X L
/-- Prop. 1.8 on the linear deformations and the translations, closed over the setting. -/
def OpenPareschi18Explicit : Prop :=
  OnEverySetting fun X _ _ L _ n => InfBN.Pareschi18Explicit X L n
/-- One Brill–Noether piece over `|L|` per stratum `(r, d)`, closed over the setting. -/
def OpenExistsBNPieces : Prop := OnEverySetting fun X _ _ L _ n => Sard.ExistsBNPieces X L n
/-- `h⁰(C, lineBundle D) = h⁰(D)` on the curves of `|L|`, closed over the setting. -/
def OpenLineBundleH0 : Prop := OnEverySetting fun X _ _ L _ _ => Sard.LineBundleH0 X L
/-- A Brill–Noether family over `|L|`, closed over the setting. -/
def OpenExistsBNFamily : Prop := OnEverySetting fun X _ _ L _ n => Sard.ExistsBNFamily X L n
/-- Abstractly trivial first-order deformations extend every line bundle with its sections,
closed over the setting. -/
def OpenTrivialExtends : Prop := OnEverySetting fun X _ _ L _ _ => Sard.TrivialExtends X L
/-- Prop. 1.8 on normal sections with the spanning clause, closed over the setting. -/
def OpenPareschi18NormalSpan : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.Pareschi18NormalSpan X L n
/-- Generic smoothness of `C ∈ |L|`, closed over the setting. -/
def OpenSmoothGenerically : Prop := OnEverySetting fun X _ _ L _ n => InfBN.SmoothGenerically X L n
/-- The Sard step of Corollario 1.9, closed over the setting. -/
def OpenSardStep : Prop := OnEverySetting fun X _ _ L _ n => InfBN.SardStep X L n
/-- Proposizione 1.8 [Pareschi], closed over the setting. -/
def OpenPareschi18 : Prop := OnEverySetting fun X _ _ L _ n => InfBN.Pareschi18 X L n
/-- `HomCount`, closed over the setting. -/
def OpenHomCount : Prop := OnEverySetting fun X _ _ L _ _ => HomCount X L
/-- `BogomolovSemistable`, closed over the setting. -/
def OpenBogomolovSemistable : Prop := OnEverySetting fun X _ _ L _ _ => BogomolovSemistable X L
/-- `MukaiKernelHomogeneous`, closed over the setting. -/
def OpenMukaiKernelHomogeneous : Prop :=
  OnEverySetting fun X _ _ L _ _ => MukaiKernelHomogeneous X L
/-- `LMStableE`, closed over the setting. -/
def OpenLMStableE : Prop := OnEverySetting fun X _ _ L _ n => LMStableE X L n
/-- `LMStability` (Prop 2.1, stability of `E_{C,A}`), closed over the setting. -/
def OpenLMStability : Prop := OnEverySetting fun X _ _ L _ _ => LMStability X L
/-- `Prop314`, closed over the setting. -/
def OpenProp314 : Prop := OnEverySetting fun X _ _ L _ _ => Prop314 X L
/-- `ExtensionStable`, closed over the setting. -/
def OpenExtensionStable : Prop := OnEverySetting fun X _ _ L _ _ => ExtensionStable X L
/-- `Prop315`, closed over the setting. -/
def OpenProp315 : Prop := OnEverySetting fun X _ _ L _ _ => Prop315 X L
/-- `InfinitesimalCriterion`, closed over the setting. -/
def OpenInfinitesimalCriterion : Prop :=
  OnEverySetting fun X _ _ L _ n => InfinitesimalCriterion X L n

/-- **`OpenLMGeneration` is proved** (`lmGeneration`). -/
theorem openLMGeneration : OpenLMGeneration :=
  fun X _ _ _ L _ _ _ _ _ _ => lmGeneration X L

/-- **`χ(𝒪_X) = 0` from `h¹(𝒪_X) ≥ 2`** (`chiStructureZero_iff`: `χ(𝒪_X) = 2 - h¹(𝒪_X)` and
`h¹(𝒪_X) ≤ 2`). -/
theorem openChiStructureZero_of_h1 (h : OpenH1StructureTwo) : OpenChiStructureZero :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    (chiStructureZero_iff X hdim L hamp).2 (h X hdim L hamp n hn hh0 hNS)

/-- `OpenH1StructureTwo`, proved: Hodge symmetry in degree one (`h1StructureTwo`). -/
theorem openH1StructureTwo : OpenH1StructureTwo :=
  fun X _ _ hdim L _ hamp _ _ _ _ => h1StructureTwo X hdim L hamp

/-- `OpenChiStructureZero`, proved. -/
theorem openChiStructureZero : OpenChiStructureZero :=
  openChiStructureZero_of_h1 openH1StructureTwo

/-- `OpenImageOnCurve`, proved (`imageOnCurve`). -/
theorem openImageOnCurve : OpenImageOnCurve := fun X _ _ _ L _ _ _ _ _ _ => by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact imageOnCurve X L

/-- **`OpenLMStableE` from `OpenLMStability`**: the invariants of `E_{C,A}` are proved. -/
theorem openLMStableE_of (h : OpenLMStability) : OpenLMStableE :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    lmStableE_of X hdim L hamp n (by rw [chi_eq_h0 X hdim L hamp, hh0])
      (h X hdim L hamp n hn hh0 hNS)

/-- `OpenHomCount`, proved (`homCount`). -/
theorem openHomCount : OpenHomCount := fun X _ _ hdim L _ _ _ _ _ _ => homCount X L hdim

/-- **`OpenLMStability` from `OpenDegreeDivisible` and `OpenFlatInTrivial`**
(`lmStability_of`). -/
theorem openLMStability_of (hdiv : OpenDegreeDivisible) (hF : OpenFlatInTrivial) :
    OpenLMStability :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    lmStability_of X hdim L hamp
      (by rw [chi_eq_h0 X hdim L hamp, hh0]; exact_mod_cast (by omega : 0 < n))
      (hdiv X hdim L hamp n hn hh0 hNS) (hF X hdim L hamp n hn hh0 hNS)

/-- **`OpenFlatInTrivial` is proved.** -/
theorem openFlatInTrivial : OpenFlatInTrivial := fun X _ _ hdim L _ hamp _ _ _ _ => by
  have : IsProper X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Smooth X.hom := smooth_hom X
  have : IsNormal X.left := isNormal_of_smooth_over_field X.hom
  exact flatInTrivial hdim hamp (chiStructureZero X hdim L hamp)


/-- **`OpenDegreeDivisible` is proved** (`degreeDivisible`). -/
theorem openDegreeDivisible : OpenDegreeDivisible :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS => degreeDivisible X hdim L hamp n hn hh0 hNS

/-- **`OpenLMStability` is proved.** -/
theorem openLMStability : OpenLMStability :=
  openLMStability_of openDegreeDivisible openFlatInTrivial

/-- **`OpenExtensionStable` is proved** (`extensionStable`). -/
theorem openExtensionStable : OpenExtensionStable :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS => extensionStable X hdim L hamp n hn hh0 hNS

/-- **`OpenCanonicalMap` from `OpenCanonicalQuotientOnCurve` and `OpenBogomolovSemistable`**
(`canonicalMap_of_quotient`). -/
theorem openCanonicalMap_of (hq : OpenCanonicalQuotientOnCurve)
    (hBog : OpenBogomolovSemistable) : OpenCanonicalMap :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    canonicalMap_of_quotient X hdim L hamp n hn hh0 hNS (hBog X hdim L hamp n hn hh0 hNS)
      (hq X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on 6 open points, through `CanonicalQuotientOnCurve`, Mukai,
3.14 and 3.15 (superseded by `mainTheorem_of_openPoints`). -/
theorem mainTheorem_of_openPoints_six
    (hq : OpenCanonicalQuotientOnCurve) (hBog : OpenBogomolovSemistable)
    (hM : OpenMukaiKernelHomogeneous) (h314 : OpenProp314)
    (h315 : OpenProp315) (h1 : OpenInfinitesimalCriterion) :
    MainTheorem :=
  mainTheorem_of_47 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hBog X hdim L hamp n hn hh0 hNS, hM X hdim L hamp n hn hh0 hNS,
      hq X hdim L hamp n hn hh0 hNS, h314 X hdim L hamp n hn hh0 hNS,
      h315 X hdim L hamp n hn hh0 hNS, h1 X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenProp315` from `OpenBogomolovSemistable` and `OpenCanonicalSequence`**
(`P315.prop315_of_canonicalSequence`). -/
theorem openProp315_of (hBog : OpenBogomolovSemistable) (hcs : OpenCanonicalSequence) :
    OpenProp315 :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    P315.prop315_of_canonicalSequence hdim hamp
      (by rw [chi_eq_h0 X hdim L hamp, hh0]; exact_mod_cast (by omega : 0 < n))
      (degreeDivisible X hdim L hamp n hn hh0 hNS) (hBog X hdim L hamp n hn hh0 hNS)
      (hcs X hdim L hamp n hn hh0 hNS)

/-- **`OpenCanonicalMap` from `OpenCanonicalSequence`**. -/
theorem openCanonicalMap_of_sequence (hcs : OpenCanonicalSequence) : OpenCanonicalMap :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    P315.canonicalMap_of_canonicalSequence X L (hcs X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on Bogomolov, the canonical sequence and chapter 1. -/
theorem mainTheorem_of_openPoints_bogomolov (hBog : OpenBogomolovSemistable)
    (hcs : OpenCanonicalSequence) (h1 : OpenInfinitesimalCriterion) : MainTheorem :=
  mainTheorem_of_48 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hBog X hdim L hamp n hn hh0 hNS, hcs X hdim L hamp n hn hh0 hNS,
      h1 X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenBogomolovSemistable` from `OpenChiEndFormula`**
(`bogomolovSemistable_of_chiEndFormula`). -/
theorem openBogomolovSemistable_of (hC : OpenChiEndFormula) : OpenBogomolovSemistable :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    bogomolovSemistable_of_chiEndFormula X hdim L hamp
      (by rw [chi_eq_h0 X hdim L hamp, hh0]; exact_mod_cast (by omega : 0 < n))
      (hC X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on `χ(End F)`, the canonical sequence and chapter 1. -/
theorem mainTheorem_of_openPoints_sequence (hC : OpenChiEndFormula)
    (hcs : OpenCanonicalSequence) (h1 : OpenInfinitesimalCriterion) : MainTheorem :=
  mainTheorem_of_49 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hC X hdim L hamp n hn hh0 hNS, hcs X hdim L hamp n hn hh0 hNS,
      h1 X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenCanonicalSequence` from `OpenCokernelOnCurve`**
(`CanSeq.canonicalSequence_of_cokernelOnCurve`). -/
theorem openCanonicalSequence_of_cokernelOnCurve (h : OpenCokernelOnCurve) :
    OpenCanonicalSequence :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    CanSeq.canonicalSequence_of_cokernelOnCurve X hdim L hamp n hh0 (h X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on `χ(End F)`, the cokernel on the curve and chapter 1. -/
theorem mainTheorem_of_openPoints_three (hC : OpenChiEndFormula)
    (hq : OpenCokernelOnCurve) (h1 : OpenInfinitesimalCriterion) : MainTheorem :=
  mainTheorem_of_50 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hC X hdim L hamp n hn hh0 hNS, hq X hdim L hamp n hn hh0 hNS,
      h1 X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenInfinitesimalCriterion` from its three ingredients** (`InfBN.infinitesimalCriterion_of`,
Lemma 1.10 proved). -/
theorem openInfinitesimalCriterion_of (hsm : OpenSmoothGenerically) (hsard : OpenSardStep)
    (hp : OpenPareschi18) : OpenInfinitesimalCriterion :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    InfBN.infinitesimalCriterion_of (hsm X hdim L hamp n hn hh0 hNS)
      (hsard X hdim L hamp n hn hh0 hNS) (hp X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on 5 open points, `χ(End F)` among them. -/
theorem mainTheorem_of_openPoints_five (hC : OpenChiEndFormula) (hq : OpenCokernelOnCurve)
    (hsm : OpenSmoothGenerically) (hsard : OpenSardStep) (hp : OpenPareschi18) : MainTheorem :=
  mainTheorem_of_51 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hC X hdim L hamp n hn hh0 hNS, hq X hdim L hamp n hn hh0 hNS,
      hsm X hdim L hamp n hn hh0 hNS, hsard X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenChiEndFormula` is proved** (`chiEndFormula`). -/
theorem openChiEndFormula : OpenChiEndFormula :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS => chiEndFormula X hdim L hamp n hn hh0 hNS

/-- **`OpenBogomolovSemistable` is proved.** -/
theorem openBogomolovSemistable : OpenBogomolovSemistable :=
  openBogomolovSemistable_of openChiEndFormula

/-- The theorem conditional on `CokernelOnCurve` and chapter 1. -/
theorem mainTheorem_of_openPoints_cokernel (hq : OpenCokernelOnCurve)
    (hsm : OpenSmoothGenerically) (hsard : OpenSardStep) (hp : OpenPareschi18) : MainTheorem :=
  mainTheorem_of_52 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hq X hdim L hamp n hn hh0 hNS, hsm X hdim L hamp n hn hh0 hNS,
      hsard X hdim L hamp n hn hh0 hNS, hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenCokernelOnCurve` from `OpenCokernelClass`** (`CanSeq.cokernelOnCurve_of_class`). -/
theorem openCokernelOnCurve_of_class (h : OpenCokernelClass) : OpenCokernelOnCurve :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    CanSeq.cokernelOnCurve_of_class X hdim L (h X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on `Pareschi18` on deformations. -/
theorem mainTheorem_of_openPoints_deformations (hc : OpenCokernelClass)
    (hsm : OpenSmoothGenerically) (hsard : OpenSardStep) (hp : OpenPareschi18) : MainTheorem :=
  mainTheorem_of_53 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hsm X hdim L hamp n hn hh0 hNS,
      hsard X hdim L hamp n hn hh0 hNS, hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenPareschi18` from `OpenPareschi18Normal`** (`InfBN.pareschi18_of_normal`). -/
theorem openPareschi18_of_normal (h : OpenPareschi18Normal) : OpenPareschi18 :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    InfBN.pareschi18_of_normal (h X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on `SmoothGenerically` whole. -/
theorem mainTheorem_of_openPoints_smooth (hc : OpenCokernelClass)
    (hsm : OpenSmoothGenerically) (hsard : OpenSardStep) (hp : OpenPareschi18Normal) :
    MainTheorem :=
  mainTheorem_of_54 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hsm X hdim L hamp n hn hh0 hNS,
      hsard X hdim L hamp n hn hh0 hNS, hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenSmoothGenerically` from `OpenBertiniInput`** (Bertini in characteristic `0`). -/
theorem openSmoothGenerically_of_bertiniInput (h : OpenBertiniInput) : OpenSmoothGenerically :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    smoothGenerically_of_bertiniInput X hdim L hamp n hn hh0 (h X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on `SardStep` and `Pareschi18Normal`. -/
theorem mainTheorem_of_openPoints_sard (hc : OpenCokernelClass)
    (hb : OpenBertiniInput) (hsard : OpenSardStep) (hp : OpenPareschi18Normal) :
    MainTheorem :=
  mainTheorem_of_55 fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hb X hdim L hamp n hn hh0 hNS,
      hsard X hdim L hamp n hn hh0 hNS, hp X hdim L hamp n hn hh0 hNS⟩

/-- The theorem conditional on `CokernelClass`. -/
theorem mainTheorem_of_openPoints_class (hc : OpenCokernelClass) (hb : OpenBertiniInput)
    (hF : OpenExistsBNFamily) (hS : Sard.ExistsSmoothPiece) (htriv : OpenTrivialExtends)
    (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_56 hS fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hb X hdim L hamp n hn hh0 hNS,
      hF X hdim L hamp n hn hh0 hNS, htriv X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenCokernelClass` from `OpenCokernelClassInv`** (`N` is invertible). -/
theorem openCokernelClass_of_inv (h : OpenCokernelClassInv) : OpenCokernelClass :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    CanSeq.cokernelClass_of_inv X hdim L (h X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on `BertiniInput`. -/
theorem mainTheorem_of_openPoints_bertini (hc : OpenCokernelClassInv) (hb : OpenBertiniInput)
    (hF : OpenExistsBNFamily) (hS : Sard.ExistsSmoothPiece) (htriv : OpenTrivialExtends)
    (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_57 hS fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hb X hdim L hamp n hn hh0 hNS,
      hF X hdim L hamp n hn hh0 hNS, htriv X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenBertiniInput` from `OpenBaseLocus`** (Bertini with simple base points). -/
theorem openBertiniInput_of_baseLocus (h : OpenBaseLocus) : OpenBertiniInput :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    bertiniInput_of X hdim L hamp n hh0 (h X hdim L hamp n hn hh0 hNS).1
      (h X hdim L hamp n hn hh0 hNS).2

/-- The theorem conditional on `ExistsBNFamily`, `ExistsSmoothPiece`, `TrivialExtends`. -/
theorem mainTheorem_of_openPoints_family (hc : OpenCokernelClassInv) (hb : OpenBaseLocus)
    (hF : OpenExistsBNFamily) (hS : Sard.ExistsSmoothPiece) (htriv : OpenTrivialExtends)
    (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_58 hS fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hb X hdim L hamp n hn hh0 hNS,
      hF X hdim L hamp n hn hh0 hNS, htriv X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- **`Sard.ExistsSmoothPiece` is proved** (`Sard.existsSmoothPiece`). -/
theorem existsSmoothPiece_proved : Sard.ExistsSmoothPiece := Sard.existsSmoothPiece

/-- The theorem conditional on `CokernelClassInv`. -/
theorem mainTheorem_of_openPoints_classInv (hc : OpenCokernelClassInv) (hb : OpenBaseLocus)
    (hP : OpenExistsBNPieces) (hdeg : Sard.DegreeBound) (hL : OpenLineBundleH0)
    (hT : Sard.TrivialH0) (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_59 hdeg hT fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hb X hdim L hamp n hn hh0 hNS,
      hP X hdim L hamp n hn hh0 hNS, hL X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenCokernelClassInv` from `OpenCokernelPairing`** (equal degrees, Stacks 0B40). -/
theorem openCokernelClassInv_of_pairing (h : OpenCokernelPairing) : OpenCokernelClassInv :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    CanSeq.cokernelClassInv_of_pairing X hdim L hamp n hh0 (h X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on `BaseLocus`. -/
theorem mainTheorem_of_openPoints_baseLocus (hc : OpenCokernelPairing) (hb : OpenBaseLocus)
    (hP : OpenExistsBNPieces) (hdeg : Sard.DegreeBound) (hL : OpenLineBundleH0)
    (hT : Sard.TrivialH0) (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_60 hdeg hT fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hb X hdim L hamp n hn hh0 hNS,
      hP X hdim L hamp n hn hh0 hNS, hL X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenBaseLocus` from the counting** (`baseLocus_of`). -/
theorem openBaseLocus_of (hcl : OpenBasePointsClosed) (hlen : OpenBaseLengthBound)
    (hK : OpenKLTranslations) : OpenBaseLocus :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    baseLocus_of X L n (hcl X hdim L hamp n hn hh0 hNS) (hlen X hdim L hamp n hn hh0 hNS)
      (hK X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on 9 open points, the Brill–Noether pieces whole. -/
theorem mainTheorem_of_openPoints_pieces (hc : OpenCokernelPairing) (hcl : OpenBasePointsClosed)
    (hlen : OpenBaseLengthBound) (hK : OpenKLTranslations)
    (hP : OpenExistsBNPieces) (hdeg : Sard.DegreeBound) (hL : OpenLineBundleH0)
    (hT : Sard.TrivialH0) (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_61 hdeg hT fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hcl X hdim L hamp n hn hh0 hNS,
      hlen X hdim L hamp n hn hh0 hNS, hK X hdim L hamp n hn hh0 hNS,
      hP X hdim L hamp n hn hh0 hNS, hL X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- **`Sard.DegreeBound` is proved.** -/
theorem degreeBound_proved : Sard.DegreeBound := Sard.Deg.degreeBound

/-- **`OpenLineBundleH0` is proved.** -/
theorem openLineBundleH0 : OpenLineBundleH0 :=
  fun X _ _ _ L _ _ _ _ _ _ => Sard.lineBundleH0 X L

/-- The theorem conditional on `CokernelPairing`. -/
theorem mainTheorem_of_openPoints_pairing (hc : OpenCokernelPairing) (hcl : OpenBasePointsClosed)
    (hlen : OpenBaseLengthBound) (hK : OpenKLTranslations) (hA : OpenLinearIsDirection)
    (hP : OpenExistsPiecesWithTangents) (hT : Sard.TrivialH0)
    (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_62 hT fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hcl X hdim L hamp n hn hh0 hNS,
      hlen X hdim L hamp n hn hh0 hNS, hK X hdim L hamp n hn hh0 hNS,
      hA X hdim L hamp n hn hh0 hNS, hP X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- The theorem conditional on `KLTranslations`. -/
theorem mainTheorem_of_openPoints_kl (hc : OpenTwistFamily) (hcl : OpenBasePointsClosed)
    (hlen : OpenBaseLengthBound) (hK : OpenKLTranslations) (hA : OpenLinearIsDirection)
    (hP : OpenExistsPiecesWithTangents) (hT : Sard.TrivialH0)
    (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_63 hT fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hcl X hdim L hamp n hn hh0 hNS,
      hlen X hdim L hamp n hn hh0 hNS, hK X hdim L hamp n hn hh0 hNS,
      hA X hdim L hamp n hn hh0 hNS, hP X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- `KL.OrderChi` (`|K(L)| = χ(L)²`), closed over the setting. -/
def OpenKLOrderChi : Prop := OnEverySetting fun X _ _ L _ _ => KL.OrderChi X L

/-- `KL.OrderChiLower` (`|K(L)| ≥ χ(L)²`), closed over the setting. -/
def OpenKLOrderChiLower : Prop := OnEverySetting fun X _ _ L _ _ => KL.OrderChiLower X L

theorem openKLOrderChiLower_of (hK : OpenKLOrderChi) : OpenKLOrderChiLower := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  exact KL.orderChiLower_of_orderChi X L (by rw [hχ]; exact_mod_cast (by omega : n ≠ 0))
    (hK X hdim L hamp n hn hh0 hNS)

/-- **`OpenKLTranslations` from `|K(L)| = χ(L)²` and closed base points.** -/
theorem openKLTranslations_of (hcl : OpenBasePointsClosed) (hK : OpenKLOrderChiLower) :
    OpenKLTranslations := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  obtain ⟨f, hf, hfK⟩ := KL.exists_injective_of_orderChiLower X L
    (hK X hdim L hamp n hn hh0 hNS) hχ
  have hcl' : BasePointsClosed X L := hcl X hdim L hamp n hn hh0 hNS
  unfold KLTranslations
  intro hfd
  exact KL.klTranslations_of X L n hcl' f hf hfK

/-- **`OpenBaseLocus`** through `baseLocus_of`, with `KLTranslations` replaced by
`|K(L)| ≥ χ(L)²`. -/
theorem openBaseLocus_of_kl (hcl : OpenBasePointsClosed) (hlen : OpenBaseLengthBound)
    (hK : OpenKLOrderChiLower) : OpenBaseLocus := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  have : IsIntegral X.left := inferInstance
  exact baseLocus_of X L n (hcl X hdim L hamp n hn hh0 hNS) (hlen X hdim L hamp n hn hh0 hNS)
    (openKLTranslations_of hcl hK X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on `Pareschi18NormalSpan`. -/
theorem mainTheorem_of_openPoints_normalSpan (hc : OpenTwistFamily) (hcl : OpenBasePointsClosed)
    (hlen : OpenBaseLengthBound) (hK : OpenKLOrderChiLower) (hA : OpenLinearIsDirection)
    (hP : OpenExistsPiecesWithTangents) (hT : Sard.TrivialH0)
    (hp : OpenPareschi18NormalSpan) : MainTheorem :=
  mainTheorem_of_openPoints_kl hc hcl hlen (openKLTranslations_of hcl hK) hA hP hT hp

/-- The theorem conditional on 8 open points, `BasePointsClosed` among them. -/
theorem mainTheorem_of_openPoints_closed (hc : OpenTwistFamily) (hcl : OpenBasePointsClosed)
    (hlen : OpenBaseLengthBound) (hK : OpenKLOrderChiLower) (hA : OpenLinearIsDirection)
    (hP : OpenExistsPiecesWithTangents) (hT : Sard.TrivialH0)
    (hp : OpenPareschi18Explicit) : MainTheorem :=
  mainTheorem_of_64 hT fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    ⟨hc X hdim L hamp n hn hh0 hNS, hcl X hdim L hamp n hn hh0 hNS,
      hlen X hdim L hamp n hn hh0 hNS, openKLTranslations_of hcl hK X hdim L hamp n hn hh0 hNS,
      hA X hdim L hamp n hn hh0 hNS, hP X hdim L hamp n hn hh0 hNS,
      hp X hdim L hamp n hn hh0 hNS⟩

/-- **`OpenBasePointsClosed` is proved.** -/
theorem openBasePointsClosed : OpenBasePointsClosed :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS => basePointsClosed_of X hdim L hamp n hn hh0 hNS

/-- The theorem conditional on 7 open points, `|K(L)| ≥ χ(L)²` among them. -/
theorem mainTheorem_of_openPoints_orderChi (hc : OpenTwistFamily)
    (hlen : OpenBaseLengthBound) (hK : OpenKLOrderChiLower) (hA : OpenLinearIsDirection)
    (hP : OpenExistsPiecesWithTangents) (hT : Sard.TrivialH0)
    (hp : OpenPareschi18Explicit) : MainTheorem :=
  mainTheorem_of_openPoints_closed hc openBasePointsClosed hlen hK hA hP hT hp

/-- `KL.ShearChi`, closed over the setting. -/
def OpenKLShearChi : Prop := OnEverySetting fun X _ _ L _ _ => KL.ShearChi X L
/-- `KL.ChiProduct`, closed over the setting. -/
def OpenKLChiProduct : Prop := OnEverySetting fun X _ _ L _ _ => KL.ChiProduct X L
/-- `KL.ChiKernel`, closed over the setting. -/
def OpenKLChiKernel : Prop := OnEverySetting fun X _ _ L _ _ => KL.ChiKernel X L

/-- **`OpenKLOrderChi` from shear invariance, Künneth and Leray.** -/
theorem openKLOrderChi_of_mumford (hs : OpenKLShearChi) (hk : OpenKLChiProduct)
    (hl : OpenKLChiKernel) : OpenKLOrderChi := fun X _ _ hdim L _ hamp n hn hh0 hNS =>
  KL.orderChi_of X L
    (KL.chi_mumfordBundle X L hdim hamp (hs X hdim L hamp n hn hh0 hNS)
      (hk X hdim L hamp n hn hh0 hNS))
    (hl X hdim L hamp n hn hh0 hNS)

/-- **`OpenKLOrderChiLower`** from the three Mumford pieces. -/
theorem openKLOrderChiLower_of_mumford (hs : OpenKLShearChi) (hk : OpenKLChiProduct)
    (hl : OpenKLChiKernel) : OpenKLOrderChiLower :=
  openKLOrderChiLower_of (openKLOrderChi_of_mumford hs hk hl)

/-- **`OpenKLOrderChi` from Künneth and Leray** (`ShearChi` is proved). -/
theorem openKLOrderChi_of_kunneth (hk : OpenKLChiProduct) (hl : OpenKLChiKernel) :
    OpenKLOrderChi :=
  openKLOrderChi_of_mumford (fun X _ _ _ L _ _ _ _ _ _ => KL.shearChi X L) hk hl

/-- `KL.ChiKernelLe`, closed over the setting. -/
def OpenKLChiKernelLe : Prop :=
  OnEverySetting fun X _ _ L _ _ => KL.ChiKernelLe X L

/-- **`OpenKLOrderChiLower` from Künneth and the Leray inequality `χ(M) ≤ |K(L)|`.** -/
theorem openKLOrderChiLower_of_kunneth_le (hk : OpenKLChiProduct) (hl : OpenKLChiKernelLe) :
    OpenKLOrderChiLower := fun X _ _ hdim L _ hamp n hn hh0 hNS =>
  have hχ : chi X L = n := by rw [chi_eq_h0 X hdim L hamp, hh0]
  KL.orderChiLower_of_le X L (by rw [hχ]; exact_mod_cast (by omega : n ≠ 0))
    (KL.chi_mumfordBundle X L hdim hamp (KL.shearChi X L) (hk X hdim L hamp n hn hh0 hNS))
    (hl X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on 8 open points, `BaseLengthBound` and `TrivialH0` among them. -/
theorem mainTheorem_of_openPoints_length (hc : OpenTwistFamily)
    (hlen : OpenBaseLengthBound) (hk : OpenKLChiProduct) (hl : OpenKLChiKernelLe)
    (hA : OpenLinearIsDirection) (hP : OpenExistsPiecesWithTangents) (hT : Sard.TrivialH0)
    (hp : OpenPareschi18Explicit) : MainTheorem :=
  mainTheorem_of_openPoints_orderChi hc hlen (openKLOrderChiLower_of_kunneth_le hk hl) hA hP hT hp

/-- The Koszul identity `χ(𝒪_{C₁ ∩ C₂}) = L·L`, closed over the setting. -/
def OpenKoszulIdentity : Prop :=
  OnEverySetting fun X _ _ L _ _ => ∀ hd, LengthBoundProof.KoszulIdentity L hd
/-- Lengths on a `0`-dimensional subscheme sum to at most `χ`, closed over the setting. -/
def OpenZeroDimLength : Prop := OnEverySetting fun X _ _ _ _ _ => LengthBoundProof.ZeroDimLength X
/-- The stalk of `C₁ ∩ C₂` is `A_P/(f₁, f₂)`, at length one, closed over the setting. -/
def OpenLocalLengthOne : Prop :=
  OnEverySetting fun X _ _ L _ _ => LengthBoundProof.LocalLengthOne L
/-- Brill–Noether pieces with the tangent lower bound, closed over the setting. -/
def OpenPiecesWithTangentBounds : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ExistsPiecesWithTangentBounds X L n
/-- Prop. 1.8 split: a normal map of the translations with both vanishing clauses and the
spanning, closed over the setting. -/
def OpenPareschi18Split : Prop :=
  OnEverySetting fun X _ _ L _ n => ∃ nT : ∀ t : Γ(L, ⊤), InfBN.TangentVector X → InfBN.H0N L t,
    InfBN.Pareschi18Vanishing X L n nT ∧ InfBN.TranslationsIndependentFor X L nT

/-- **`Sard.TrivialH0` is proved** (flat base change of `H⁰`, Stacks 02KH). -/
theorem trivialH0_proved : Sard.TrivialH0 := Sard.trivialH0

/-- `BaseLengthBound` from the Koszul identity, lengths and the local length-one statement. -/
theorem openBaseLengthBound_of (hk : OpenKoszulIdentity) (hz : OpenZeroDimLength)
    (hl : OpenLocalLengthOne) : OpenBaseLengthBound := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  have hd : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hdim
  intro _
  exact LengthBoundProof.baseLengthBound_of L hd hamp n hh0 hn
    (hk X hdim L hamp n hn hh0 hNS hd.le) (hz X hdim L hamp n hn hh0 hNS)
    (LengthBoundProof.lengthOneSimple_of L hd (hl X hdim L hamp n hn hh0 hNS))
    (LengthBoundProof.twoMembers_of L hd hamp n hn hh0 hNS)

/-- `LinearIsDirection` from the closed fibre of a zero scheme and units. -/
theorem openLinearIsDirection_of (hF : Sard.ZeroSchemeClosedFibre)
    (hU : Sard.SameZeroSchemeUnit) : OpenLinearIsDirection :=
  fun _ _ _ _ _ _ _ _ _ _ _ => Sard.linearIsDirection_of hF hU

/-- `ExistsPiecesWithTangents` from the upper bound on `h⁰(A_ε)` and the pieces. -/
theorem openExistsPiecesWithTangents_of (hE : Sard.H0EpsUpperBound)
    (hB : OpenPiecesWithTangentBounds) : OpenExistsPiecesWithTangents :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.existsPiecesWithTangents_of hE (hB X hdim L hamp n hn hh0 hNS)

/-- `Pareschi18Explicit` from the split (spanning through `restrictionCodim`, proved). -/
theorem openPareschi18Explicit_of_split (h : OpenPareschi18Split) : OpenPareschi18Explicit := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  obtain ⟨nT, hv, hi⟩ := h X hdim L hamp n hn hh0 hNS
  exact InfBN.pareschi18Explicit_of_split hdim hamp nT hv hi

/-- The theorem conditional on 11 open points, the three base-locus length statements among them. -/
theorem mainTheorem_of_openPoints_koszul (hc : OpenTwistFamily) (hk : OpenKoszulIdentity)
    (hz : OpenZeroDimLength) (hl : OpenLocalLengthOne) (hkun : OpenKLChiProduct)
    (hler : OpenKLChiKernelLe) (hF : Sard.ZeroSchemeClosedFibre) (hU : Sard.SameZeroSchemeUnit)
    (hE : Sard.H0EpsUpperBound) (hB : OpenPiecesWithTangentBounds) (hp : OpenPareschi18Split) :
    MainTheorem :=
  mainTheorem_of_openPoints_length hc (openBaseLengthBound_of hk hz hl) hkun hler
    (openLinearIsDirection_of hF hU) (openExistsPiecesWithTangents_of hE hB) trivialH0_proved
    (openPareschi18Explicit_of_split hp)

/-- `(L · C₁) = χ(𝒪_{C₁ ∩ C₂})` on the curve `C₁`, closed over the setting. -/
def OpenCurveCut : Prop := OnEverySetting fun X _ _ L _ _ => ∀ hd, Koszul.CurveCut L hd

/-- **`OpenZeroDimLength` is proved.** -/
theorem openZeroDimLength : OpenZeroDimLength := fun _ _ _ _ _ _ _ _ _ _ _ => ZeroDim.zeroDimLength_of

/-- **`OpenLocalLengthOne` is proved.** -/
theorem openLocalLengthOne : OpenLocalLengthOne :=
  fun _ _ _ _ L _ _ _ _ _ _ => LocalLength.localLengthOne_of L

/-- `OpenKoszulIdentity` from the cut on the curve. -/
theorem openKoszulIdentity_of (h : OpenCurveCut) : OpenKoszulIdentity :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS hd =>
    Koszul.koszulIdentity_of L hd (h X hdim L hamp n hn hh0 hNS hd)

/-- The theorem conditional on 9 open points, `TwistFamily` among them. -/
theorem mainTheorem_of_openPoints_twist (hc : OpenTwistFamily) (hcut : OpenCurveCut)
    (hkun : OpenKLChiProduct) (hler : OpenKLChiKernelLe) (hF : Sard.ZeroSchemeClosedFibre)
    (hU : Sard.SameZeroSchemeUnit) (hE : Sard.H0EpsUpperBound) (hB : OpenPiecesWithTangentBounds)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_koszul hc (openKoszulIdentity_of hcut) openZeroDimLength
    openLocalLengthOne hkun hler hF hU hE hB hp

/-- `TwistFamily` from the general stalk statement. -/
theorem openTwistFamily_of (h : CanSeq.TwistFam.StalkTwistRelation) : OpenTwistFamily :=
  fun X _ _ hdim L _ _ _ _ _ _ => CanSeq.TwistFam.twistFamily_of_stalkTwistRelation X hdim L h

/-- The theorem conditional on 9 open points, the zero-scheme facts among them. -/
theorem mainTheorem_of_openPoints_zeroScheme (hst : CanSeq.TwistFam.StalkTwistRelation)
    (hcut : OpenCurveCut) (hkun : OpenKLChiProduct) (hler : OpenKLChiKernelLe)
    (hF : Sard.ZeroSchemeClosedFibre) (hU : Sard.SameZeroSchemeUnit) (hE : Sard.H0EpsUpperBound)
    (hB : OpenPiecesWithTangentBounds) (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_twist (openTwistFamily_of hst) hcut hkun hler hF hU hE hB hp

/-- The universal curve's base change along `dualPt c u` is `V(t + εu)`, closed over the
setting. -/
def OpenUniversalCurveBaseChange : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.UniversalCurveBaseChange X L n

/-- Brill–Noether pieces over the universal curve, closed over the setting. -/
def OpenPiecesUniversal : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ExistsPiecesUniversal X L n

/-- `OpenPiecesWithTangentBounds` from the universal curve. -/
theorem openPiecesWithTangentBounds_of (hU : OpenUniversalCurveBaseChange)
    (hP : OpenPiecesUniversal) : OpenPiecesWithTangentBounds :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.existsPiecesWithTangentBounds_of_universal (hU X hdim L hamp n hn hh0 hNS)
      (hP X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on 8 open points, `CurveCut` among them. -/
theorem mainTheorem_of_openPoints_curveCut (hst : CanSeq.TwistFam.StalkTwistRelation)
    (hcut : OpenCurveCut) (hkun : OpenKLChiProduct) (hler : OpenKLChiKernelLe)
    (hE : Sard.EpsSequence) (hU : OpenUniversalCurveBaseChange) (hP : OpenPiecesUniversal)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_zeroScheme hst hcut hkun hler Sard.zeroSchemeClosedFibre
    Sard.sameZeroSchemeUnit (Sard.h0EpsUpperBound_of hE) (openPiecesWithTangentBounds_of hU hP) hp

/-- **`OpenCurveCut` is proved.** -/
theorem openCurveCut : OpenCurveCut := fun X _ _ hdim L _ _ _ _ _ _ hd =>
  CurveCutProof.curveCut_of (by exact_mod_cast hdim) L hd

/-- The theorem conditional on 7 open points, `StalkTwistRelation` among them. -/
theorem mainTheorem_of_openPoints_stalk (hst : CanSeq.TwistFam.StalkTwistRelation)
    (hkun : OpenKLChiProduct) (hler : OpenKLChiKernelLe)
    (hE : Sard.EpsSequence) (hU : OpenUniversalCurveBaseChange) (hP : OpenPiecesUniversal)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_curveCut hst openCurveCut hkun hler hE hU hP hp

/-- **`OpenTwistFamily` is proved**: the canonical sequence holds on every abelian surface. -/
theorem openTwistFamily : OpenTwistFamily := openTwistFamily_of CanSeq.TwistFam.stalkTwistRelation

/-- The theorem conditional on 6 open points, `ChiProduct` among them. -/
theorem mainTheorem_of_openPoints_chiProduct (hkun : OpenKLChiProduct) (hler : OpenKLChiKernelLe)
    (hE : Sard.EpsSequence) (hU : OpenUniversalCurveBaseChange) (hP : OpenPiecesUniversal)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_stalk CanSeq.TwistFam.stalkTwistRelation hkun hler hE hU hP hp

/-- The Leray pieces, closed over the setting. -/
def OpenKLProductVanish : Prop := OnEverySetting fun X _ _ L _ _ => KL.ProductVanish X L
def OpenKLProductRTwo : Prop := OnEverySetting fun X _ _ L _ _ => KL.ProductRTwo X L
def OpenKLMumfordVanish : Prop := OnEverySetting fun X _ _ L _ _ => KL.MumfordVanish X L
def OpenKLMumfordRTwoCoherent : Prop :=
  OnEverySetting fun X _ _ L _ _ => KL.MumfordRTwoCoherent X L
def OpenKLMumfordRTwoSuppDim : Prop := OnEverySetting fun X _ _ L _ _ => KL.MumfordRTwoSuppDim X L
def OpenKLMumfordRTwoH0Le : Prop := OnEverySetting fun X _ _ L _ _ => KL.MumfordRTwoH0Le X L

theorem openKLChiProduct_of_leray (hL : KL.LerayOneRow) (hv : OpenKLProductVanish)
    (hr : OpenKLProductRTwo) : OpenKLChiProduct := fun X _ _ hdim L _ hamp n hn hh0 hNS =>
  KL.chiProduct_of_leray X L hdim hamp hL (hv X hdim L hamp n hn hh0 hNS)
    (hr X hdim L hamp n hn hh0 hNS)

theorem openKLChiKernelLe_of_leray (hL : KL.LerayOneRow) (hv : OpenKLMumfordVanish)
    (hc : OpenKLMumfordRTwoCoherent) (hs : OpenKLMumfordRTwoSuppDim) (h0 : OpenKLMumfordRTwoH0Le) :
    OpenKLChiKernelLe := fun X _ _ hdim L _ hamp n hn hh0 hNS =>
  KL.chiKernelLe_of_leray X L hL (hv X hdim L hamp n hn hh0 hNS) (hc X hdim L hamp n hn hh0 hNS)
    (hs X hdim L hamp n hn hh0 hNS) (h0 X hdim L hamp n hn hh0 hNS)

/-- **`OpenKLOrderChiLower` from Leray along `pr₁`.** -/
theorem openKLOrderChiLower_of_leray (hL : KL.LerayOneRow) (hpv : OpenKLProductVanish)
    (hpr : OpenKLProductRTwo) (hv : OpenKLMumfordVanish) (hc : OpenKLMumfordRTwoCoherent)
    (hs : OpenKLMumfordRTwoSuppDim) (h0 : OpenKLMumfordRTwoH0Le) : OpenKLOrderChiLower :=
  openKLOrderChiLower_of_kunneth_le (openKLChiProduct_of_leray hL hpv hpr)
    (openKLChiKernelLe_of_leray hL hv hc hs h0)

/-- `MumfordRTwoCoherent` is proved in every setting (Stacks 02O5). -/
theorem openKLMumfordRTwoCoherent : OpenKLMumfordRTwoCoherent :=
  fun X _ _ _ L _ _ _ _ _ _ => KL.mumfordRTwoCoherent X L

def OpenKLProductSndVanish : Prop := OnEverySetting fun X _ _ L _ _ => KL.ProductSndVanish X L
def OpenKLProductSndPush : Prop := OnEverySetting fun X _ _ L _ _ => KL.ProductSndPush X L

theorem openKLChiProduct_of_snd (hv : OpenKLProductSndVanish) (hp : OpenKLProductSndPush) :
    OpenKLChiProduct := fun X _ _ hdim L _ hamp n hn hh0 hNS =>
  KL.chiProduct_of_snd X L hdim hamp (hv X hdim L hamp n hn hh0 hNS)
    (hp X hdim L hamp n hn hh0 hNS)

theorem openKLChiKernelLe_of_edge (he : KL.LerayEdgeLinear) (hv : OpenKLMumfordVanish)
    (hs : OpenKLMumfordRTwoSuppDim) (h0 : OpenKLMumfordRTwoH0Le) :
    OpenKLChiKernelLe := fun X _ _ hdim L _ hamp n hn hh0 hNS =>
  KL.chiKernelLe_of_edge X L he (hv X hdim L hamp n hn hh0 hNS)
    (hs X hdim L hamp n hn hh0 hNS) (h0 X hdim L hamp n hn hh0 hNS)

/-- **`OpenKLOrderChiLower` from five pieces**: Leray along `pr₂` (proved) for `ChiProduct`,
the `ℂ`-linear edge map along `pr₁` for `ChiKernelLe`, coherence of `R² pr₁_* M` proved. -/
theorem openKLOrderChiLower_of_edge (he : KL.LerayEdgeLinear) (hpv : OpenKLProductSndVanish)
    (hpp : OpenKLProductSndPush) (hv : OpenKLMumfordVanish) (hs : OpenKLMumfordRTwoSuppDim)
    (h0 : OpenKLMumfordRTwoH0Le) : OpenKLOrderChiLower :=
  openKLOrderChiLower_of_kunneth_le (openKLChiProduct_of_snd hpv hpp)
    (openKLChiKernelLe_of_edge he hv hs h0)

/-- **`OpenKLChiProduct` is proved.** -/
theorem openKLChiProduct : OpenKLChiProduct := fun X _ _ hdim L _ hamp _ _ _ _ =>
  KL.chiProduct_holds X L hdim hamp

/-- **`OpenKLOrderChiLower` from `ChiKernelLe` alone.** -/
theorem openKLOrderChiLower_of_chiKernelLe (h : OpenKLChiKernelLe) : OpenKLOrderChiLower :=
  openKLOrderChiLower_of_kunneth_le openKLChiProduct h

/-- **`OpenKLOrderChiLower` from the four `pr₁` pieces.** -/
theorem openKLOrderChiLower_of_edge' (he : KL.LerayEdgeLinear) (hv : OpenKLMumfordVanish)
    (hs : OpenKLMumfordRTwoSuppDim) (h0 : OpenKLMumfordRTwoH0Le) : OpenKLOrderChiLower :=
  openKLOrderChiLower_of_chiKernelLe (openKLChiKernelLe_of_edge he hv hs h0)

/-- The round-4 route with coherence discharged. -/
theorem openKLOrderChiLower_of_leray' (hL : KL.LerayOneRow) (hpv : OpenKLProductVanish)
    (hpr : OpenKLProductRTwo) (hv : OpenKLMumfordVanish) (hs : OpenKLMumfordRTwoSuppDim)
    (h0 : OpenKLMumfordRTwoH0Le) : OpenKLOrderChiLower :=
  openKLOrderChiLower_of_leray hL hpv hpr hv openKLMumfordRTwoCoherent hs h0

/-- The theorem conditional on 5 open points, the universal curve's base change among them. -/
theorem mainTheorem_of_openPoints_univ (hler : OpenKLChiKernelLe)
    (hE : Sard.EpsSequence) (hU : OpenUniversalCurveBaseChange) (hP : OpenPiecesUniversal)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_chiProduct openKLChiProduct hler hE hU hP hp

/-- **`OpenKLChiKernelLe` from the three Mumford pieces.** -/
theorem openKLChiKernelLe_of_mumford (hv : OpenKLMumfordVanish)
    (hs : OpenKLMumfordRTwoSuppDim) (h0 : OpenKLMumfordRTwoH0Le) : OpenKLChiKernelLe :=
  openKLChiKernelLe_of_edge KL.lerayEdgeLinear hv hs h0

/-- **`OpenKLOrderChiLower` from the three Mumford pieces.** -/
theorem openKLOrderChiLower_of_mumford_pieces (hv : OpenKLMumfordVanish)
    (hs : OpenKLMumfordRTwoSuppDim) (h0 : OpenKLMumfordRTwoH0Le) : OpenKLOrderChiLower :=
  openKLOrderChiLower_of_edge' KL.lerayEdgeLinear hv hs h0

/-- Global vanishing on `X × X` outside degree 2, closed over the setting. -/
def OpenKLGlobalVanishM : Prop := OnEverySetting fun X _ _ L _ _ => KL.GlobalVanishM X L

/-- Zero-dimensional support of every `Rᵠ pr₁_* M`, closed over the setting. -/
def OpenKLRqSuppFinite : Prop := OnEverySetting fun X _ _ L _ _ => KL.RqSuppFinite X L

/-- **`OpenKLChiKernelLe` from global vanishing, zero-dimensional support and length `≤ 1`.** -/
theorem openKLChiKernelLe_of_global (hg : OpenKLGlobalVanishM) (hs : OpenKLRqSuppFinite)
    (h0 : OpenKLMumfordRTwoH0Le) : OpenKLChiKernelLe :=
  openKLChiKernelLe_of_mumford
    (fun X _ _ hdim L _ hamp n hn hh0 hNS =>
      KL.mumfordVanish_of_global X L (hg X hdim L hamp n hn hh0 hNS) (hs X hdim L hamp n hn hh0 hNS))
    (fun X _ _ hdim L _ hamp n hn hh0 hNS =>
      KL.mumfordRTwoSuppDim_of_rqSuppFinite X L (hs X hdim L hamp n hn hh0 hNS))
    h0

/-- **`OpenKLGlobalVanishM` is proved**: `Hⁿ(X × X, M) = 0` for `n ≠ 2`. -/
theorem openKLGlobalVanishM : OpenKLGlobalVanishM := fun X _ _ hdim L _ hamp _ _ _ _ =>
  KLVanish.globalVanishM X L hdim hamp

/-- `MumfordBaseChange` (cohomology and base change along `pr₁`, vanishing form), over the
setting. -/
def OpenKLMumfordBaseChange : Prop :=
  OnEverySetting fun X _ _ L _ _ => KLVanish.MumfordBaseChange X L

/-- `K(L)` finite, over the setting. -/
def OpenKLFinite : Prop := OnEverySetting fun X _ _ L _ _ => KLVanish.KLFinite X L

/-- **`OpenKLRqSuppFinite` from base change along `pr₁` and `K(L)` finite.** -/
theorem openKLRqSuppFinite_of (hbc : OpenKLMumfordBaseChange) (hfin : OpenKLFinite) :
    OpenKLRqSuppFinite := fun X _ _ hdim L _ hamp n hn hh0 hNS q =>
  KLVanish.suppDim_of_rqSuppFinite L
    (KLVanish.rqSuppFinite L hdim hamp hNS (hbc X hdim L hamp n hn hh0 hNS) (hfin X hdim L hamp n hn hh0 hNS)) q

/-- **`OpenKLChiKernelLe` from base change along `pr₁`, `K(L)` finite and length `≤ 1`.** -/
theorem openKLChiKernelLe_of_bc (hbc : OpenKLMumfordBaseChange) (hfin : OpenKLFinite)
    (h0 : OpenKLMumfordRTwoH0Le) : OpenKLChiKernelLe :=
  openKLChiKernelLe_of_global openKLGlobalVanishM (openKLRqSuppFinite_of hbc hfin) h0

/-- **`OpenKLMumfordBaseChange` is proved**: cohomology and base change along `pr₁`. -/
theorem openKLMumfordBaseChange : OpenKLMumfordBaseChange := by
  intro X _ _ _ L _ _ _ _ _ _
  exact KLBaseChange.mumfordBaseChange L

/-- **`OpenKLChiKernelLe` from `K(L)` finite and the length bound.** -/
theorem openKLChiKernelLe_of_finite (hfin : OpenKLFinite) (h0 : OpenKLMumfordRTwoH0Le) :
    OpenKLChiKernelLe :=
  openKLChiKernelLe_of_bc openKLMumfordBaseChange hfin h0

/-- The stalks of `R² pr₁_* M` are killed by the maximal ideal (`K(L)` reduced), over the
setting. -/
def OpenKLStalkReduced : Prop :=
  OnEverySetting fun X _ _ L _ _ => KL.MumfordRTwoStalkReduced X L

/-- **The length bound from `K(L)` finite and reduced.** -/
theorem openKLMumfordRTwoH0Le_of (hfin : OpenKLFinite) (hred : OpenKLStalkReduced) :
    OpenKLMumfordRTwoH0Le := fun X _ _ hdim L _ hamp n hn hh0 hNS => by
  have hs : KL.MumfordRTwoSuppDim X L :=
    openKLRqSuppFinite_of openKLMumfordBaseChange hfin X hdim L hamp n hn hh0 hNS 2
  exact KL.mumfordRTwoH0Le_of_reduced X L hdim hamp hs
    (KLBaseChange.mumfordRTwoSuppSub L hdim hamp hNS hs) (hred X hdim L hamp n hn hh0 hNS)

/-- **`OpenKLChiKernelLe` from `K(L)` finite and reduced.** -/
theorem openKLChiKernelLe_of_reduced (hfin : OpenKLFinite) (hred : OpenKLStalkReduced) :
    OpenKLChiKernelLe :=
  openKLChiKernelLe_of_finite hfin (openKLMumfordRTwoH0Le_of hfin hred)

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof in
/-- **The geometric half of the curve case**: an infinite `K(L)` that is not every `ℂ`-point
yields a class `c = [𝒪(D)]` with `(L · c) ≠ 0` and `c² = 0`: the closure of `K(L)` has a
one-dimensional component, a curve `D` through `0` with `D + D = D`, so `D ∩ (D + y) = ∅` for
`y ∉ D` and `D² = D·(D + y) = 0` (`t_y^* D - D ∈ Pic⁰`), while `(L · D) > 0`. Open. -/
def OpenKLIsotropicCurve : Prop :=
  OnEverySetting fun X _ _ L _ _ => (KL.kernelSet X L).Infinite → KL.kernelSet X L ≠ Set.univ →
    ∀ hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞),
    ∃ c : Stacks.Picard.ofScheme X.left,
      β X hdim.le (cls L) c ≠ 0 ∧ β X hdim.le c c = 0

/-- **The curve case of `K(L)` finite** (route via the Néron–Severi hypothesis): an infinite `K(L)`
that is not every `ℂ`-point is impossible. Its closure has a one-dimensional component, a curve `D`
through `0` with `D + D = D`; then `D ∩ (D + y) = ∅` for `y ∉ D`, so `D² = D·(D + y) = 0`, while
`[D] = m[L]` mod `Pic⁰` with `m ≥ 1` gives `D² = m² L² > 0`. Open. -/
def OpenKLCurveCase : Prop :=
  OnEverySetting fun X _ _ L _ _ => (KL.kernelSet X L).Infinite → KL.kernelSet X L ≠ Set.univ → False

/-- **`OpenKLFinite` from the descent half of the seesaw and the curve case.** If `K(L)` is every
`ℂ`-point, `L` is homogeneous, which `(c)` at `Y = X` forbids. -/
theorem openKLFinite_of (hs : KL.SeesawDescends) (hc : OpenKLCurveCase) : OpenKLFinite := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS
  by_contra hinf
  by_cases hu : KL.kernelSet X L = Set.univ
  · exact KL.not_isHomogeneous_of_descends X L hs hdim hamp fun a =>
      (show a ∈ KL.kernelSet X L from hu ▸ Set.mem_univ a)
  · exact hc X hdim L hamp n hn hh0 hNS hinf hu

/-- **`OpenKLCurveCase` from its geometric half**, by the Néron–Severi step. -/
theorem openKLCurveCase_of (h : OpenKLIsotropicCurve) : OpenKLCurveCase := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS hinf hu
  obtain ⟨c, hc, hcc⟩ := h X hdim L hamp n hn hh0 hNS hinf hu hdim
  have := KLVanish.selfIntersection_pos_of_ns hdim L hamp hNS c hc
  omega

/-- **`OpenKLFinite` from the descent half of the seesaw and the geometric curve case.** -/
theorem openKLFinite_of_isotropic (hs : KL.SeesawDescends) (h : OpenKLIsotropicCurve) :
    OpenKLFinite :=
  openKLFinite_of hs (openKLCurveCase_of h)

/-- `KL.KLClosed` in setting form, the shape of `KLBaseChange.klClosed L hdim hamp hNS`
(`Z = supp R²pr₁_* M`). -/
def OpenKLClosed : Prop :=
  OnEverySetting fun X _ _ L _ _ => KL.KLClosed X L

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof in
/-- **An irreducible curve of `K(L)` is isotropic** (named, true; the geometric core of
`OpenKLIsotropicCurve`): for `K(L)` not every point, an irreducible closed `C ⊊ X` with infinitely many `ℂ`-points, all in
`K(L)`, yields `c` with `(L · c) ≠ 0` and `c² = 0`. Mathematics: `C` is a curve (dimension `2`,
`C ≠ X`, `C` infinite); translating so `0 ∈ C`, the subgroup `K(L)` gives `C + C = C` on closed
points; the class `c = [𝒪(C)]` exists by Stacks' `picardEquivWeilDivisorClassGroupOfForall…`
(`Pic ≅ Cl` on factorial local rings; regular local rings are factorial, Stacks
`RingTheory/RegularLocalRing/UniqueFactorization`); for `y ∉ C`, `C ∩ (C + y) = ∅` so
`c² = c · t_y^* c = 0` (`t_y^* c - c ∈ Pic⁰`, `β_picZero`), and `(L · c) = deg L|_C > 0`. -/
def OpenKLCurveIsotropic : Prop :=
  OnEverySetting fun X _ _ L _ _ => KL.kernelSet X L ≠ Set.univ → ∀ C : Set X.left, IsClosed C → IsIrreducible C →
    C ≠ Set.univ → {a | KLVanish.pointOf X a ∈ C}.Infinite →
    (∀ a, KLVanish.pointOf X a ∈ C → a ∈ KL.kernelSet X L) →
    ∀ hdim : topologicalKrullDim X.left = ((2 : ℕ) : WithBot ℕ∞),
    ∃ c : Stacks.Picard.ofScheme X.left,
      β X hdim.le (cls L) c ≠ 0 ∧ β X hdim.le c c = 0

/-- **`OpenKLIsotropicCurve` from the closedness of `K(L)` and the curve core**: the closed set
`Z` cutting out `K(L)` contains infinitely many closed points, so one of its finitely many
irreducible components `C` does (`exists_isIrreducible_inter_infinite`); `C ≠ X` because some
`ℂ`-point is not in `K(L)`. -/
theorem openKLIsotropicCurve_of (hcl : OpenKLClosed) (hcur : OpenKLCurveIsotropic) :
    OpenKLIsotropicCurve := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS hinf hu
  obtain ⟨Z, hZ, hZK⟩ := hcl X hdim L hamp n hn hh0 hNS
  have hinj := KL.pointOf_injective X
  have hS : (KLVanish.pointOf X '' KL.kernelSet X L).Infinite := hinf.image hinj.injOn
  have hSZ : KLVanish.pointOf X '' KL.kernelSet X L ⊆ Z := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hZK a).1 ha
  obtain ⟨C, hCZ, hCc, hCi, hCS⟩ := KL.exists_isIrreducible_inter_infinite hZ hS hSZ
  refine hcur X hdim L hamp n hn hh0 hNS hu C hCc hCi ?_ ?_ ?_
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ KL.kernelSet X L := by
      by_contra h
      push_neg at h
      exact hu (Set.eq_univ_of_forall h)
    intro hC
    exact ha ((hZK a).2 (hCZ (hC ▸ Set.mem_univ _)))
  · intro hfin
    apply hCS
    refine (hfin.image (KLVanish.pointOf X)).subset ?_
    rintro _ ⟨hxC, a, -, rfl⟩
    exact ⟨a, hxC, rfl⟩
  · intro a ha
    exact (hZK a).2 (hCZ ha)

/-- **`OpenKLFinite` from the seesaw descent, the closedness of `K(L)` and the curve core.** -/
theorem openKLFinite_of_closed (hs : KL.SeesawDescends) (hcl : OpenKLClosed)
    (hcur : OpenKLCurveIsotropic) : OpenKLFinite :=
  openKLFinite_of_isotropic hs (openKLIsotropicCurve_of hcl hcur)

open ExceptionalCurveContraction DegDiv LengthBoundProof BasePointsClosedProof

/-- **`OpenKLCurveIsotropic` from four named pieces.** `c = [𝒪(C)]`; for `a ∉ K(L)` the translate
`t_a^{-1} C` misses `C` (`disjoint_translate`), so `β(c, t_a^* c) = 0`; `t_a^* c - c ∈ Pic⁰` and
`c ∈ ℤ[L] + Pic⁰` give `β(c, t_a^* c - c) = 0`, so `c² = 0`; and `(L · c) > 0`. -/
theorem openKLCurveIsotropic_of (hcar : KL.CurveSection) (htr : KL.TranslateSection)
    (hsq : KL.TranslateSubPicZero) (hdisj : KL.DisjointSectionsZero) :
    OpenKLCurveIsotropic := by
  intro X _ _ hdim L _ hamp n hn hh0 hNS hu C hCc hCi hCne hCinf hCK hdim'
  have hCi' : C.Infinite := fun hf => hCinf (hf.preimage (KL.pointOf_injective X).injOn)
  obtain ⟨P, _, s, hs, hsC⟩ := hcar X hdim' C hCc hCi hCne hCi'
  obtain ⟨a, ha⟩ : ∃ a, a ∉ KL.kernelSet X L := by
    by_contra h
    push_neg at h
    exact hu (Set.eq_univ_of_forall h)
  obtain ⟨P', _, s', hs', hcls, hsupp⟩ := htr X P s hs a
  have h0 : β X hdim'.le (cls P) (cls P') = 0 :=
    hdisj X hdim' P P' s s' hs hs' (by
      rw [hsupp, hsC]
      exact KL.disjoint_translate L C hCc hCK a ha)
  have hp : cls P' - cls P ∈ Faltings.picZero ℂ X := hcls ▸ hsq X (cls P) a
  obtain ⟨m, hm⟩ := hNS (cls P)
  have hLp : β X hdim'.le (cls L) (cls P' - cls P) = 0 := KLVanish.β_cls_picZero hdim' L hamp hNS hp
  have hqp : β X hdim'.le (cls P - m • cls L) (cls P' - cls P) = 0 :=
    β_picZero_picZero hdim'.le (hasCube X) hdim' hm hp
  rw [β_sub_left, β_zsmul_left, hLp, mul_zero, sub_zero, β_sub_right, h0] at hqp
  refine ⟨cls P, ?_, ?_⟩
  · exact (KL.β_cls_pos_of_section hdim' L hamp P s hs (by rw [hsC]; exact hCi.nonempty)).ne'
  · linarith

/-- **`OpenKLFinite` from the seesaw descent, `K(L)` closed and the four curve pieces.** -/
theorem openKLFinite_of_pieces (hs : KL.SeesawDescends) (hcl : OpenKLClosed)
    (hcar : KL.CurveSection) (htr : KL.TranslateSection) (hsq : KL.TranslateSubPicZero)
    (hdisj : KL.DisjointSectionsZero) : OpenKLFinite :=
  openKLFinite_of_closed hs hcl (openKLCurveIsotropic_of hcar htr hsq hdisj)

/-- **`OpenKLFinite` from the local seesaw and the curve case.** -/
theorem openKLFinite_of_seesawOpen (hso : KL.SeesawOpen) (hcur : OpenKLIsotropicCurve) :
    OpenKLFinite :=
  openKLFinite_of_isotropic (KL.seesawDescends_of_yy (KL.seesawYY_of_open hso)) hcur

/-- **`OpenKLCurveIsotropic` from `CurvePrimeDivisor` alone.** -/
theorem openKLCurveIsotropic_of_prime (h : KL.CurvePrimeDivisor) : OpenKLCurveIsotropic :=
  openKLCurveIsotropic_of (KL.curveSection_of h) KL.translateSection KL.translateSubPicZero
    KL.disjointSectionsZero

/-- **`OpenKLCurveIsotropic`, proved.** -/
theorem openKLCurveIsotropic : OpenKLCurveIsotropic :=
  openKLCurveIsotropic_of_prime KL.curvePrimeDivisor

/-- **`OpenKLClosed` is proved**: `K(L)` is the set of `ℂ`-points of `supp R² pr₁_* M`. -/
theorem openKLClosed : OpenKLClosed := fun X _ _ hdim L _ hamp _ _ _ hNS =>
  KLBaseChange.klClosed L hdim hamp hNS

/-- **`K(L)` finite from the seesaw's local half.** -/
theorem openKLFinite_of_seesaw (hso : KL.SeesawOpen) : OpenKLFinite :=
  openKLFinite_of_seesawOpen hso (openKLIsotropicCurve_of openKLClosed openKLCurveIsotropic)

/-- **`OpenKLChiKernelLe` from the seesaw's local half and `K(L)` reduced.** -/
theorem openKLChiKernelLe_of_seesaw (hso : KL.SeesawOpen) (hred : OpenKLStalkReduced) :
    OpenKLChiKernelLe :=
  openKLChiKernelLe_of_reduced (openKLFinite_of_seesaw hso) hred

/-- **`OpenUniversalCurveBaseChange` is proved.** -/
theorem openUniversalCurveBaseChange : OpenUniversalCurveBaseChange :=
  fun _ _ _ _ _ _ _ _ _ _ _ => Sard.universalCurveBaseChange

/-- Brill–Noether strata with families of line bundles, closed over the setting. -/
def OpenBNStratumFamily : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ExistsBNStratumFamily X L n

/-- `OpenPiecesUniversal` from the strata and Grauert over `ℂ[ε]`. -/
theorem openPiecesUniversal_of (hG : Sard.GrauertDualNumbers) (hS : OpenBNStratumFamily) :
    OpenPiecesUniversal :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.existsPiecesUniversal_of hG (hS X hdim L hamp n hn hh0 hNS)

/-- The theorem conditional on 4 open points, Grauert over `ℂ[ε]` and the strata among them. -/
theorem mainTheorem_of_openPoints_grauert (hler : OpenKLChiKernelLe) (hG : Sard.GrauertDualNumbers)
    (hS : OpenBNStratumFamily) (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_univ hler Sard.epsSequence openUniversalCurveBaseChange
    (openPiecesUniversal_of hG hS) hp

/-- The Brill–Noether strata with Poincaré families, closed over the setting. -/
def OpenBNStratumPoincare : Prop :=
  OnEverySetting fun X _ _ L _ n => Sard.ExistsBNStratumPoincare X L n

/-- **`OpenBNStratumFamily` from the strata with Poincaré families** (the covering clause is
proved). -/
theorem openBNStratumFamily_of (h : OpenBNStratumPoincare) : OpenBNStratumFamily :=
  fun X _ _ hdim L _ hamp n hn hh0 hNS =>
    Sard.existsBNStratumFamily_of (h X hdim L hamp n hn hh0 hNS)

/-- The theorem through the extension of sections over `ℂ[ε]` in place of the two-term complex. -/
theorem mainTheorem_of_openPoints_sectionsExtend (hler : OpenKLChiKernelLe)
    (hE : Sard.SectionsExtendDualNumbers) (hS : OpenBNStratumPoincare)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_grauert hler (Sard.grauertDualNumbers_of hE)
    (openBNStratumFamily_of hS) hp

/-- The theorem conditional on 4 open points, the two-term complex among them. -/
theorem mainTheorem_of_openPoints_twoTerm (hler : OpenKLChiKernelLe) (hC : Sard.H0TwoTermComplex)
    (hS : OpenBNStratumPoincare) (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_grauert hler (Sard.grauertDualNumbers_of_twoTerm hC)
    (openBNStratumFamily_of hS) hp

/-- **`Sard.H0TwoTermComplex` is proved.** -/
theorem h0TwoTermComplex : Sard.H0TwoTermComplex :=
  Sard.h0TwoTermComplex_of Sard.h0BaseChangeComplex

/-- The theorem conditional on 3 open points, `ChiKernelLe` among them. -/
theorem mainTheorem_of_openPoints_chiKernel (hler : OpenKLChiKernelLe) (hS : OpenBNStratumPoincare)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_twoTerm hler h0TwoTermComplex hS hp

/-- **The seesaw's local half is proved.** -/
theorem seesawOpen : KL.SeesawOpen := KLSeesaw.seesawOpen

/-- **`K(L)` is finite.** -/
theorem openKLFinite : OpenKLFinite := openKLFinite_of_seesaw seesawOpen

/-- **`OpenKLChiKernelLe` from `K(L)` reduced alone.** -/
theorem openKLChiKernelLe_of_stalkReduced (hred : OpenKLStalkReduced) : OpenKLChiKernelLe :=
  openKLChiKernelLe_of_seesaw seesawOpen hred

/-- **The thesis's theorem, conditional on the 3 open points left.** -/
theorem mainTheorem_of_openPoints (hred : OpenKLStalkReduced) (hS : OpenBNStratumPoincare)
    (hp : OpenPareschi18Split) : MainTheorem :=
  mainTheorem_of_openPoints_chiKernel (openKLChiKernelLe_of_stalkReduced hred) hS hp

end AbelianPetri
