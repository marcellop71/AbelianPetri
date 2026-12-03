# Content addresses (CA)

[CA](https://github.com/proofinity-it/CA) gives every Lean 4 declaration an
address computed from what it states rather than from its name, file or
repository: the statement id `stmt` hashes the elaborated statement, with every
constant it mentions addressed the same way (id scheme 1,
[spec](https://github.com/proofinity-it/CA/blob/main/docs/spec.md)). A rename, a
move to another file or another repository, or a new proof leaves it unchanged;
two projects that state the same proposition reach the same address without
coordinating.

## What this project publishes

`Registry.lean` marks declarations, and `lake build` writes
[`registry/`](../registry/):

| file | content |
|---|---|
| `declarations.json` | per declaration: `stmt`, `ref`, name, status, dependencies; for a conditional theorem, the open points it depends on (`status_deps`) |
| `statements.json` | each statement as a unit from which anyone recomputes `stmt` without Lean |
| `meta.json` | counts by status, toolchain, id scheme |

| status | declarations |
|---|---|
| open | 3 named statements: `OpenDualPointOfNonReduced`, `OpenPetriClosedOnStratum`, `OpenPareschi18Vanishing` (`KLReduced.lean`); earlier reductions (`Sard.GrauertDualNumbers`, `OpenBNStratumFamily`, `OpenPiecesUniversal`, `OpenPiecesWithTangentBounds`, `Sard.H0EpsUpperBound`, `OpenTwistFamily`, `OpenKoszulIdentity`, `OpenBaseLengthBound`, `OpenLinearIsDirection`, `OpenExistsPiecesWithTangents`, `OpenPareschi18Explicit`, `OpenKLOrderChiLower`, `OpenPareschi18NormalSpan`, `OpenKLTranslations`, `OpenCokernelPairing`, `OpenExistsBNPieces`, `OpenBaseLocus`, `OpenCokernelClassInv`, …) stay published; `Sard.DegreeBound`, `OpenLineBundleH0`, `Sard.ExistsSmoothPiece`, `OpenChiEndFormula`, `OpenBogomolovSemistable`, `OpenFlatInTrivial`, `OpenDegreeDivisible`, `OpenLMStability`, `OpenExtensionStable` ; `OpenBasePointsClosed`, `Sard.TrivialH0`, `OpenZeroDimLength`, `OpenLocalLengthOne`, `Sard.ZeroSchemeClosedFibre`, `Sard.SameZeroSchemeUnit`, `OpenCurveCut` (hence `OpenBaseLengthBound`), `OpenTwistFamily` (the canonical sequence), `OpenKLChiProduct`, `Sard.EpsSequence`, `OpenUniversalCurveBaseChange`, `Sard.H0TwoTermComplex` (hence `Sard.GrauertDualNumbers`) are proved |
| conditional | `mainTheorem_of_openPoints`: the theorem, with the 3 open points as `status_deps` |
| proved | the reductions proved so far (`adjunction_of`, `lmConstruction_of`, `monoEndIsIso`, …), each an implication from its hypotheses |
| definition | `MainTheorem` |

## Why it matters here

- **What the theorem rests on is data, not prose.** The registry records the
  main theorem as conditional on exactly 3 statement ids (`OpenLMGeneration`,
  `OpenChiStructureZero`, `OpenH1StructureTwo`, `OpenImageOnCurve` and `OpenHomCount` are now
  *proved*). When one of them is
  proved, here or in another project, the status follows from the ids alone.
- **A proof elsewhere counts.** A theorem in any project whose statement has the
  same address as an open point proves it; its name and file do not matter. The
  address depends on the definitions the statement uses, down to Mathlib and
  Stacks, so the other project must state it over the same definitions.
- **Citing by content.** A statement id names one proposition exactly; a name
  and a commit name a place where it was written.
- **Checking without trust.** `declarations.json` comes out identical when
  anyone rebuilds the project, and each unit in `statements.json` re-hashes to
  its id without Lean (`CA.Registry.checkStatementsFile`, or CA's independent
  Python checker).

## Using it

- Look a statement up across registries: `ca lookup <stmt>`, or `#ca_lookup`
  inside Lean, with the registries listed in `sources.json`
  ([usage](https://github.com/proofinity-it/CA/blob/main/docs/usage.md)).
- Pack the project as a node file (one SQLite file) and check it:
  `ca pack`, `ca check`
  ([cli](https://github.com/proofinity-it/CA/blob/main/docs/cli.md)).
