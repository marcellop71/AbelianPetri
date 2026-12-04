# Building

## Requirements

- [elan](https://github.com/leanprover/elan), which installs the Lean toolchain
  named in `lean-toolchain` (`leanprover/lean4:v4.35.0`).
- git, and about 16 GB of memory: importing MMP and Mordell takes about 12 GB.

Every dependency is pinned to a commit in `lakefile.toml`; the
[README](../README.md#dependencies) lists them.

## Build

    git clone https://github.com/marcellop71/AbelianPetri
    cd AbelianPetri
    lake exe cache get      # Mathlib's prebuilt .olean files
    lake build

`lake exe cache get` covers Mathlib only. The modules of Stacks, MMP and Mordell
that the project imports are compiled from source on the first build, which is
the long step (the whole build is about 35,600 jobs).

The build replays warnings from MMP, Stacks and Mordell (long lines, deprecations); they come
from those libraries and cannot be fixed here. The files of this repository build without
warnings, apart from Lake's note that a file importing Mathlib could use the module system. `lake build --log-level=error` hides
them all.

## Checking the result

    echo 'import AbelianPetri
    #print axioms AbelianPetri.mainTheorem_of_38' > Check.lean
    lake env lean Check.lean

The expected output lists only `propext`, `Classical.choice` and `Quot.sound`.
`grep -rn sorry AbelianPetri` finds nothing.

## The CA registry

`lake build` also builds `Registry.lean`, which writes `registry/` (CA's
`declarations.json`, `statements.json`, `meta.json`): the content address of each
published declaration and its status. The file is rewritten only when the content
changes; commit it with the code. See [ca.md](ca.md).

## Reusing an existing build

If Mathlib, Stacks, MMP and Mordell are already built at the same commits
elsewhere, `.lake/packages/<name>` may be a symbolic link to that checkout: Lake
accepts it when its `origin` remote and `HEAD` match `lake-manifest.json`, and
nothing upstream is rebuilt. The project imports a few Stacks modules that a
build of Stacks's default targets does not produce (the theorem of the cube,
`TorsionQuasicoherent.Quotient`, first-order deformations, Serre duality on curves,
coherent dévissage); `lake build` builds them on first use.
