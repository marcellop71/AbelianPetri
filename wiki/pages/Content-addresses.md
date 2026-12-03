# Content addresses

[CA](https://github.com/proofinity-it/CA) gives every Lean 4 declaration an address computed from
what it states rather than from its name, file or repository: the statement id hashes the
elaborated statement, with every constant it mentions addressed the same way. A rename, a move or
a new proof leaves it unchanged; two projects stating the same proposition reach the same address
without coordinating.

`lake build` writes the project's registry to `registry/`: for each published declaration its
statement id, its statement as a unit anyone can re-hash without Lean, and its status. The
theorem, `mainTheorem_of_openPoints`, is recorded as **conditional** on the named statements left (3 at present),
each closed over the setting as an **open point**. When one of them is proved, here or in another
project stating it over the same definitions, the status follows from the ids alone.

{CATABLE}
