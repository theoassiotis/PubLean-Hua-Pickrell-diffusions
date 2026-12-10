# Reproducing the checks

Use Python 3.11 or later and the exact Lean toolchain in `lean-toolchain`. Public dependency revisions are fixed in the lockfiles. The local companion sources are supplied under `vendor/`.

```sh
python3 verification/check.py
bash scripts/verify.sh
```

The Python command checks the complete payload inventory, file hashes, executable-token contracts, statement signatures, dependency pins, documentation links, and isolation of the 34 intentional Challenge proof placeholders. It performs no Lean build. The build script compiles the ordinary library and five Solution modules, consumes the seven Core formulations at their full types in `verification/Check.lean`, inventories all 34 exports, and checks their transitive axiom lists against `propext`, `Classical.choice` and `Quot.sound`. Evidence is saved under `.lake/release-verification/`.

```sh
HP_CLOUD_SANDBOX=1 bash scripts/verify-comparator.sh
```

The Comparator script invokes the pinned distribution's real `lake comparator` and Bubblewrap sandbox, serially for the five configurations in `comparators/config/`. The Cloud option supplies the `/run/user` mount parent required on the recorded Linux host. The process supervisor must permit Linux namespace creation. The configuration and target names preserve the existing comparator arrangement.

The default `HP_COMPARATOR_KERNELS=all` requests Lean default, Lean paranoid, Lean4Lean, Nanoda, Con-Leche and Con-Ron through `--paranoid`. These checkers must be present in the pinned distribution. `HP_COMPARATOR_KERNELS=default` selects the actual Comparator with Lean's default kernel. `HP_COMPARATOR_TIMEOUT` bounds each suite and defaults to 35 minutes. Suite names may be supplied as arguments. Every invocation records a log and exit status. A nonzero status remains a failed or incomplete check.

Challenges import the definitions needed to express the intended objects. Some imports also expose helper results or existing proofs, particularly in the matrix and angle interfaces. Solutions do not import their Challenge files. Comparator checks statement and definition agreement and the permitted axioms, then kernel acceptance of the exported proof closure. This executable evidence complements the mathematical correspondence table. [Historical results and current scope](VERIFICATION_REPORT.md)
