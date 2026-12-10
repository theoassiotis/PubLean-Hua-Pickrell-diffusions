# Verification report

The source identifier is `8e4b5a35655caf3478f509a62163bfb281895b83a512996b03a586686343adae`. It covers the executable-token inventory in `verification/lean-sources.json`. The file inventory is `verification/files.sha256`.

## Checks of this source package

Preparation on 9 December 2026 checked executable-token preservation for all 4,215 copied mathematical Lean files, including comparator definitions and proofs. It checked 14,630 import references against the included companion sources, public pinned sources and standard Lean module roots, with no missing nonstandard import. The public lockfile revisions agree across the root and bundled packages. Five local companion packages supply all companion dependencies.

The lightweight checks were repeated on 10 December 2026 against this unchanged mathematical snapshot. The lightweight verifier checks file inventory and hashes, the 34 statement signatures and matching Solution signatures, source token contracts, documentation links, and the exclusive placement of intentional placeholders in designated Challenge files. Shell scripts were checked for syntax. A content scan checked the payload for development annotations, private URLs and paths, credentials and excluded metadata. The final package contains no Git history, prebuilt artifacts or automation workflows.

The complete 4,216-file Lean inventory also preserves executable token streams, source line counts and all text outside comments under lexical comparison.

These checks establish source and packaging consistency. A fresh clean build, packaged Comparator run, and standalone proof-export replay have not been performed for this source identifier. The packaged build entry points and `verification/Check.lean` have only the preparation checks described here.

## Historical mathematical verification

The retained outputs record an ordinary build of 6,809 jobs, 34 successful transitive axiom queries, and actual sandboxed Comparator runs on 6 December 2026. The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. All five successful suites were accepted by Lean default, Lean paranoid, Lean4Lean, Nanoda, Con-Leche and Con-Ron.

| Suite | Targets | Historical result | Time |
| --- | ---: | --- | ---: |
| Core | 7 | Pass, six kernels, exit 0 | 12m 34s |
| Appendix | 2 | Pass, six kernels, exit 0 | 9m 45s |
| Boundary | 14 | Pass, six kernels, exit 0 | 13m 48s |
| Multilevel | 6 | Pass, six kernels, exit 0 | 16m 00s |
| Matrix | 5 | Pass, six kernels, exit 0 | 13m 04s |

The original Boundary attempt exited 1 on an exact helper-constant mismatch. The three identical equilibrium definitions were moved into a shared module. An intermediate build exited 1 until their bodies were exposed through Lean's module system. The later build and Boundary Comparator rerun passed. The logs retain those unsuccessful outcomes. The Cloud launcher also initially needed permission for UID namespace mapping and a writable private mount parent for `/run/user`. The final launcher retains the real Bubblewrap sandbox. Its tiny smoke check and the subsequent successful paper checks are distinct records.

The mathematical sources, definitions, Challenge and Solution statements, and proof bodies retain their executable tokens under the documented comment cleanup. The five comparator configurations retain their byte content. Paths and local Lake dependency resolution have changed for distribution. The historical evidence therefore applies to the preserved mathematical formulations and proof source, with the original fixed toolchain and resolved dependency revisions. It does not certify compilation under the new local package arrangement.

Evidence copies omit development revision identifiers and workspace paths, adapt path labels and omit obsolete input configuration hashes. `verification/evidence/provenance.json` gives original and copy SHA-256 values. Original raw evidence is preserved separately. [Evidence](verification/evidence/README.md) [Coverage and omissions](CORRESPONDENCE.md)
