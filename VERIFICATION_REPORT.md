# Verification report

The source identifier is `8e4b5a35655caf3478f509a62163bfb281895b83a512996b03a586686343adae`. It covers the executable-token inventory in `verification/lean-sources.json`. The file inventory is `verification/files.sha256`.

## Checks of this source package

Preparation on 9 December 2026 checked executable-token preservation for all 4,215 copied mathematical Lean files, including comparator definitions and proofs. It checked 14,630 import references against the included companion sources, public pinned sources and standard Lean module roots, with no missing nonstandard import. The public lockfile revisions agree across the root and bundled packages. Five local companion packages supply all companion dependencies.

The lightweight checks were repeated on 10 December 2026 against this unchanged mathematical snapshot. The lightweight verifier checks file inventory and hashes, the 34 statement signatures and matching Solution signatures, source token contracts, documentation links, and the exclusive placement of intentional placeholders in designated Challenge files. Shell scripts were checked for syntax. A content scan checked the payload for development annotations, private URLs and paths, credentials and excluded metadata. The final package contains no Git history, prebuilt artifacts or automation workflows.

The complete 4,216-file Lean inventory also preserves executable token streams, source line counts and all text outside comments under lexical comparison.

These lightweight checks establish source and packaging consistency. The clean-checkout compilation and compiled type/axiom checks are recorded below. The packaged Comparator and standalone export/kernel checks have not been rerun.

## Clean-checkout compilation

The tested release source commit is `be453feaeb5b237b9437c48a1c95a85b00e9a431`. On 10 December 2026, a fresh isolated clone compiled with Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Lake 5.0.0-src+eb6cafb, Python 3.12.14 and Linux x86_64. The toolchain and dependency pins are unchanged.

| Command | Result |
| --- | --- |
| `lake build` | Exit 0, 6,801 jobs. |
| `bash scripts/verify.sh` | Exit 0, including the ordinary library, five Solution modules, seven full Core type consumers, all 34 declaration probes and the transitive axiom whitelist. |

The initial clone contained no compiled artifacts for the paper or any bundled companion. All companion code came from `vendor/` in the uploaded source. The nine external public packages were fetched at their exact lockfile revisions. Available standard public build caches were reused through read-only mounts. Every owned and bundled module required by the build was compiled into this checkout's build directories. Temporary compiler IR/setup files used private memory-backed directories to stay within available disk space. Two compiler processes ran concurrently. The source tree remained tracked-file clean throughout compilation.

The checks used the documented build commands. All 34 queried declarations used only `propext`, `Classical.choice` and `Quot.sound`. `verification/Check.lean` compiled successfully. Compilation and these type/axiom checks complement the correspondence table, whose mathematical qualifications remain in force. This run did not execute Comparator, Lean4Lean or an independent export/kernel replay.

The report, compilation-status metadata, evidence index and additional logs are documentation changes after the tested source commit. Mathematical Lean sources, statement signatures, configurations, pins and historical logs and verdicts are unchanged. [Recorded results](verification/evidence/clean-build/results.json) [Default build log](verification/evidence/clean-build/ordinary.log.gz) [Solution build log](verification/evidence/clean-build/solutions-build.log.gz) [Compiled probes and axioms](verification/evidence/clean-build/axioms.log) [Check summary](verification/evidence/clean-build/checks.log) [Log provenance](verification/evidence/clean-build/provenance.json)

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

The mathematical sources, definitions, Challenge and Solution statements, and proof bodies retain their executable tokens under the documented comment cleanup. The five comparator configurations retain their byte content. Paths and local Lake dependency resolution have changed for distribution. The historical evidence therefore applies to the preserved mathematical formulations and proof source, with the original fixed toolchain and resolved dependency revisions. Compilation under the local package arrangement is established separately by the clean-checkout run above.

Evidence copies omit development revision identifiers and workspace paths, adapt path labels and omit obsolete input configuration hashes. `verification/evidence/provenance.json` gives original and copy SHA-256 values. Original raw evidence is preserved separately. [Evidence](verification/evidence/README.md) [Coverage and omissions](CORRESPONDENCE.md)
