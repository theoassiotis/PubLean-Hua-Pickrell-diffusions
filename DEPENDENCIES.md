# Dependencies

Lean is fixed by `lean-toolchain` at `leanprover/lean4:v4.35.0`. Mathlib is fixed at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The root and each bundled package use the existing TOML configuration format.

The root lock selects the common public revisions below. Companion dependencies resolve locally, including their transitive companion inputs. Their mathematical source namespaces and import paths are preserved. A source build needs only this package, Lean, and the pinned public packages.

| Bundled package | Directory | Mathematical input |
| --- | --- | --- |
| `«lean-orbital-beta»` | `vendor/OrbitalBeta` | Coherent orbital laws and boundary classification |
| `leanInterlacingDiffusions` | `vendor/InterlacingDiffusions` | Duality, reflected dynamics and kernel identities |
| `laguerrePilot` | `vendor/Laguerre` | Brownian bases, local Itô calculus, localisation and singular-SDE tools |
| `matrixBougerol` | `vendor/MatrixBougerol` | Matrix stochastic calculus and Hua–Pickrell laws |
| `cauchyMoments` | `vendor/CauchyMoments` | Finite Hua–Pickrell measures, Weyl and Gaussian spectral calculations |

The internal matrix and Dyson compatibility modules under `HuaPickrell/MatrixReuse` and `HuaPickrell/DysonReuse` are included as part of the library. Each bundled source snapshot is identified by its mathematical content hash in `verification/source.json`.

| External package | Exact revision |
| --- | --- |
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `plausible` | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| `LeanSearchClient` | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| `importGraph` | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| `proofwidgets` | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| `aesop` | `4a174c490d8707121c4a9290800489f105d85e07` |
| `Qq` | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| `batteries` | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| `Cli` | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

The source inventory and lexical token hashes are in `verification/lean-sources.json`. [Licences and notices](THIRD_PARTY_NOTICES.md)
