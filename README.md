# Hua–Pickrell diffusions

Lean formalisation of “Hua-Pickrell diffusions and Feller processes on the boundary of the graph of spectra”, arXiv:1703.01813v3, 14 February 2019.

The main results construct the finite Hua–Pickrell diffusions from every closed-chamber start, identify their transition semigroups, prove the Feller property and uniqueness of the invariant probability, and establish semigroup intertwinings and the boundary Feller lift. Further results treat fixed-time boundary approximation, reflected multilevel dynamics, angular stationary laws, the matrix diffusion, and deterministic Dyson boundary flows. The formalisation covers the scope specified in the correspondence table.

The root module is `HuaPickrell.lean`. The mathematical library is in `HuaPickrell/`, the five bundled companion libraries in `vendor/`, and the 34 main-result comparator statements and proofs in `comparators/PaperComparator/`.

With the exact toolchain in `lean-toolchain`, Python 3.11 or later, and access to the pinned public dependencies, run

```sh
python3 verification/check.py
lake build
bash scripts/verify.sh
```

Comparator requires Linux, Bubblewrap and the Comparator-enabled pinned Lean distribution. The full check is explicit

```sh
bash scripts/verify-comparator.sh
```

[Correspondence](CORRESPONDENCE.md) records hypotheses, normalisations and omitted claims. [Corrections](CORRECTIONS.md) explains mathematical differences and alternative proofs. [Verification](VERIFICATION.md) gives the commands and trust boundary. [Verification report](VERIFICATION_REPORT.md) distinguishes historical checks from checks of this source package. [Dependencies](DEPENDENCIES.md) and [third-party notices](THIRD_PARTY_NOTICES.md) describe the bundled sources and licensing.

Released under the Apache License 2.0. See [LICENSE](LICENSE).

[Paper](https://arxiv.org/abs/1703.01813v3)
