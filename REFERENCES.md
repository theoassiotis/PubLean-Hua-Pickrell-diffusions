# References

- T. Assiotis, “Hua-Pickrell diffusions and Feller processes on the boundary of the graph of spectra”, arXiv:1703.01813v3, 14 February 2019. This is the source for the result and equation numbering. [Paper](https://arxiv.org/abs/1703.01813v3)
- P. Graczyk and J. Małecki, “Strong solutions of non-colliding particle systems”, arXiv:1407.1329. The hypotheses of the singular-SDE theorem are relevant to HP-C01. [Reference](https://arxiv.org/abs/1407.1329)
- S. Karlin and J. McGregor, the nonintersection determinant formula used in the killed diffusion and Vandermonde transform. The paper's bibliography gives the cited Theorem 4. The implementation is in `HuaPickrell/KilledDeterminant.lean` and `InteriorSemigroup.lean`.
- A. Borodin and G. Olshanski, the method of intertwiners for constructing boundary semigroups, as cited in §2 of the paper. The implemented Feller lifting interface is in `HuaPickrell/BoundaryLift.lean`.

Mathematical citations attached to individual supporting proofs remain in their source comments. Lean and Mathlib versions are recorded in [DEPENDENCIES.md](DEPENDENCIES.md).
