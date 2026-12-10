# Mathematical differences and proof routes

These entries compare the implemented mathematics with arXiv:1703.01813v3. They distinguish printed errors, alternative arguments, and limits of the formalised scope.

## HP-C01 — Lemma 4.2 proof, pp. 16–18

The invocation of the singular-SDE theorem uses the interaction numerator H(x,y)=2(1+xy), which is negative at (−2,2), whereas the cited theorem requires nonnegativity. In (A1), the printed factor y−z must be y−x. In (A3), the second numerator H(y,x) must be H(y,z). Correcting the latter two displays does not settle nonnegativity.

The formalisation uses a Lamperti transformation to additive noise, stopped noncollision estimates and same-driver approximation from strict starts. It proves the integral equation and absolute integrability of the singular drift at zero. This retains equation (11), its clock, all closed starts, pathwise uniqueness, and instantaneous strictness. The implementation is in `HuaPickrell/LampertiBarrier.lean`, `AdditiveRestart.lean`, `AdditiveEndpoint.lean` and `FiniteLawIdentification.lean`. The main statement `HuaPickrell.lemma42` is preserved. This is an alternative proof of the stated theorem.

## HP-C02 — Lemma 4.3 proof, p. 19

The confluent determinant obtained by coalescing a block of size m needs the factor ∏_{j=0}^{m−1}(j!)⁻¹. Taylor expansion divided by the block Vandermonde gives this coefficient. With several collision blocks the factors multiply. `HuaPickrell/BlockConfluence.lean` and `DeterminantExtension.lean` use the corrected coefficient. The Feller conclusion of `HuaPickrell.lemma43` is preserved.

## HP-C03 — Lemma 2.12 proof, pp. 11–13

The printed escape cases do not exhaust sequences with bounded largest signed coordinates and growing square sum. For example, take m positive coordinates equal to one, all other signed coordinates zero, γ₁=γ₂=0, and δ=m. Uniformity in other varying coordinates is also needed in the argument for unbounded γ₁.

`HuaPickrell/BoundaryEscape.lean` controls the first-row characteristic function by (1+δt²)⁻¹/². Gaussian majorisation handles δ tending to infinity uniformly in γ₁. Chebyshev's inequality handles unbounded |γ₁| with bounded δ. Bounded δ and γ₁ give compact sets. Coherence transfers the escape estimate to higher rows. The boundary-link Feller conclusion is preserved by this alternative proof.

## HP-C04 — §7 proof of Proposition 7.2, pp. 33–34

The scalar coefficient chosen before the conjugation and the conjugated SDE must use −N−2Re(s), in place of 1−N−2Re(s). Equation (20) itself has the required coefficient. The eigenvalue correction contributes 2−N after the trace cancellation, giving 2−2N−2Re(s) in equation (11). Already at N=1 the extra printed term changes the drift by x.

`HuaPickrell/MatrixProcessExistence.lean`, `MatrixEigenvalueCoefficients.lean` and `MatrixProcessInvariant.lean` implement this coefficient, with variance-t real and imaginary drivers and the original clock. Lemma 7.1 and Propositions 7.2–7.3 retain their conclusions.

## HP-C05 — Product estimate below Fω, p. 5

For u=ax, the centered positive factor is e^(−iu)/(1−iu)=1−u²/2+O(u³). The printed estimate has an inconsistent sign and quadratic coefficient. The implemented Fourier law uses the product's centered signs and Gaussian exponent −γ₂x²/2. See `HuaPickrell/Definitions.lean` and `BoundaryEscape.lean`. The defining Fourier product and main dynamical results are preserved. This is a display discrepancy identified by direct expansion.

## HP-C06 — Remark 2.2, p. 6

The printed common variance γ₂ for the diagonal and both real off-diagonal coordinates is inconsistent with the conjugation-invariant Fourier law. That law gives diagonal variance γ₂ and variance γ₂/2 for each real off-diagonal coordinate. A Hermitian test with off-diagonal entries one has eigenvalues (1,−1), and the trace pairing doubles the tested real coordinate, forcing the half variance.

`HuaPickrell/DysonGaussianIdentification.lean` follows the Fourier law. The Gaussian Dyson kernel uses diagonal variance t, and the stationary OU diagonal variance is 1/(2c). The finite independent infinite-series representation in the remark is outside the exported scope. This is a normalization discrepancy in the remark, with the main Fourier convention retained.

## HP-C07 — Appendix initial limit, p. 36, and C block, p. 38

The CDF initial-limit calculation requires lower endpoint −∞ at the occurrences printed as +∞. In the C-block antiderivative, the lower-row source is y, as in Dₜ(y,y′) and Cₜ(y,x′), consistently with Definition 8.2. The implemented identity uses these arguments. `HuaPickrell/ScalarReversal.lean`, `ScalarIntertwining.lean` and `RawIntertwining.lean` obtain the CDF duality and derivative by reversal and the fundamental theorem of calculus. The strict positive-time density identity and the full normalized semigroup intertwining retain their statements. The standalone printed PDE derivation is outside the formalised scope.

## HP-S01 — Limits of scope

The general measurable boundary lift without finite Feller input, the categorical universal property, the full infinite-Hermitian ergodic classification, the Sine₂ identifications, finite Dyson singular-SDE realization, whole-array Markov property, general matrix equation (19), and additional Cayley matrix-trajectory and generator statements are outside the proved scope. Equation (13) is exported for strict endpoints and positive time. The normalized Theorem 5.1 covers closed starts and zero time. Proposition 5.4 gives fixed-time weak convergence of laws. The correspondence table records these limitations individually. They are limits of coverage and do not constitute corrections to the paper.
