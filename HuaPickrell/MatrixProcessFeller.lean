module

public import HuaPickrell.MatrixProcessFellerAffine
public import HuaPickrell.MatrixProcessInvariant
public import MatrixBougerol.Equation6AffineTransitionKernel
public import MatrixBougerol.Equation6AffineSemigroup
import Mathlib.Tactic

/-! Proposition 7.3, matrix part. The corrected equation-(20) transition
laws are assembled into an actual Markov semigroup. Invertible samplewise
affine maps give preservation of C₀; continuous affine coefficient paths
and the generic native norm upgrade give the sup-norm Feller property.
There is no restriction on the complex parameter. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal BigOperators Topology ZeroAtInfty Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.Equation6TransitionKernel MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.NaturalFiltrationItoTransfer MatrixBougerol.JointSourceMatrices
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.HermitianAffineExpectation
open MatrixBougerol.Equation6AffineTransitionKernel MatrixBougerol.Equation6AffineSemigroup

namespace HuaPickrell.MatrixProcess
set_option backward.isDefEq.respectTransparency false

/-- Actual equation-(20) Feller semigroup on a supplied independent tagged
matrix Brownian basis. The equation itself uses its second block. -/
theorem exists_matrixEquation20_fellerSemigroup_on_tagged_basis
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × MatrixDriver20 N) → Time → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (s : ℂ) :
    ∃ (D : MatrixBrownian20 N Ω P) (M : MarkovSemigroup (HermitianMatrix N)),
      Nonempty (MatrixEquation20KernelsOnBasis D s M.kernel) ∧ IsFeller M := by
  obtain ⟨L,J,hLW,hJW,hLc,hJc,hinit,hinv,hLI,hJI,hJadjI,
    X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκmap,hcont,hAffine⟩ :=
    exists_equation6_affine_transition_kernels B hB mB hpath s
  let D : MatrixBrownian20 N Ω P :=
    ⟨(fun a => B (false,a)), (fun a => hB (false,a)), (fun a t => mB (false,a) t),
      hpath.precomp (fun _ _ h => congrArg Prod.snd h)⟩
  have hzero : κ 0 = Kernel.id := by
    ext H : 1
    rw [hκmap]
    have he : (fun ω => hermitianProjectionState (X H 0 ω)) =ᵐ[P] fun _ => H := by
      filter_upwards [hX0 H] with ω hw
      rw [hw, hermitianProjectionState_eq]
    rw [Measure.map_congr he, Measure.map_const]
    simpa only [measure_univ, one_smul] using (Kernel.id_apply H).symm
  have hadd (t u : Time) : κ (t + u) = (κ u).comp (κ t) := by
    let := hκ t
    let := hκ u
    let := hκ (t + u)
    apply Kernel.ext
    intro H
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let g := BoundaryLift.compactToC0 f
    change (∫ y, g y ∂κ (t + u) H) = ∫ y, g y ∂(κ u ∘ₖ κ t) H
    have hi : Integrable (fun y => g y) ((κ u ∘ₖ κ t) H) := g.toBCF.integrable (μ := (κ u ∘ₖ κ t) H)
    rw [Kernel.integral_comp hi]
    simpa only [add_comm u t] using
      actual_affine_chapmanKolmogorov B hB mB hpath s L hLW hLc
        (hinit.mono fun _ h => h.1) hLI κ hAffine g g.continuous ‖g.toBCF‖
        (fun H => g.toBCF.norm_coe_le_norm H) u t H
  let M : MarkovSemigroup (HermitianMatrix N) := ⟨κ, hκ, hzero, hadd⟩
  have hK : MatrixEquation20KernelsOnBasis D s M.kernel :=
    ⟨X, hXa, hXc, hXH, hX0,
      (by simpa only [D, equation20Drift_eq_equation6, MatrixBrownian20.filtration] using hXI),
      hκ, hκmap, hcont⟩
  refine ⟨D, M, ⟨hK⟩, ?_⟩
  let ℱ := naturalFiltration mB
  let hLa := stronglyAdapted_transfer (fun a t => mB (true,a) t) ℱ (W_adapted mB) L hLW
  let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ
    (fun a => stronglyAdapted_coordinate mB (false,a))
    (fun a => driver_increment_indep_past B hB mB hpath (false,a))
    L (Real.sqrt 2*s.im) hLa hLc
  have hFspec := sourceForcingIntegral_spec (fun a => hB (false,a)) ℱ
    (fun a => stronglyAdapted_coordinate mB (false,a))
    (fun a => driver_increment_indep_past B hB mB hpath (false,a))
    L (Real.sqrt 2*s.im) hLa hLc
  have hLm t : Measurable (L t) := ((hLa t).mono (ℱ.le t)).measurable
  have hFm t : Measurable (F t) := ((hFspec.1 t).mono (ℱ.le t)).measurable
  have hm t H : AEMeasurable (fun ω => affineValue N (L t ω) (F t ω) H) P := by
    have hc : Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        conjugation N p.1 H + translation N p.2) :=
      (((continuous_conjugation N).comp continuous_fst).clm_apply continuous_const).add
        ((continuous_translation N).comp continuous_snd)
    simpa only [affineValue_eq, Function.comp_def] using (hc.measurable.comp ((hLm t).prodMk (hFm t))).aemeasurable
  exact isFeller_of_native_affine_flow M L F hm hAffine
    (fun t => hinv.mono fun _ h => (h t).1) hLc (hFspec.2.mono fun _ h => h.1)

/-- Constructed native matrix equation-(20) Markov semigroup with its
norm-C₀ Feller property, for every size and every complex parameter. -/
theorem exists_matrixEquation20_fellerSemigroup (N : ℕ) (s : ℂ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (hP : @IsProbabilityMeasure Ω mΩ P),
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure P := hP
    ∃ (D : MatrixBrownian20 N Ω P) (M : MarkovSemigroup (HermitianMatrix N)),
      Nonempty (MatrixEquation20KernelsOnBasis D s M.kernel) ∧ IsFeller M := by
  let ι := Bool × MatrixDriver20 N
  let e := Fintype.equivFin ι
  obtain ⟨Ω, mΩ, P, hP, ⟨D₀⟩⟩ := exists_brownianBasis.{0} (Fintype.card ι)
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  obtain ⟨D,M,hK,hF⟩ := exists_matrixEquation20_fellerSemigroup_on_tagged_basis
    (fun a => D₀.B (e a)) (fun a => D₀.brownian (e a))
    (fun a t => ((D₀.adapted (e a) t).mono (D₀.filtration.le t)).measurable)
    (D₀.independentPaths.precomp e.injective) s
  exact ⟨Ω,mΩ,P,hP,D,M,hK,hF⟩

end HuaPickrell.MatrixProcess
