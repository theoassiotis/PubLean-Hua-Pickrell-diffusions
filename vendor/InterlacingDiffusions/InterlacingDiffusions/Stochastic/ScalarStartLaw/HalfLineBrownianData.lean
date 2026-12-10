module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftDoobContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallReverseAbsorbedBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomRankOneKernel
public import InterlacingDiffusions.Analysis.ScalarDiffusionLipschitz
import Mathlib.Tactic

/-! Standard Brownian coefficients on the positive half-line, in the
normalization of Proposition 3.5 of arXiv:1607.07182v3. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

def halfLineBrownianA : ℝ → ℝ := fun _ => 1 / 2
def halfLineBrownianB : ℝ → ℝ := fun _ => 0

theorem halfLineBrownianR : ScalarDiffusionRegularOn halfLineBrownianA halfLineBrownianB (Ioi 0) :=
  ⟨isOpen_Ioi,ordConnected_Ioi,contDiffOn_const,fun _ _ => by norm_num [halfLineBrownianA],
    continuousOn_const⟩

theorem halfLineBrownianD : ScalarRegularEndpointLimits halfLineBrownianA halfLineBrownianB (Ioi 0) 0 := by
  refine ⟨by simp,by norm_num [halfLineBrownianA],tendsto_const_nhds,tendsto_const_nhds,0,?_⟩
  change Tendsto (fun x => deriv (fun _ : ℝ => (1/2 : ℝ)) x - 0) _ _
  simp

theorem halfLineBrownian_dualDrift :
    (fun r => deriv halfLineBrownianA r - halfLineBrownianB r) = halfLineBrownianB := by
  funext r
  change deriv (fun _ : ℝ => (1/2 : ℝ)) r - 0 = 0
  simp

@[simp] theorem halfLineBrownian_scaleDensity (k x : ℝ) :
    scalarScaleDensity halfLineBrownianA halfLineBrownianB 1 k x = k := by
  simp [scalarScaleDensity,halfLineBrownianB]

@[simp] theorem halfLineBrownian_speedDensity (x : ℝ) :
    scalarSpeedDensity halfLineBrownianA halfLineBrownianB 1 1 x = 2 := by
  norm_num [scalarSpeedDensity,halfLineBrownianA]

@[simp] theorem halfLineBrownian_scalePrimitive (x : ℝ) :
    scalarScalePrimitive halfLineBrownianA halfLineBrownianB 1 1 x = x-1 := by
  simp [scalarScalePrimitive,intervalIntegral.integral_const]

@[simp] theorem halfLineBrownian_speedPrimitive (x : ℝ) :
    scalarSpeedPrimitive halfLineBrownianA halfLineBrownianB 1 1 x = (x-1)*2 := by
  simp [scalarSpeedPrimitive,intervalIntegral.integral_const,smul_eq_mul]

/-- The opposite infinite endpoint is inaccessible for the actual reflected path. -/
theorem halfLineBrownian_upperSigma :
    scalarFellerUpperSigma halfLineBrownianA halfLineBrownianB (Ioi 0) 1 1 1 = ⊤ := by
  have hdom : Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 := by ext x; simp only [mem_inter_iff,mem_Ioi,mem_Ici]; constructor <;> grind
  simp only [scalarFellerUpperSigma,scalarFellerIntegrand,hdom,
    halfLineBrownian_scaleDensity,halfLineBrownian_speedPrimitive,sub_self,zero_mul,sub_zero,one_mul]
  apply top_unique
  calc
    ⊤ = ∫⁻ x in Ici (2 : ℝ), (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ x in Ici (2 : ℝ), ENNReal.ofReal ((x-1)*2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with x hx
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [show 2 ≤ x from hx])
    _ ≤ ∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal ((x-1)*2) :=
      lintegral_mono' (Measure.restrict_mono (Ici_subset_Ici.mpr (by norm_num)) le_rfl) le_rfl

theorem halfLineBrownian_lipschitz : LipschitzOnWith 0 halfLineBrownianB (Ioi 0) := by
  intro x hx y hy
  simp [halfLineBrownianB]

theorem halfLineBrownian_noise {x y : ℝ} (_hx : x ∈ Ioi (0 : ℝ))
    (_hy : y ∈ Ioi (0 : ℝ)) (_hxy : x ≠ y) :
    (Real.sqrt (halfLineBrownianA x)-Real.sqrt (halfLineBrownianA y))^2 ≤ |x-y| := by
  simp [halfLineBrownianA]

/-- Changing the scale anchor normalization leaves the endpoint classification unchanged. -/
theorem halfLineBrownian_upperSigma_two :
    scalarFellerUpperSigma halfLineBrownianA halfLineBrownianB (Ioi 0) 1 2 1 = ⊤ := by
  have hM (x : ℝ) : scalarSpeedPrimitive halfLineBrownianA halfLineBrownianB 1 2 x = x-1 := by
    norm_num [scalarSpeedPrimitive,scalarSpeedDensity,halfLineBrownianA,
      intervalIntegral.integral_const,smul_eq_mul]
  rw [← halfLineBrownian_upperSigma]
  simp only [scalarFellerUpperSigma,scalarFellerIntegrand,halfLineBrownian_scaleDensity,
    halfLineBrownian_speedPrimitive,hM]
  congr 1
  funext x
  congr 1
  ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw
