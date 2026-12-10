module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MixedCompactClusterVandermonde
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobUniformLocalization
public import InterlacingDiffusions.Analysis.ScalarTwoRegularExtension

/-! The compact surviving tail moment for the actual finite mixed equal-size lower window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- Uniform physical Vandermonde estimate on all but the first coordinate
of the original lower driver family used in the finite mixed equal-size window. -/
theorem exists_finiteMixedEqualLowerClusterMoment
    {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
    {E : ScalarOneWallExhaustion (Ioo l u) true l} {n : ℕ}
    (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
    (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
    {L LY : ℝ≥0} (hb : LipschitzOnWith L b (Ioo l u))
    (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
      (Real.sqrt (a x)-Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
    {c r s : ℝ} (hc : c ∈ Ioo l u) (hseg : Icc r s ⊆ Ioo l u) (hrs : r ≤ s) :
    let V := constructedOneWallUpperFamilies (W := E) (n := n+1) RY DY LY hbY hρ hNoise
    let z (y : interiorStrictChamber (Ioo l u) (n+2)) (i : Fin (n+2)) :
        ↑(insert l (Ioo l u) : Set ℝ) :=
      ⟨y.val i,mem_insert_of_mem _ (y.property.2 i)⟩
    let Y (y : interiorStrictChamber (Ioo l u) (n+2)) := oneWallUpperVectorPath V (z y)
    ∃ M D : ℝ≥0, ∀ (y : interiorStrictChamber (Ioo l u) (n+2)),
      Fin.tail y.val ∈ interiorStrictChamber (Ioo r s) (n+1) →
      ∀ T : ℝ≥0, 0 < T →
      (∫⁻ ω, {ω | ∀ t ≤ T, Fin.tail (Y y t ω) ∈ interiorStrictChamber (Ioo r s) (n+1)}.indicator
        (fun ω => ENNReal.ofReal (vandermonde (Fin.tail (Y y T ω)))) ω
          ∂constructedBrownianDriverMeasure (Fin (n+2))) ≤
        (M : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((D : ℝ)*(T : ℝ))) *
          ENNReal.ofReal (vandermonde (Fin.tail y.val)) := by
  intro V z Y
  let C := constructedBrownianDrivers_contract (Fin (n+2))
  have hDual (x : ℝ) (hx : x ∈ Ioo l u) : deriv a x-A.dualDrift x = b x := by
    have he : A.dualDrift x = deriv a x-b x := A.dual_drift_eq hx
    rw [he,sub_sub_cancel]
  have hd : LipschitzOnWith L (fun x => deriv a x-A.dualDrift x) (Ioo l u) := by
    intro x hx y hy
    simpa only [hDual x hx,hDual y hy] using hb hx hy
  obtain ⟨M,D,hC⟩ := exists_leftWallLifetime_cluster_killed_vandermonde
    (fun (i : Fin (n+1)) => C.1 i.succ) (constructedBrownianDriverFiltration (Fin (n+2)))
    (fun i => C.2.1 i.succ) (fun i => C.2.2.1 i.succ)
    (fun i j hij => C.2.2.2.1 i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
    (fun i j hij => C.2.2.2.2.1 i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))
    C.2.2.2.2.2 RY hc hseg hrs hbY hd
  refine ⟨M,D,?_⟩
  intro y hy T hT
  exact hC ⟨Fin.tail y.val,hy⟩ (fun i => (V i.succ).actual (z y i.succ)) T hT

end InterlacingDiffusions.Stochastic.ScalarStartLaw
