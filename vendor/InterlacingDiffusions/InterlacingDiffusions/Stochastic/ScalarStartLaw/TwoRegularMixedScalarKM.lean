module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockBoundary
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperDensity
public import InterlacingDiffusions.Kernel.FiniteSubprobabilityInitialTrace
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Karlin–McGregor identification for finitely many independent actual finite mixed lower paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "mid" => (l+u)/2
local notation "J" => Icc l u
local notation "p" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise

local notation "I" => Ioo l u

private theorem finiteMixedDensity_indicator (t : ℝ≥0) (ht : 0 < t) {x : ℝ} (hx : x ∈ J) :
    Measurable ((Ioo l u).indicator (p t x)) := by
  classical
  let e (z : ℝ) : ℝ × ℝ × ℝ := (t,x,z)
  have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h := (F.actualFiniteMixedDensity_continuousOn_time_start_terminal G hWall hlu hNull R D L hb
    hρ hNoise).comp he.continuousOn (show MapsTo e I (Ioi (0:ℝ) ×ˢ (J ×ˢ J)) from
      fun z hz => ⟨NNReal.coe_pos.mpr ht,hx,Ioo_subset_Icc_self hz⟩)
  have hC : ContinuousOn (p t x) I := by simpa only [Function.comp_def,e,Real.toNNReal_coe] using h
  rw [← Set.piecewise_eq_indicator]
  exact hC.measurable_piecewise continuousOn_const measurableSet_Ioo

include G hWall hlu in
/-- The physical mixed scalar density gives the exact killed
Karlin–McGregor law on the strict terminal chamber. -/
theorem oneWallUpperCollisionKilledLaw_eq_finiteMixedDensity
    {n : ℕ} {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {A : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
    {hA : ∀ i, IsBrownianReal (A i) Q} {hAa : ∀ i, StronglyAdapted 𝒢 (A i)}
    {hindA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (𝒢 s) Q}
    (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω t => A i t ω) Q)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => A i t ω-A i s ω) inferInstance) (𝒢 s) Q)
    (V : ∀ i, OneWallLifetimeKernelFamily a b W (hA i) 𝒢 (hAa i) (hindA i))
    (x : interiorStrictChamber (insert wall (Ioo l u)) (n+1)) {t : ℝ≥0} (ht : 0 < t) :
    let M := (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))
    (0 ≤ᵐ[M] determinantKernel (p t) x.val) ∧
      oneWallUpperCollisionKilledLaw V (fun i => ⟨x.val i,x.property.2 i⟩) t =
        M.withDensity (fun y => ENNReal.ofReal (determinantKernel (p t) x.val y)) := by
  classical
  let X (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨x.val i,x.property.2 i⟩
  let ν := oneWallUpperCollisionKilledLaw V X t
  let q (i : Fin (n+1)) := (V i).law (X i) t
  let μ := (volume : Measure ℝ).restrict I
  let M := (Measure.pi (fun _ : Fin (n+1) => μ)).restrict (strictChamber (n+1))
  let d (x : ℝ) := (Ioo l u).indicator (p t x)
  let (i : Fin (n+1)) : IsFiniteMeasure (q i) := by unfold q law; infer_instance
  have hM : M = (volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1)) :=
    (@upperInteriorVolume_eq (Ioo l u) (n+1)).symm
  have hX (i : Fin (n+1)) : x.val i ∈ J := by
    rcases mem_insert_iff.mp (x.property.2 i) with (he | hi)
    · have hw : wall ∈ J := by rw [hWall]; cases isLower <;> simp [hlu.le]
      simpa only [he] using hw
    · exact Ioo_subset_Icc_self hi
  have hd (i : Fin (n+1)) : Measurable (d (x.val i)) :=
    finiteMixedDensity_indicator F G hWall hlu hNull R D L hb hρ hNoise t ht (hX i)
  have hPos (i : Fin (n+1)) (y : ℝ) : 0 ≤ d (x.val i) y := by
    by_cases hy : y ∈ I
    · rw [show d (x.val i) y = p t (x.val i) y from indicator_of_mem hy _]
      exact F.actualFiniteMixedDensity_nonneg G hWall hlu hNull R D L hb hρ hNoise ht _ hy
    · rw [show d (x.val i) y = 0 from indicator_of_notMem hy _]
  have hRow (i : Fin (n+1)) : q i = μ.withDensity (fun y => ENNReal.ofReal (d (x.val i) y)) := by
    change (V i).law (X i) t = _
    rw [← F.law_eq_of_brownian_bases hNull hNullA R D L hb hρ hNoise (V i) (X i) t,
      ← F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (x.val i,t) (x.property.2 i)]
    change κ t (x.val i) = _
    rw [F.realTimeKernel_eq_withDensity_actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise ht]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
    rw [show d (x.val i) y = p t (x.val i) y from indicator_of_mem hy _]
  have hp (i : Fin (n+1)) : Integrable (d (x.val i)) μ := by
    apply integrable_interior_scalarDensity (q i) volume I measurableSet_Ioo _ (hd i) (fun y _ => hPos i y)
    rw [hRow,restrict_withDensity measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,inter_self]
  have hInt : Integrable (determinantKernel d x.val) M :=
    (integrable_determinantKernel_of_scalar μ d x.val hp).integrableOn
  have hTest (f : (Fin (n+1) → ℝ) → ℝ) (hf : Measurable f)
      (hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) :
      (∫ y, f y ∂ν) = ∫ y, determinantKernel d x.val y * f y ∂M := by
    obtain ⟨C,hC,hBound⟩ := hBound
    rw [integral_oneWallUpperCollisionKilledLaw_eq V X R D L hb hρ hNoise hNullA hPaths hVector
      x.property.1 t f hf C hC hBound]
    exact integral_alternating_of_killed_scalar_rows μ d x.val q hd hPos hp hRow f hf C hC hBound
  have hEq : determinantKernel d x.val =ᵐ[M] determinantKernel (p t) x.val := by
    rw [hM]
    filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with y hy
    unfold determinantKernel
    apply congrArg Matrix.det
    ext i j
    exact indicator_of_mem (hy.2 _) _
  change (0 ≤ᵐ[_] determinantKernel (p t) x.val) ∧ ν = _
  rw [← hM]
  refine ⟨?_,?_⟩
  · filter_upwards [ae_nonneg_of_bounded_test_integrals ν M _ hInt hTest,hEq] with y hy he
    exact he ▸ hy
  · rw [measure_eq_withDensity_of_bounded_test_integrals ν M _ hInt hTest]
    exact withDensity_congr_ae (hEq.mono (fun _ he => congrArg ENNReal.ofReal he))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
