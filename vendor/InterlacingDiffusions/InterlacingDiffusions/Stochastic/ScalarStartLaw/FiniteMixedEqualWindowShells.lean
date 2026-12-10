module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualWindowEstimate
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentAttachPositions

/-! Apply uniform short-window bounds on the literal restart kernels to
obtain the first lower coordinate at the finite mixed coincidence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ContinuousPathHorizon PositiveTimePathLaw

variable {n : ℕ} {l u : ℝ}
local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "Tail" => C(PositiveTime,Pair)
local notation "Path" => C(ℝ≥0,Pair)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "ReadLower" => (⟨Prod.snd,continuous_snd⟩ : C(Pair,Row))
local notation "ReadFirst" => (⟨fun z : Pair => z.2 0,(continuous_apply 0).comp continuous_snd⟩ : C(Pair,ℝ))

local notation "I" => Ioo l u
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n+1)

/-- The typed initial law of a normalized joint restart fixes its raw
upper point at time zero. -/
theorem ae_finiteMixedEqual_restart_initial_upper
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (κ : Kernel Xi Path) (zRef : Live) (M : MarkovTransitionFamily Live)
    (hInit : ∀ x, HasMarkovFiniteDimensionalLaws (κ x)
      (fun t p => observationIn zRef id (p t)) (Λ R h x) M)
    (hRead : ∀ x, (fun p => (observationIn zRef id (p 0)).val) =ᵐ[κ x] fun p => p 0) :
    ∀ x, ∀ᵐ p ∂κ x, (p 0).1 = x.val := by
  intro x
  let O (p : Path) := observationIn zRef id (p 0)
  have hLive : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+2))
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hO : Measurable O :=
    (measurable_observationIn hLive zRef measurable_id).comp (ContinuousMap.measurable_eval 0)
  have hSpeed : Measurable (ScalarStartLaw.actualPhysicalDualSpeed I a b ((l+u)/2) 1) :=
    ScalarStartLaw.measurable_actualPhysicalDualSpeed R (by
      exact ⟨by linarith,by linarith⟩) 1
  have hFixed : ∀ᵐ z ∂Λ R h x, z.val.1 = x.val :=
    ae_normalizedPhysicalWeightedFibreKernel_upper R.isOpen (isClosed_equalInterlacing (n+2))
      hSpeed (fun z => ScalarStartLaw.actualPhysicalDualSpeed_ne_top z)
      (hh.comp measurable_liveYProjection) x
  have hMap : (κ x).map O = Λ R h x := (hInit x).initial
  rw [← hMap] at hFixed
  filter_upwards [ae_of_ae_map hO.aemeasurable hFixed,hRead x] with p hp hRaw
  exact (congrArg Prod.fst hRaw).symm.trans hp

private def shellTime (j : ℕ) : ℝ≥0 := (8⁻¹ : ℝ≥0)^j

private def shellThreshold (j : ℕ) : ℝ := (2⁻¹ : ℝ)^j

private theorem shellTime_pos (j : ℕ) : 0 < shellTime j := by
  unfold shellTime
  positivity

private theorem shellTime_antitone : Antitone shellTime := by
  intro i j hij
  exact pow_le_pow_of_le_one zero_le ((inv_le_one₀ (by norm_num : 0 < (8:ℝ≥0))).2 (by norm_num)) hij

private theorem shellTime_tendsto : Tendsto shellTime atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  have h : Tendsto (fun n : ℕ => (8⁻¹ : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [shellTime,NNReal.coe_pow,NNReal.coe_inv,NNReal.coe_ofNat,NNReal.coe_zero] using h

private theorem shellThreshold_pos (j : ℕ) : 0 < shellThreshold j := by
  unfold shellThreshold
  positivity

private theorem shellThreshold_summable : Summable shellThreshold := by
  unfold shellThreshold
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem shell_duration_pos (j : ℕ) : 0 < shellTime j - shellTime (j+1) := by
  apply tsub_pos_of_lt
  unfold shellTime
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

private theorem shell_tail_of_eventually {p : PositiveTime → Prop}
    (hp : ∀ᶠ t in zeroGerm, p t) :
    ∀ᶠ j in atTop, ∀ d ≤ shellTime j-shellTime (j+1),
      p ⟨shellTime (j+1)+d,(shellTime_pos (j+1)).trans_le le_self_add⟩ := by
  obtain ⟨U,hU,hsub⟩ := hp
  obtain ⟨v,hv,hs⟩ := NNReal.nhds_zero_basis.mem_iff.mp hU
  have he : ∀ᶠ j in atTop, shellTime j < v := shellTime_tendsto.eventually (Iio_mem_nhds hv)
  filter_upwards [he] with k hk b hb
  apply hsub
  apply hs
  change shellTime (k+1)+b < v
  have hLe : shellTime (k+1) ≤ shellTime k := shellTime_antitone (Nat.le_succ _)
  exact (calc
    shellTime (k+1)+b ≤ shellTime (k+1)+(shellTime k-shellTime (k+1)) :=
      add_le_add le_rfl hb
    _ = shellTime k := add_tsub_cancel_of_le hLe).trans_lt hk

private theorem shell_square_div_fourth_le (j : ℕ) :
    ((shellTime j-shellTime (j+1) : ℝ≥0) : ℝ≥0∞)^2 /
      ENNReal.ofReal ((shellThreshold j)^4) ≤ (ENNReal.ofReal (4⁻¹ : ℝ))^j := by
  calc
    _ ≤ ((shellTime j : ℝ≥0) : ℝ≥0∞)^2 / ENNReal.ofReal (shellThreshold j^4) := by
      gcongr
      exact tsub_le_self
    _ = _ := by
      simp only [shellTime,shellThreshold,← ENNReal.ofReal_coe_nnreal]
      have hNum : 0 ≤ (8⁻¹ : ℝ)^j := by positivity
      have hDen : 0 < ((2⁻¹ : ℝ)^j)^4 := by positivity
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (4⁻¹:ℝ))]
      push_cast
      rw [← ENNReal.ofReal_pow hNum,← ENNReal.ofReal_div_of_pos hDen]
      congr 1
      rw [← pow_mul,← pow_mul, Nat.mul_comm j 2,Nat.mul_comm j 4,
        pow_mul,pow_mul, ← div_pow]
      norm_num

/-- Uniform bounds on literal finite restart windows give the
almost-sure limit of the actual first lower coordinate. The chart
condition is eventually certain along the positive-time path. -/
theorem ae_finiteMixedEqual_firstLower_tendsto_of_windowEstimate
    {x₀ r s d : ℝ} (hChart : x₀ ∈ Ioo r s) (hd : 0 < d)
    (κ : Kernel Xi Path) [IsMarkovKernel κ]
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (joint : Measure Tail)
    (hRest : ∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val)
    (hInit : ∀ x, ∀ᵐ p ∂κ x, (p 0).1 = x.val)
    (hGeom : ∀ᵐ p ∂joint, ∀ t : PositiveTime,
      equalInterlaces (p t).1 (p t).2 ∧ StrictMono (p t).2)
    (hUpper : ∀ᵐ p ∂joint,
      Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (fun _ => x₀)))
    (C : ℝ≥0∞) (hC : C < ∞)
    (hWindow : ∀ (x : Xi), (∀ i, |x.val i-x₀| ≤ d) →
      ∀ (T : ℝ≥0), 0 < T → T ≤ 1 → ∀ ε > 0,
      κ x (observeThrough ReadLower T ⁻¹' finiteMixedEqualLowerWindowExit (n := n) r s ε T)
        ≤ C * ((T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4))) :
    ∀ᵐ p ∂joint, ∃ z : ℝ, Tendsto (fun t : PositiveTime => (p t).2 0) zeroGerm (𝓝 z) := by
  let T (j : ℕ) := shellTime j-shellTime (j+1)
  let q (j : ℕ) : PositiveTime := ⟨shellTime (j+1),shellTime_pos (j+1)⟩
  let Gate (j : ℕ) : Set Path := {p | (∀ i, |(p 0).1 i-x₀| ≤ d) ∧
    ∀ t ≤ T j, Fin.tail (p t).2 ∈ interiorStrictChamber (Ioo r s) (n+1)}
  let G (j : ℕ) : Set Tail := PositiveTimePathLaw.restrict (q j) ⁻¹' Gate j
  let E (j : ℕ) := anchoredElapsedExit ReadFirst (shellThreshold j) (T j)
  have hGate (j : ℕ) : MeasurableSet (Gate j) := by
    have hStart : MeasurableSet {p : Path | ∀ i : Fin (n+2), |(p 0).1 i-x₀| ≤ d} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le
        (continuous_abs.measurable.comp (((measurable_pi_apply i).comp
          (measurable_fst.comp (ContinuousMap.measurable_eval (0 : ℝ≥0)))).sub measurable_const))
        measurable_const
    have hc : IsCompact (Iic (T j)) := by
      rw [show Iic (T j) = Icc 0 (T j) from by ext t; simp only [mem_Iic,mem_Icc,zero_le,true_and]]
      exact isCompact_Icc
    have ht : Continuous (fun p : Pair => Fin.tail p.2) :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
    exact hStart.inter (ContinuousMap.isOpen_setOfPred_mapsTo hc
      ((isOpen_interiorStrictChamber isOpen_Ioo (n+1)).preimage ht)).measurableSet
  have hGuard : ∀ᵐ p ∂joint, ∀ᶠ j in atTop, p ∈ G j := by
    filter_upwards [hGeom,hUpper] with p hp hLim
    have hNear : ∀ᶠ t in zeroGerm, ∀ i : Fin (n+2), |(p t).1 i-x₀| ≤ d := by
      apply eventually_all.mpr
      intro i
      have ht : Tendsto (fun t : PositiveTime => (p t).1 i) zeroGerm (𝓝 x₀) :=
        ((continuous_apply i).tendsto (fun _ : Fin (n+2) => x₀)).comp hLim
      exact ((Metric.tendsto_nhds.mp ht) d hd).mono (fun t h => by
        simpa only [Real.dist_eq] using h.le)
    have hIn : ∀ᶠ t in zeroGerm, ∀ i : Fin (n+2), (p t).1 i ∈ Ioo r s := by
      apply eventually_all.mpr
      intro i
      have ht : Tendsto (fun t : PositiveTime => (p t).1 i) zeroGerm (𝓝 x₀) :=
        ((continuous_apply i).tendsto (fun _ : Fin (n+2) => x₀)).comp hLim
      exact ht.eventually (isOpen_Ioo.mem_nhds hChart)
    filter_upwards [shell_tail_of_eventually (hNear.and hIn)] with j hj
    constructor
    · simpa only [PositiveTimePathLaw.restrict_apply,add_zero] using (hj 0 zero_le).1
    · intro t ht
      let v : PositiveTime := ⟨shellTime (j+1)+t,(shellTime_pos (j+1)).trans_le le_self_add⟩
      have hv : ∀ i, (p v).1 i ∈ Ioo r s := (hj t ht).2
      have hinter := (hp v).1
      change Fin.tail (p v).2 ∈ interiorStrictChamber (Ioo r s) (n+1)
      refine ⟨(hp v).2.comp Fin.strictMono_succ,fun i => ?_⟩
      exact ⟨(hv i.castSucc).1.trans_le (hinter.2 i.castSucc i.succ rfl),
        (hinter.1 i.succ).trans_lt (hv i.succ).2⟩
  have hSet (j : ℕ) : E j ∩ Gate j ⊆
      observeThrough ReadLower (T j) ⁻¹' finiteMixedEqualLowerWindowExit (n := n) r s
        (shellThreshold j) (T j) := by
    rintro p ⟨⟨t,ht,hExit⟩,_,hTail⟩
    constructor
    · refine ⟨t,ht,?_⟩
      simpa only [ContinuousMap.coe_mk,observeThrough_apply,min_eq_left ht,min_eq_left (zero_le : 0 ≤ T j)]
        using hExit
    · intro t ht
      simpa only [ContinuousMap.coe_mk,observeThrough_apply,min_eq_left ht] using hTail t ht
  have hE (j : ℕ) : MeasurableSet (E j ∩ Gate j) :=
    (measurableSet_anchoredElapsedExit _ _ _).inter (hGate j)
  have hProb (j : ℕ) : (joint.restrict (G j)).map (PositiveTimePathLaw.restrict (q j)) (E j) ≤
      C * (ENNReal.ofReal (4⁻¹ : ℝ))^j := by
    let f := PositiveTimePathLaw.restrict (E := Pair) (q j)
    have hf : Measurable f := measurable_restrict _
    rw [Measure.map_apply hf (measurableSet_anchoredElapsedExit _ _ _),
      Measure.restrict_apply (hf (measurableSet_anchoredElapsedExit _ _ _))]
    change joint (f ⁻¹' E j ∩ f ⁻¹' Gate j) ≤ _
    rw [← preimage_inter,← Measure.map_apply hf (hE j)]
    change joint.map (PositiveTimePathLaw.restrict (q j)) (E j ∩ Gate j) ≤ _
    rw [hRest,Measure.bind_apply (hE j) κ.aemeasurable]
    have hPoint (x : Xi) : κ x (E j ∩ Gate j) ≤ C * (ENNReal.ofReal (4⁻¹ : ℝ))^j := by
      by_cases hx : ∀ i, |x.val i-x₀| ≤ d
      · have hT : T j ≤ 1 := tsub_le_self.trans (by
          simpa only [shellTime,pow_zero] using shellTime_antitone (Nat.zero_le j))
        exact (measure_mono (hSet j)).trans ((hWindow x hx (T j) (shell_duration_pos j) hT
          (shellThreshold j) (shellThreshold_pos j)).trans
            (mul_le_mul_of_nonneg_left (shell_square_div_fourth_le j) bot_le))
      · have heq : E j ∩ Gate j =ᵐ[κ x] (∅ : Set Path) := by
          filter_upwards [hInit x] with p hInitP
          exact propext ⟨fun hp => False.elim (hx (hInitP ▸ hp.2.1)),fun hp => False.elim hp⟩
        rw [measure_congr heq,measure_empty]
        exact bot_le
    let : IsProbabilityMeasure (ν (q j).val) := hν _ (q j).property
    refine (lintegral_mono hPoint).trans ?_
    simp
  have hGeomSum : (∑' j : ℕ, C * (ENNReal.ofReal (4⁻¹ : ℝ))^j) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    have hlt : ENNReal.ofReal (4⁻¹ : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
    exact ENNReal.mul_ne_top hC.ne (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne')
  exact ae_exists_tendsto_zero_of_summable_restartOscillation joint ReadFirst shellTime shellTime_antitone
    shellTime_pos shellTime_tendsto shellThreshold shellThreshold_summable G hGuard
    (ne_top_of_le_ne_top hGeomSum (ENNReal.tsum_le_tsum hProb))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
