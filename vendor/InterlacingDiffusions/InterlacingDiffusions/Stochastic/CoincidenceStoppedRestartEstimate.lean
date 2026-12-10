module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartPayoff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! A statewise stopped regulator estimate can be integrated against the
actual survived restart states. Its cost is bounded by the same global
killed occupation at every deterministic delay. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "PP" => C(ℝ≥0,Pair)
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)
local notation "PushPath" => C(ℝ≥0,(ι → ℝ) × (ι → ℝ))
local notation "Read" => canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)

omit [Fintype ι] [Fintype κ] in
/-- A nonnegative occupation of the same chart prefix as the stopped
push. The exit endpoint itself has zero Lebesgue measure. -/
def coincidenceStoppedOccupationPayoff (sensor : C(Pair,ℝ)) (T : ℝ≥0)
    (cost : Pair → ℝ≥0∞) (p : PP × PushPath) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) (continuousChartExit sensor T p.1 : ℝ), cost (p.1 t.toNNReal)

/-- The endpoint form of the Lebesgue occupation used by the stochastic
equations gives the same payoff. -/
theorem coincidenceStoppedOccupationPayoff_eq_lintegral_Ioc (sensor : C(Pair,ℝ)) (T : ℝ≥0)
    (cost : Pair → ℝ≥0∞) (p : PP × PushPath) :
    coincidenceStoppedOccupationPayoff sensor T cost p =
      ∫⁻ t in Ioc (0 : ℝ) (continuousChartExit sensor T p.1 : ℝ), cost (p.1 t.toNNReal) := by
  let ρ := (continuousChartExit sensor T p.1 : ℝ)
  have hInt : Ioo 0 ρ =ᵐ[(volume : Measure ℝ)] Ioc 0 ρ := by
    filter_upwards [(volume : Measure ℝ).ae_ne ρ] with t ht
    exact propext ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,lt_of_le_of_ne h.2 ht⟩⟩
  change (∫⁻ t in Ioo 0 ρ, cost (p.1 t.toNNReal)) = ∫⁻ t in Ioc 0 ρ, cost (p.1 t.toNNReal)
  rw [Measure.restrict_congr_set hInt]

theorem coincidenceStoppedOccupationPayoff_eq_ofReal_setIntegral
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (cost : Pair → ℝ) (p : PP × PushPath)
    (hI : Integrable (fun t : ℝ => cost (p.1 t.toNNReal))
      (volume.restrict (Ioc (0 : ℝ) (continuousChartExit sensor T p.1 : ℝ))))
    (hNonneg : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (continuousChartExit sensor T p.1 : ℝ)),
      0 ≤ cost (p.1 t.toNNReal)) :
    coincidenceStoppedOccupationPayoff sensor T (ENNReal.ofReal ∘ cost) p =
      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) (continuousChartExit sensor T p.1 : ℝ), cost (p.1 t.toNNReal)) := by
  rw [coincidenceStoppedOccupationPayoff_eq_lintegral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal hI hNonneg).symm

theorem measurable_coincidenceStoppedOccupationPayoff (sensor : C(Pair,ℝ)) (T : ℝ≥0)
    (cost : Pair → ℝ≥0∞) (hCost : Measurable cost) :
    Measurable (coincidenceStoppedOccupationPayoff sensor T cost) := by
  let D : Set ((PP × PushPath) × ℝ) :=
    {q | q.2 ∈ Ioo (0 : ℝ) (continuousChartExit sensor T q.1.1 : ℝ)}
  let F (q : (PP × PushPath) × ℝ) := cost (q.1.1 q.2.toNNReal)
  have hD : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp
      ((measurable_continuousChartExit sensor T).comp measurable_fst.fst)))
  have hEval : Measurable (fun q : (PP × PushPath) × ℝ => q.1.1 q.2.toNNReal) :=
    continuous_eval.measurable.comp (measurable_fst.fst.prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hF : Measurable F := hCost.comp hEval
  have hM := (hF.indicator hD).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have hEq (p : PP × PushPath) : (∫⁻ t : ℝ, D.indicator F (p,t)) =
      coincidenceStoppedOccupationPayoff sensor T cost p := by
    change (∫⁻ t : ℝ, (Ioo 0 (continuousChartExit sensor T p.1 : ℝ)).indicator
      (fun t => F (p,t)) t) = _
    rw [lintegral_indicator measurableSet_Ioo]
    rfl
  simpa only [hEq] using hM

/-- Under the actual survived restart measure, stopped elapsed occupation
is bounded by any measurable global killed cost majorizing the same
positions strictly before their common chart exit. -/
theorem lintegral_stoppedOccupation_le_global_killed
    (N : Measure Tail) [IsProbabilityMeasure N]
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : Tail → PP)
    (hF : Measurable F) (hInit : ∀ p, 0 < sensor (F p 0))
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (s : PositiveTime) (cost : Pair → ℝ≥0∞)
    (G : ℝ × Tail → ℝ≥0∞)
    (hG : AEMeasurable G ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N))
    (hMajor : ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N),
      q.1.toNNReal < continuousChartExit sensor T (F q.2) → cost ((q.2 (positiveTimeOfReal q.1)).1) ≤ G q) :
    let terminal := coincidenceChartTerminalTime sensor T hT F hInit
    let D : Set Tail := {p | s.val < (terminal p).val}
    (∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-s.val) cost (Read (restrictCentered s p))
      ∂N.restrict D) ≤ ∫⁻ q, G q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N) := by
  intro terminal D
  let B := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))
  let H := hG.mk G
  have hHm : Measurable H := hG.measurable_mk
  have hMajH : ∀ᵐ q ∂B.prod N,
      q.1.toNNReal < continuousChartExit sensor T (F q.2) → cost ((q.2 (positiveTimeOfReal q.1)).1) ≤ H q := by
    filter_upwards [hMajor,hG.ae_eq_mk] with q hq hEq
    exact fun h => (hq h).trans_eq hEq
  have hMajByPath : ∀ᵐ p ∂N, ∀ᵐ r ∂B,
      r.toNNReal < continuousChartExit sensor T (F p) → cost ((p (positiveTimeOfReal r)).1) ≤ H (r,p) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hMajH)
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    ((measurable_continuousChartExit sensor T).comp hF)
  have hPath : ∀ᵐ p ∂N.restrict D,
      coincidenceStoppedOccupationPayoff sensor (T-s.val) cost (Read (restrictCentered s p)) ≤
        ∫⁻ r in Ioc (0 : ℝ) (T : ℝ), H (r,p) := by
    filter_upwards [ae_restrict_mem hD,ae_restrict_of_ae hPhysical,ae_restrict_of_ae hMajByPath]
      with p hp hP hMaj
    let τ := continuousChartExit sensor T (F p)
    have hSurv : s.val < τ := hp
    have hObs : canonicalReflectedPositions (restrictCentered s p) = shift s.val (F p) := by
      apply ContinuousMap.ext
      intro t
      exact (hP ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩).symm
    have hExit := continuousChartExit_shift_eq sensor (F p) hSurv
    let L : ℝ≥0 := τ-s.val
    have hAdd : MeasurePreserving (fun t : ℝ => (s.val : ℝ)+t) volume volume :=
      measurePreserving_add_left volume (s.val : ℝ)
    have hLE : s.val+L = τ := add_tsub_cancel_of_le hSurv.le
    have hLEreal : (s.val : ℝ)+(L : ℝ) = (τ : ℝ) := by exact_mod_cast hLE
    have hPre : (fun t : ℝ => (s.val : ℝ)+t) ⁻¹' Ioo (s.val : ℝ) (τ : ℝ) = Ioo 0 (L : ℝ) := by
      ext r
      rw [← hLEreal]
      constructor
      · intro h
        change (s.val : ℝ) < (s.val : ℝ)+r ∧ (s.val : ℝ)+r < (s.val : ℝ)+(L : ℝ) at h
        exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
      · intro h
        change (s.val : ℝ) < (s.val : ℝ)+r ∧ (s.val : ℝ)+r < (s.val : ℝ)+(L : ℝ)
        exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have hMap : ((volume : Measure ℝ).restrict (Ioo 0 (L : ℝ))).map
        (fun t : ℝ => (s.val : ℝ)+t) = volume.restrict (Ioo (s.val : ℝ) (τ : ℝ)) := by
      rw [← hPre,← Measure.restrict_map hAdd.measurable measurableSet_Ioo,hAdd.map_eq]
    have hτ : (τ : ℝ) ≤ (T : ℝ) := by exact_mod_cast continuousChartExit_le sensor T (F p)
    have hSub : Ioo (s.val : ℝ) (τ : ℝ) ⊆ Ioc (0 : ℝ) (T : ℝ) := fun r hr =>
      ⟨s.val.coe_nonneg.trans_lt hr.1,hr.2.le.trans hτ⟩
    have hMajW : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo (s.val : ℝ) (τ : ℝ)),
        r.toNNReal < τ → cost ((p (positiveTimeOfReal r)).1) ≤ H (r,p) :=
      hMaj.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl))
    have hMajE : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo 0 (L : ℝ)),
        ((s.val : ℝ)+r).toNNReal < τ → cost ((p (positiveTimeOfReal ((s.val : ℝ)+r))).1) ≤ H ((s.val : ℝ)+r,p) :=
      ae_of_ae_map hAdd.measurable.aemeasurable (hMap.symm ▸ hMajW)
    have hOn : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo 0 (L : ℝ)),
        cost (shift s.val (F p) r.toNNReal) ≤ H ((s.val : ℝ)+r,p) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,hMajE] with r hr hM
      have hrL : r.toNNReal < L := by
        exact_mod_cast (Real.coe_toNNReal r hr.1.le ▸ hr.2)
      let t : PositiveTime := ⟨s.val+r.toNNReal,
        s.property.trans_le (show s.val ≤ s.val+r.toNNReal from le_self_add)⟩
      have ht : t.val < τ := (add_lt_add_of_le_of_lt le_rfl hrL).trans_eq hLE
      have hPos : 0 < (s.val : ℝ)+r := add_pos_of_nonneg_of_pos s.val.coe_nonneg hr.1
      have hTime : positiveTimeOfReal ((s.val : ℝ)+r) = t := by
        apply Subtype.ext
        apply NNReal.eq
        simp only [positiveTimeOfReal_of_pos hPos,t,NNReal.coe_add,Real.coe_toNNReal _ hPos.le,
          Real.coe_toNNReal r hr.1.le]
      have hVal : ((s.val : ℝ)+r).toNNReal = t.val := by
        simpa only [positiveTimeOfReal_of_pos hPos] using congrArg Subtype.val hTime
      rw [hVal,hTime] at hM
      simpa only [shift_apply,← hP t] using hM ht
    have hHSection : Measurable (fun r : ℝ => H (r,p)) := hHm.comp measurable_prodMk_right
    change (∫⁻ r in Ioo 0 (continuousChartExit sensor (T-s.val)
      (canonicalReflectedPositions (restrictCentered s p)) : ℝ),
        cost (canonicalReflectedPositions (restrictCentered s p) r.toNNReal)) ≤ _
    rw [hObs,hExit]
    calc
      _ ≤ ∫⁻ r in Ioo 0 (L : ℝ), H ((s.val : ℝ)+r,p) := lintegral_mono_ae hOn
      _ = ∫⁻ r in Ioo (s.val : ℝ) (τ : ℝ), H (r,p) := by
        rw [← lintegral_map hHSection hAdd.measurable,hMap]
      _ ≤ ∫⁻ r in Ioc (0 : ℝ) (T : ℝ), H (r,p) := lintegral_mono_set hSub
  calc
    _ ≤ ∫⁻ p, (∫⁻ r in Ioc 0 (T : ℝ), H (r,p)) ∂N.restrict D := lintegral_mono_ae hPath
    _ ≤ ∫⁻ p, (∫⁻ r in Ioc 0 (T : ℝ), H (r,p)) ∂N := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ q, H q ∂B.prod N := (lintegral_prod_symm H hHm.aemeasurable).symm
    _ = _ := lintegral_congr_ae hG.ae_eq_mk.symm

/-- A uniform per-state constant and a stopped occupation bound yield
one delayed push bound in terms of the same global killed occupation,
independently of the chosen restart. -/
theorem lintegral_chartTerminal_push_excess_le_const_add_killed
    {A : Type*} [MeasurableSpace A] (N : Measure Tail) [IsProbabilityMeasure N]
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (hT : 0 < T) (F : Tail → PP)
    (hF : Measurable F) (hInit : ∀ p, 0 < sensor (F p 0))
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (s : PositiveTime) (J : Kernel A Path) (Z : Tail → A) (hZ : Measurable Z)
    (lower : Bool) (i : ι) (hMono : ∀ᵐ p ∂N, Monotone (fun t : PositiveTime => physicalPushValue lower i (p t)))
    (C : ℝ≥0∞) (cost : Pair → ℝ≥0∞) (hCost : Measurable cost)
    (G : ℝ × Tail → ℝ≥0∞)
    (hG : AEMeasurable G ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N))
    (hMajor : ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N),
      q.1.toNNReal < continuousChartExit sensor T (F q.2) → cost ((q.2 (positiveTimeOfReal q.1)).1) ≤ G q) :
    let terminal := coincidenceChartTerminalTime sensor T hT F hInit
    let D : Set Tail := {p | s.val < (terminal p).val}
    let ν := (N.restrict D).map Z
    (((N.restrict D).map (restrictCentered s)).map Read = (J ∘ₘ ν).map Read) →
    (∀ᵐ z ∂ν, (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-s.val) lower i (Read p) ∂J z) ≤
      C + ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-s.val) cost (Read p) ∂J z) →
    (∫⁻ p, ENNReal.ofReal (physicalPushValue lower i (p (terminal p)) - physicalPushValue lower i (p s)) ∂N) ≤
      C + ∫⁻ q, G q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N) := by
  intro terminal D ν hLaw hBound
  let occ := coincidenceStoppedOccupationPayoff sensor (T-s.val) cost
  have hOcc := measurable_coincidenceStoppedOccupationPayoff sensor (T-s.val) cost hCost
  have hMass : ν univ ≤ 1 := by
    rw [show ν = (N.restrict D).map Z from rfl,Measure.map_apply hZ MeasurableSet.univ,preimage_univ]
    exact Measure.restrict_le_self (s := D) univ |>.trans (by simp)
  have hShift := lintegral_canonicalReflectedPositionPushPaths_of_map_eq (N.restrict D) (restrictCentered s)
    (measurable_restrictCentered s) ν J hLaw occ hOcc
  have hIntegral := lintegral_stoppedOccupation_le_global_killed N sensor T hT F hF hInit hPhysical
    s cost G hG hMajor
  rw [lintegral_chartTerminal_push_excess_eq_restart_mixture N sensor T hT F hF hInit hPhysical s J Z
    lower i hMono hLaw]
  refine (lintegral_mono_ae hBound).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,← hShift]
  have hConst : C * ν univ ≤ C := calc
    _ ≤ C*1 := by gcongr
    _ = C := mul_one _
  exact add_le_add hConst hIntegral

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
