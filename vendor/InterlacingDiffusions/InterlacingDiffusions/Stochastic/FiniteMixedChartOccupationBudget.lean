module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartLowerChart
public import InterlacingDiffusions.Stochastic.FiniteMixedCoincidenceChartFamily
public import InterlacingDiffusions.Stochastic.PositiveTimeChartMeasurability
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations

/-! A local normalized fibre estimate and the surviving upper inverse-gap
occupation give the time budget for each separate middle regulator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open ContinuousPathHorizon

variable {m : ℕ} [NeZero m]
local notation "Iₘ" => Fin m
local notation "Row" => Iₘ → ℝ
local notation "Pair" => Row × Row
local notation "Tail" => C(PositiveTime,Pair)
local notation "Full" => C(PositiveTime,ReflectedPathValues Iₘ Iₘ)
local notation "Xread" => (⟨Prod.fst,continuous_fst⟩ : C(Pair,Row))
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- Actual upper chart gate, evaluated only on positive physical times. -/
def finiteMixedUpperChartMask (r s t : ℝ) : Set Tail :=
  puncturedChartSurvivalReal Xread (interiorStrictChamber (Ioo r s) m) t

/-- Literal physical adjacent inverse gap on the surviving upper chart. -/
def finiteMixedUpperChartInverseGap (r s : ℝ) (i j : Iₘ) (t : ℝ) (p : Tail) : ℝ :=
  (finiteMixedUpperChartMask r s t).indicator
    (fun q => ((q (positiveTimeOfReal t)).1 j-(q (positiveTimeOfReal t)).1 i)⁻¹) p

omit [NeZero m] in
theorem measurable_finiteMixedUpperChartInverseGap (r s : ℝ) (i j : Iₘ) :
    Measurable (fun q : ℝ × Tail => finiteMixedUpperChartInverseGap r s i j q.1 q.2) := by
  let f (q : ℝ × Tail) := (q.2 (positiveTimeOfReal q.1)).1
  have hf : Measurable f := measurable_fst.comp
    (measurable_positiveTime_eval.comp ((measurable_positiveTimeOfReal.comp measurable_fst).prodMk measurable_snd))
  let D : Set (ℝ × Tail) := {q | q.2 ∈ finiteMixedUpperChartMask r s q.1}
  have hD : MeasurableSet D := measurableSet_puncturedChartSurvivalReal Xread
    (isOpen_interiorStrictChamber isOpen_Ioo m)
  let F (q : ℝ × Tail) := ((f q j)-(f q i))⁻¹
  have hF : Measurable F := (((measurable_pi_apply j).comp hf).sub
    ((measurable_pi_apply i).comp hf)).inv
  have he : (fun q : ℝ × Tail => finiteMixedUpperChartInverseGap r s i j q.1 q.2) =
      D.indicator F := by
    funext q
    by_cases hq : q ∈ D
    · have hq' : q.2 ∈ finiteMixedUpperChartMask r s q.1 := hq
      simp only [finiteMixedUpperChartInverseGap,indicator_of_mem hq,indicator_of_mem hq',F,f]
    · have hq' : q.2 ∉ finiteMixedUpperChartMask r s q.1 := hq
      simp only [finiteMixedUpperChartInverseGap,indicator_of_notMem hq,indicator_of_notMem hq']
  rw [he]
  exact hF.indicator hD

variable {l u : ℝ}
local notation "Live" => interlacingLiveSet {v : Pair | equalInterlaces v.1 v.2} (Ioo l u) (Ioo l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) m
local notation "Small[" r "," s "," t "]" => (puncturedChartSurvival Xread (interiorStrictChamber (Ioo r s) m) t)

omit [NeZero m] in
/-- Direct Gibbs integration on the smaller upper chart uses the
surviving inverse-gap moment from any larger physical chart. -/
theorem lintegral_finiteMixed_upper_chart_cost_le_of_fibre
    (Λ : Kernel Xi Live) (xRef : Xi) (zRef : Live)
    (joint : Measure Tail) (t : PositiveTime)
    (hRead : (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (r s r' s' : ℝ) (hInside : Ioo r s ⊆ Ioo r' s')
    (hPhysical : Ioo r s ⊆ Ioo l u)
    (cost : Pair → ℝ≥0∞)
    (hGibbs : (∫⁻ p in Small[r,s,t], cost (observationIn zRef id (p t)).val ∂joint) =
      ∫⁻ p in Small[r,s,t], (∫⁻ z, cost z.val ∂Λ (observationIn xRef id (p t).1)) ∂joint)
    (i j : Iₘ) (C : ℝ≥0∞)
    (hFibre : ∀ x : Xi, x.val ∈ interiorStrictChamber (Ioo r s) m →
      (∫⁻ z, cost z.val ∂Λ x) ≤ C * ENNReal.ofReal ((x.val j-x.val i)⁻¹)) :
    (∫⁻ p in Small[r,s,t], cost (p t) ∂joint) ≤
      ∫⁻ p in Small[r',s',t], C * ENNReal.ofReal (((p t).1 j-(p t).1 i)⁻¹) ∂joint := by
  have hS : MeasurableSet Small[r,s,t] := by
    exact (measurableSet_puncturedChartSurvival Xread (isOpen_interiorStrictChamber isOpen_Ioo m)).preimage
      (measurable_const.prodMk measurable_id)
  have he : (∫⁻ p in Small[r,s,t], cost (p t) ∂joint) =
      ∫⁻ p in Small[r,s,t], cost (observationIn zRef id (p t)).val ∂joint := by
    apply lintegral_congr_ae
    exact (ae_restrict_of_ae hRead).mono fun _ hp => congrArg cost hp.symm
  rw [he,hGibbs]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set ?_)
  · filter_upwards [ae_restrict_mem hS] with p hp
    have hx : (p t).1 ∈ interiorStrictChamber (Ioo r s) m := hp t le_rfl
    let x : Xi := ⟨(p t).1,hx.1,fun a => hPhysical (hx.2 a)⟩
    have hx' : observationIn xRef id (p t).1 = x := Subtype.ext
      (observationIn_coe_of_mem xRef id (p t).1 x.property)
    rw [hx']
    exact hFibre x hx
  · intro p hp v hv
    exact ⟨(hp v hv).1,fun a => hInside ((hp v hv).2 a)⟩

/-- Lift the chart-integral bound to the actual full positive record.
Raw attached positions define the upper gate through time zero, and the
punctured upper law supplies the same bound on each elapsed shell. -/
theorem exists_finiteMixed_stopped_chart_cost_majorants
    (N : Measure Full) [IsProbabilityMeasure N] (joint : Measure Tail)
    (hProject : N.map positiveTimeReflectedPositions = joint)
    (F : Full → C(ℝ≥0,Pair)) (hF : Measurable F)
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (hStrict : ∀ᵐ p ∂N, ∀ t : PositiveTime, StrictMono (p t).1.1)
    (r s r' s' : ℝ) (hInitial : ∀ᵐ p ∂N, 0 < finiteMixedUpperChartSensor r s (F p 0))
    (T : ℝ≥0) (i j : Iₘ) (C : ℝ≥0∞) (hC : C < ∞)
    (cost : ℕ → Pair → ℝ≥0∞) (hCost : ∀ n, Measurable (cost n))
    (hGap : Integrable (fun q : ℝ × Tail => finiteMixedUpperChartInverseGap r' s' i j q.1 q.2)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod joint))
    (hSection : ∀ n (t : PositiveTime),
      (∫⁻ p in Small[r,s,t], cost n (p t) ∂joint) ≤
        ∫⁻ p in Small[r',s',t], C * ENNReal.ofReal (((p t).1 j-(p t).1 i)⁻¹) ∂joint) :
    ∃ (G : ℕ → ℝ × Full → ℝ≥0∞) (H : ℝ × Full → ℝ≥0∞), (∀ n, Measurable (G n)) ∧
      (∀ n p (t : ℝ), 0 < t → t ≤ (T : ℝ) →
        (∀ v ≤ t.toNNReal, 0 < finiteMixedUpperChartSensor r s (F p v)) →
        cost n (F p t.toNNReal) ≤ G n (t,p)) ∧
      (∫⁻ q, H q ∂((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod N)) < ∞ ∧
      ∀ n (a b : ℝ), (∫⁻ q, G n q ∂((volume.restrict (Ioc a b)).prod N))
        ≤ ∫⁻ q, H q ∂((volume.restrict (Ioc a b)).prod N) := by
  let B := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))
  let sensor := finiteMixedUpperChartSensor (m := m) r s
  let cap := T+1
  let τ (p : Full) := continuousChartExit sensor cap (F p)
  let D : Set (ℝ × Full) := {q | q.1 ∈ Ioc (0 : ℝ) (T : ℝ) ∧ q.1.toNNReal < τ q.2}
  let G (n : ℕ) := D.indicator (fun q => cost n (F q.2 q.1.toNNReal))
  let W (q : ℝ × Full) := finiteMixedUpperChartInverseGap r' s' i j q.1 (positiveTimeReflectedPositions q.2)
  let H (q : ℝ × Full) := C * ENNReal.ofReal (W q)
  have hτ : Measurable τ := (measurable_continuousChartExit sensor cap).comp hF
  have hTime : Measurable (fun q : ℝ × Full => q.1.toNNReal) :=
    continuous_real_toNNReal.measurable.comp measurable_fst
  have hClock : Measurable (fun q : ℝ × Full => τ q.2) := hτ.comp measurable_snd
  have hLess : MeasurableSet {q : ℝ × Full | q.1.toNNReal < τ q.2} :=
    measurableSet_lt hTime hClock
  have hD : MeasurableSet D := (measurable_fst measurableSet_Ioc).inter hLess
  have hG (n : ℕ) : Measurable (G n) :=
    ((hCost n).comp (continuous_eval.measurable.comp ((hF.comp measurable_snd).prodMk
      (continuous_real_toNNReal.measurable.comp measurable_fst)))).indicator hD
  have hW : Measurable W := (measurable_finiteMixedUpperChartInverseGap r' s' i j).comp
    (measurable_fst.prodMk (measurable_positiveTimeReflectedPositions.comp measurable_snd))
  have hH : Measurable H := measurable_const.mul hW.ennreal_ofReal
  refine ⟨G,H,hG,?_,?_,?_⟩
  · intro n p t ht0 ht hp
    have htN : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht
    have htCap : t.toNNReal < cap := htN.trans_lt (by simp [cap])
    have hLive := (continuousChartExit_survives_iff sensor htCap (F p)).mpr hp
    have hpD : (t,p) ∈ D := ⟨⟨ht0,ht⟩,hLive⟩
    unfold G
    rw [indicator_of_mem hpD]
  · have hIW : Integrable W (B.prod N) := integrable_timeCost_comp_positiveTimeReflectedPositions N B
      joint hProject (fun q => finiteMixedUpperChartInverseGap r' s' i j q.1 q.2) hGap
    rw [show H = fun q => C * ENNReal.ofReal (W q) from rfl, lintegral_const_mul _ hW.ennreal_ofReal]
    have habs : (∫⁻ q, ENNReal.ofReal |W q| ∂B.prod N) < ∞ := by
      simpa [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm W).mp hIW.hasFiniteIntegral
    exact ENNReal.mul_lt_top hC (lt_of_le_of_lt
      (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (le_abs_self (W q))) habs)
  · intro n a b
    rw [lintegral_prod _ (hG n).aemeasurable,lintegral_prod _ hH.aemeasurable]
    apply lintegral_mono
    intro t
    change (∫⁻ p, G n (t,p) ∂N) ≤ ∫⁻ p, H (t,p) ∂N
    by_cases hWindow : t ∈ Ioc (0 : ℝ) (T : ℝ)
    · let vt := positiveTimeOfReal t
      have hv : vt.val = t.toNNReal := by simp [vt,positiveTimeOfReal_of_pos hWindow.1]
      have htN : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hWindow.2
      have htCap : t.toNNReal < cap := htN.trans_lt (by simp [cap])
      let Pview (p : Full) := positiveTimeReflectedPositions p
      let payoff (p : Tail) := Small[r,s,vt].indicator (fun q => cost n (q vt)) p
      let payoff' (p : Tail) := Small[r',s',vt].indicator
        (fun q => C*ENNReal.ofReal (((q vt).1 j-(q vt).1 i)⁻¹)) p
      have hMask (r s : ℝ) : MeasurableSet Small[r,s,vt] :=
        (measurableSet_puncturedChartSurvival Xread (isOpen_interiorStrictChamber isOpen_Ioo m)).preimage
          (measurable_const.prodMk measurable_id)
      have hpM : Measurable payoff := ((hCost n).comp (ContinuousMap.measurable_eval vt)).indicator (hMask r s)
      have hRow : Measurable (fun p : Tail => (p vt).1) :=
        measurable_fst.comp (ContinuousMap.measurable_eval vt)
      have hGapM : Measurable (fun p : Tail => ((p vt).1 j-(p vt).1 i)⁻¹) :=
        (((measurable_pi_apply j).comp hRow).sub ((measurable_pi_apply i).comp hRow)).inv
      have hp'M : Measurable payoff' :=
        (measurable_const.mul hGapM.ennreal_ofReal).indicator (hMask r' s')
      have hEq : (fun p => G n (t,p)) =ᵐ[N] payoff ∘ Pview := by
        filter_upwards [hPhysical,hStrict,hInitial] with p hp hs h₀
        have hEvent : (t,p) ∈ D ↔ Pview p ∈ Small[r,s,vt] := by
          change (t ∈ Ioc (0 : ℝ) (T : ℝ) ∧ t.toNNReal < τ p) ↔ _
          rw [and_iff_right hWindow,continuousChartExit_survives_iff sensor htCap]
          constructor
          · intro ha v hv'
            refine ⟨hs v,?_⟩
            have he := (finiteMixedUpperChartSensor_pos_iff r s (F p v.val)).mp (ha _ (hv'.trans_eq hv))
            change ∀ z, (p v).1.1 z ∈ Ioo r s
            simpa only [hp v] using he
          · intro ha v hv'
            by_cases h0 : v = 0
            · simpa only [h0] using h₀
            · have hv0 : 0 < v := pos_iff_ne_zero.mpr h0
              let v' : PositiveTime := ⟨v,hv0⟩
              apply (finiteMixedUpperChartSensor_pos_iff r s (F p v)).mpr
              rw [← show v'.val = v from rfl,hp v']
              exact (ha v' (hv'.trans_eq hv.symm)).2
        by_cases hpD : (t,p) ∈ D
        · simp only [G,indicator_of_mem hpD,Function.comp_apply,payoff,indicator_of_mem (hEvent.mp hpD),Pview]
          rw [← hv,hp vt]
          rfl
        · simp only [G,indicator_of_notMem hpD,Function.comp_apply,payoff,indicator_of_notMem (hEvent.not.mp hpD)]
      have hEq' : (fun p => H (t,p)) = payoff' ∘ Pview := by
        funext p
        by_cases hp : Pview p ∈ Small[r',s',vt]
        · have hm : Pview p ∈ finiteMixedUpperChartMask r' s' t := ⟨hWindow.1,hp⟩
          simp only [H,W,finiteMixedUpperChartInverseGap,indicator_of_mem hm,Function.comp_apply,payoff',
            indicator_of_mem hp,Pview,vt]
        · have hm : Pview p ∉ finiteMixedUpperChartMask r' s' t := fun h => hp h.2
          simp only [H,W,finiteMixedUpperChartInverseGap,indicator_of_notMem hm,ENNReal.ofReal_zero,mul_zero,
            Function.comp_apply,payoff',indicator_of_notMem hp,Pview]
      rw [lintegral_congr_ae hEq,hEq']
      change (∫⁻ p, payoff (Pview p) ∂N) ≤ ∫⁻ p, payoff' (Pview p) ∂N
      rw [← lintegral_map hpM measurable_positiveTimeReflectedPositions,
        ← lintegral_map hp'M measurable_positiveTimeReflectedPositions,hProject]
      change (∫⁻ p, Small[r,s,vt].indicator (fun q => cost n (q vt)) p ∂joint) ≤
        ∫⁻ p, Small[r',s',vt].indicator (fun q => C*ENNReal.ofReal (((q vt).1 j-(q vt).1 i)⁻¹)) p ∂joint
      rw [lintegral_indicator (hMask r s),lintegral_indicator (hMask r' s')]
      exact hSection n vt
    · have hz : ∀ p, G n (t,p) = 0 := fun p => indicator_of_notMem (fun h => hWindow h.1) _
      rw [show (fun p => G n (t,p)) = fun _ => 0 from funext hz,lintegral_zero]
      exact bot_le

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
