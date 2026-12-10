module

public import InterlacingDiffusions.Analysis.ScalarDiffusionClock
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightSuppliedSystem
public import InterlacingDiffusions.Stochastic.PredeathClosedExit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWallCorollaries

/-! Same-basis comparison at the actual physical-left and lower-gap
cutoffs. Lower right reflection remains part of the live equation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (C : SourceConstruction B hB ℱ hBa hind a b d I wall x y)
  (S : SuppliedRightReflectedGreaterY P B hB ℱ hBa hind a b d I wall x y)
  (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
  (Ld : ℝ≥0) (hd : LipschitzOnWith Ld d I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

local notation "E" => C.exhaustion
local notation "δ" => C.upper.delta
local notation "T" => scalarInteriorHorizon
local notation "κ" => fun j => clock C.lowerRow (δ j) ((E).cutoff j) (T j)
local notation "Row" => Fin (n+1) → ℝ

private theorem rightLowerSensor_escape {Y : ℝ≥0 → Row} {l η : ℝ} (hl : l ∈ I) (hη : 0 < η)
    {r : ℝ≥0} (hr : 0 < r) (hTrace : IsRightReflectedLowerDeathTrace I Y r) :
    ∃ s < r, ∀ t ∈ Ioo s r, min (1-adjacentGapControl η (Y t))
      (regularWallVectorSensor (fun _ : Fin (n+1) => false) (fun _ => true) l wall (Y t)) ≤ 0 := by
  rcases hTrace with ⟨i,e,he,hLim⟩ | ⟨i,hLim⟩
  · have hh := hLim.eventually (Iio_mem_nhds (he l hl))
    obtain ⟨s,hs,hOut⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hr).mp hh
    refine ⟨s,hs,fun t ht => min_le_iff.mpr (Or.inr (le_of_not_gt fun h => ?_))⟩
    exact (not_lt_of_ge (regularWallVectorSensor_pos_iff.mp h i |>.1 rfl).le)
      (EReal.coe_lt_coe_iff.mp (hOut ht))
  · have hh := hLim.eventually (Iio_mem_nhds hη)
    obtain ⟨s,hs,hOut⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hr).mp hh
    refine ⟨s,hs,fun t ht => min_le_iff.mpr (Or.inl ?_)⟩
    exact sub_nonpos.mpr ((adjacentGapControl_properties η hη (Y t)).2.2.1 i (hOut ht).le)

include Rd Dd hd hNull in
/-- The supplied lower equations agree with the actual reflected
reference through each physical-left and gap cutoff. -/
theorem suppliedRightLowerStages_agree (j : ℕ) :
    ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ κ j ω, S.lower t ω = C.lowerRow.path t ω := by
  let φ (v : Row) := min (1-adjacentGapControl (δ j) v)
    (regularWallVectorSensor (fun _ : Fin (n+1) => false) (fun _ => true) ((E).cutoff j) wall v)
  let p (t : ℝ≥0) (ω : Ω) := φ (S.lower t ω)
  let qR := sensor C.lowerRow (δ j) ((E).cutoff j)
  have hφ : Continuous φ := (continuous_const.sub (adjacentGapControl_continuous _)).min
    (regularWallVectorSensor_continuous _ _ _ _)
  let s := predeathClippedSensor S.lifetime p
  have hp : StronglyAdapted ℱ p := fun t => hφ.comp_stronglyMeasurable (S.lower_adapted t)
  have hCutMem : (E).cutoff j ∈ I := (E).inside j ⟨le_rfl,(E).wall_gap j⟩
  have hEscape : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, S.lifetime ω = (r : WithTop ℝ≥0) →
      ∃ v < r, ∀ t ∈ Ioo v r, p t ω ≤ 0 := by
    filter_upwards [S.lower_death] with ω h r hr
    exact rightLowerSensor_escape hCutMem (C.upper.delta_pos j) (h r hr).1 (h r hr).2
  have hCont : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      ContinuousAt (p · ω) t := S.lower_live.mono fun _ hy t ht => hφ.continuousAt.comp (hy t ht).2.2
  obtain ⟨Q,hQa,hQeq,hRL⟩ := exists_repaired_predeathClosedExitSensor ℱ hNull
    S.lifetime S.lifetime_isStoppingTime p hp hCont hEscape (T j)
  let q (t : ℝ≥0) (ω : Ω) := Q ω t
  let r := boundedClosedExitTime q (T j)
  have hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ q hQa (fun ω => (Q ω).continuous) (T j)
  obtain ⟨V,hV⟩ := S.lower_prefix r hr ⟨T j,boundedClosedExitTime_le q _⟩ hRL
  have hLeft (i : Fin (n+1)) : (E).cutoff j < y i := (C.lowerFamily i).initial_gap j
    (Classical.choice (nonempty_of_isProbabilityMeasure P))
  have hVD (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ r ω, (V i).path t ω ∈ Icc ((E).cutoff j) wall := by
    filter_upwards [(V i).continuous_path,hV,hQeq,hRL,S.lower_live,S.lower_initial] with ω hvc hv hq hl hLive h0 t ht
    have hy : S.lower t ω i ∈ insert wall I := (hLive t ((WithTop.coe_le_coe.mpr ht).trans_lt hl)).1 i
    constructor
    · by_cases hr0 : r ω = 0
      · have ht0 : t = 0 := le_antisymm (ht.trans_eq hr0) bot_le
        rw [ht0,hv 0 bot_le i,h0]
        exact (hLeft i).le
      have hm : MapsTo (fun z : ℝ≥0 => (V i).path z ω) (Ico 0 (r ω)) (Ici ((E).cutoff j)) := by
        intro z hz
        have hp : 0 < p z ω := by
          have hpos := boundedClosedExitTime_before q (T j) ω z hz.2
          have hAlive := (WithTop.coe_le_coe.mpr hz.2.le).trans_lt hl
          rw [show q z ω = s z ω from hq z] at hpos
          simpa only [s,predeathClippedSensor,ite_eq_left hAlive,lt_max_iff,lt_irrefl,false_or] using hpos
        have hx := regularWallVectorSensor_pos_iff.mp (lt_min_iff.mp hp).2 i
        change (E).cutoff j ≤ (V i).path z ω
        rw [hv z hz.2.le i]
        exact (hx.1 rfl).le
      apply hm.closure_left hvc isClosed_Ici
      rw [closure_Ico (Ne.symm hr0)]
      exact ⟨zero_le,ht⟩
    · rw [hv t ht i]
      rcases mem_insert_iff.mp hy with hw | hw
      · exact hw.le
      · exact ((E).strict_side_of_mem Rd.ordConnected Dd.endpoint_outside hw).le
  let qq (t : ℝ≥0) (ω : Ω) := min (qR t ω) (q t ω)
  let η := boundedClosedExitTime qq (T j)
  have hη (ω : Ω) : η ω = min (κ j ω) (r ω) := by
    simpa only [η,qq,r,clock,qR,min_self] using
      boundedClosedExitTime_min_sensor_horizon qR q (T j) (T j) ω
  have hκ (ω : Ω) : η ω ≤ κ j ω := (hη ω).trans_le (min_le_left _ _)
  have hηr (ω : Ω) : η ω ≤ r ω := (hη ω).trans_le (min_le_right _ _)
  have hqqa : StronglyAdapted ℱ qq := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      ((sensor_adapted C.lowerRow (δ j) ((E).cutoff j) t).prodMk (hQa t))
  have hqqc : ∀ᵐ ω ∂P, Continuous (qq · ω) := Eventually.of_forall fun ω =>
    (sensor_continuous C.lowerRow (δ j) ((E).cutoff j) ω).min (Q ω).continuous
  obtain ⟨K,hL,_,hN⟩ := exists_closed_coefficients Rd Dd E j Ld hd
  have hLeft' : ∀ j ω i, (E).cutoff j ≤ (fun _ : Ω => y) ω i := fun j ω i =>
    ((C.lowerFamily i).initial_gap j ω).le
  have hSide : ∀ z ∈ I, z < wall := fun _ hz => (E).strict_side_of_mem Rd.ordConnected Dd.endpoint_outside hz
  have hEach (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, C.lowerRow.path t ω i = (V i).path t ω := by
    let U := lowerOneWallEquation C.lowerFamily C.lowerRow C.lower_eq δ j i
    let U' := U.restrictPrefix η (Eventually.of_forall hκ)
    let V' := (V i).restrictPrefix η (Eventually.of_forall hηr)
    have hUP : ∀ᵐ ω ∂P, ∀ t ≤ η ω, U'.path t ω = C.lowerRow.path t ω i := by
      filter_upwards [lowerOneWallEquation_path C.lowerFamily C.lowerRow C.lower_eq δ] with ω h t ht
      exact h j i t (ht.trans (hκ ω))
    have hUD : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → U'.path t ω ∈ Icc ((E).cutoff j) wall := by
      filter_upwards [hUP] with ω h t ht
      rw [h t ht]
      exact domain_through C.lowerRow (C.upper.delta_pos j) (fun _ => C.upper.gap j) (hLeft' j)
        hSide _ ω t (ht.trans (hκ ω)) i
    have hV' : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → V'.path t ω ∈ Icc ((E).cutoff j) wall :=
      (hVD i).mono fun ω h t ht => h t (ht.trans (hηr ω))
    have h₀ : U'.path 0 =ᵐ[P] V'.path 0 := by
      filter_upwards [hUP,hV,S.lower_initial] with ω hu hv h0
      change U'.path 0 ω = (V i).path 0 ω
      rw [hu 0 bot_le,C.lowerRow.initial,hv 0 bot_le i,h0]
    have hEq := U'.pathwise_unique_of_cutoff_eq V' qq (T j) rfl hqqa hqqc
      scalarLinearYWModulus K (fun z hz z' hz' _ => hN z hz z' hz') hUD hV' Ld hL h₀
    filter_upwards [hEq,hUP] with ω h hu t ht
    exact (hu t ht).symm.trans (h t ht)
  filter_upwards [ae_all_iff.mpr hEach,hV,hRL,hQeq] with ω he hv hLive hq
  have hRow (t : ℝ≥0) (ht : t ≤ min (κ j ω) (r ω)) : C.lowerRow.path t ω = S.lower t ω := by
    have ht' : t ≤ η ω := ht.trans_eq (hη ω).symm
    exact funext fun i => (he i t ht').trans (hv t (ht'.trans (hηr ω)) i)
  have hSigns (t : ℝ≥0) (ht : t ≤ min (κ j ω) (r ω)) : qR t ω ≤ 0 ↔ q t ω ≤ 0 := by
    have hAlive : (t : WithTop ℝ≥0) < S.lifetime ω :=
      (WithTop.coe_le_coe.mpr (ht.trans (min_le_right _ _))).trans_lt hLive
    rw [show q t ω = s t ω from hq t]
    simp only [s,predeathClippedSensor,ite_eq_left hAlive,max_le_iff,le_rfl,true_and]
    change φ (C.lowerRow.path t ω) ≤ 0 ↔ φ (S.lower t ω) ≤ 0
    rw [hRow t ht]
  have hClock : κ j ω = r ω := boundedClosedExitTime_eq_of_nonpos_overlap qR q (T j) ω
    (sensor_continuous C.lowerRow _ _ ω) (Q ω).continuous hSigns
  refine ⟨(WithTop.coe_eq_coe.mpr hClock).trans_lt hLive,fun t ht => ?_⟩
  exact (hRow t (le_min ht (ht.trans_eq hClock))).symm

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
