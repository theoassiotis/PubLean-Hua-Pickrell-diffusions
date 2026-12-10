module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftCompactStage
public import InterlacingDiffusions.Stochastic.DualInterlacingLifetime
public import InterlacingDiffusions.Stochastic.OneWallEndpointTrace
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistency

/-! The lower stage process agrees with the genuine one-wall scalar law
on the same Brownian basis. The ranked lifetime is the first collision
or opposite endpoint absorption. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1250000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P}

namespace LowerPrefix

variable {σ d : ℝ → ℝ} {wall yCut : ℝ} {T : ℝ≥0} {y : Fin (n+1) → ℝ}
  (L : LowerPrefix (P := P) (B := B) (hB := hB) (ℱ := ℱ) (hBa := hBa) (hind := hind)
    σ d wall yCut T y)

def coordinateClock (i : Fin (n+1)) : Ω → ℝ≥0 :=
  boundedClosedExitTime (fun t ω => yCut-L.raw t ω i) T

/-- The compact lower right push vanishes through the scalar first
artificial hit as well as through the smaller ranked stage. -/
theorem upper_push_zero_through_coordinateClock (i : Fin (n+1)) :
    ∀ᵐ ω ∂P, ∀ t ≤ L.coordinateClock i ω, (L.equation i).upperPush ω t = 0 := by
  let S := L.equation i
  filter_upwards [S.upper_contact,S.continuous_upper,S.upper_zero] with ω hc hC h0 t ht
  have htT := ht.trans (boundedClosedExitTime_le _ _ _)
  apply regulator_zero_through_of_no_contact _ hC h0 htT hc
  intro s hs hS
  have h := boundedClosedExitTime_before (fun t ω => yCut-L.raw t ω i) T ω s (hs.trans_le ht)
  change L.raw s ω i = yCut at hS
  rw [hS,sub_self] at h
  exact (lt_irrefl 0) h

/-- The actual common lower stage stops at the earliest scalar
artificial right hit, the gap cutoff, or the time cap. -/
theorem lowerClock_eq_min_coordinate (δ : ℝ) (ω : Ω) :
    lowerClock L.raw δ yCut T ω =
      min (Finset.univ.inf' Finset.univ_nonempty (fun i => L.coordinateClock i ω))
        (interlacingGapExit δ L.raw T ω) := by
  let q (t : ℝ≥0) (ω : Ω) :=
    Finset.univ.inf' Finset.univ_nonempty (fun i => yCut-L.raw t ω i)
  let κ := Finset.univ.inf' Finset.univ_nonempty (fun i => L.coordinateClock i ω)
  have hκ : κ = boundedClosedExitTime q T ω := by
    apply le_antisymm
    · apply le_csInf ⟨T,Or.inr (mem_singleton _)⟩
      rintro r (⟨hr,hs⟩ | rfl)
      · obtain ⟨i,_,hi⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp hs
        apply (Finset.inf'_le _ (Finset.mem_univ i)).trans
        apply csInf_le ⟨0,fun _ _ => bot_le⟩
        exact Or.inl ⟨hr,hi⟩
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n+1)))).trans (boundedClosedExitTime_le _ _ _)
    · apply (Finset.le_inf'_iff Finset.univ_nonempty _).mpr
      intro i _
      exact yw_closed_exit_antitone_sensor _ _ _ ω (fun t => Finset.inf'_le _ (Finset.mem_univ i))
  change boundedClosedExitTime (fun t ω => min (q t ω) (interlacingGapSensor δ L.raw t ω)) T ω =
    min κ (interlacingGapExit δ L.raw T ω)
  rw [hκ]
  simpa only [interlacingGapExit,min_self] using
    boundedClosedExitTime_min_sensor_horizon q (interlacingGapSensor δ L.raw) T T ω

/-- The compact lower Picard equations and any actual one-wall
scalar source solution on the same chart agree through the scalar
artificial hit. Both clocks and the physical push agree. -/
theorem agrees_scalarOneWall (i : Fin (n+1))
    (F : CompactScalarOneWallSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ d true wall yCut
      (fun _ => y i))
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ) (K Ly : ℝ≥0)
    (hNoise : ∀ x ∈ Icc wall yCut, ∀ z ∈ Icc wall yCut, x ≠ z →
      (σ x-σ z)^2 ≤ (K : ℝ)*ρ |x-z|)
    (hDrift : LipschitzOnWith Ly d (Icc wall yCut)) :
    let Y₀ := fun (t : ℝ≥0) (ω : Ω) => F.path ω t
    let κ := compactScalarOneWallExit true wall yCut Y₀ T
    ∀ᵐ ω ∂P, κ ω = L.coordinateClock i ω ∧
      ∀ t ≤ κ ω, Y₀ t ω = L.raw t ω i ∧ F.push ω t = (L.equation i).lowerPush ω t := by
  let Y₀ := fun (t : ℝ≥0) (ω : Ω) => F.path ω t
  let κ := compactScalarOneWallExit true wall yCut Y₀ T
  let q := halfLineSensor false yCut Y₀
  have hRaw : κ = boundedClosedExitTime q T := rfl
  obtain ⟨A,hA,hK⟩ := F.prefix_equation T
  have hDom : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, A.path t ω ∈ Icc wall yCut := by
    filter_upwards [F.wall_bound] with ω hW t ht
    rw [hA]
    apply compactScalarOneWallExit_prefix_mem true wall yCut (F.path ω).continuous _ hW ht
    rw [show Y₀ 0 ω = y i from F.initial ω,← L.initial i ω]
    exact L.domain i ω 0
  let S : ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ d
      (fun _ => ContinuousMap.const _ wall) (fun _ => ContinuousMap.const _ yCut)
      (boundedClosedExitTime q T) :=
    A.toTwoWall (fun _ => ContinuousMap.const _ wall) (fun _ => ContinuousMap.const _ yCut)
      (hDom.mono fun _ h t ht => (h t ht).1) (hDom.mono fun _ h t ht => (h t ht).2)
  have hInit : S.path 0 =ᵐ[P] (L.equation i).path 0 := Eventually.of_forall fun ω => by
    change A.path 0 ω = _
    rw [hA]
    exact (F.initial ω).trans (L.initial i ω).symm
  have hqc (ω : Ω) : Continuous (q · ω) :=
    halfLineSensor_continuous false yCut Y₀ ω (F.path ω).continuous
  have hMatch := S.path_net_consistent (L.equation i)
    (Eventually.of_forall fun ω => boundedClosedExitTime_le _ _ ω)
    (halfLineSensor_stronglyAdapted F.adapted _ _) (Eventually.of_forall hqc)
    hρ K hNoise hDom (Eventually.of_forall fun ω t _ => L.domain i ω t) Ly hDrift hInit
  have hClock : ∀ᵐ ω ∂P, κ ω = L.coordinateClock i ω := by
    filter_upwards [hMatch] with ω hm
    apply scalar_closedExit_eq_of_shared_prefix q (fun t ω => yCut-L.raw t ω i) T ω
      (hqc ω) (continuous_const.sub (L.continuous i ω))
    intro t ht
    have hh : A.path t ω = L.raw t ω i := (hm t (ht.trans (min_le_left _ _))).1
    rw [hA] at hh
    change yCut-Y₀ t ω = yCut-L.raw t ω i
    exact congrArg (fun z : ℝ => yCut-z) hh
  filter_upwards [hMatch,hClock,L.upper_push_zero_through_coordinateClock i]
    with ω hm hc hz
  refine ⟨hc,?_⟩
  intro t ht
  have h := hm t ht
  have hp : A.path t ω = L.raw t ω i := h.1
  rw [hA] at hp
  have hk : A.push ω t - (0 : ℝ) = (L.equation i).lowerPush ω t - (L.equation i).upperPush ω t := h.2
  rw [hK,sub_zero,hz t (hc ▸ ht),sub_zero] at hk
  exact ⟨hp,hk⟩

end LowerPrefix

namespace LowerFamily
variable {σ d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {y : Fin (n+1) → ℝ}
  {E : ScalarOneWallExhaustion I true wall}
  (F : ∀ i, ScalarOneWallFamily P (B i) (hB i) ℱ (hBa i) (hind i) σ d E (fun _ => y i))

/-- The actual uncapped lower row on the original one-wall basis. -/
def path (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (F i).path t ω

/-- The actual raw lower coordinate continuations in one compact chart. -/
def raw (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (F i).compact j |>.path ω t

theorem raw_initial (j : ℕ) (ω : Ω) : raw F j 0 ω = y :=
  funext fun i => ((F i).compact j).initial ω

theorem raw_continuous (j : ℕ) (ω : Ω) : Continuous (fun t => raw F j t ω) :=
  continuous_pi fun i => ((F i).compact j).path ω |>.continuous

theorem raw_adapted (j : ℕ) : StronglyAdapted ℱ (raw F j) := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => (((F i).compact j).adapted t).measurable).stronglyMeasurable

/-- A shared cap and chart, with the actual individual right killing
times still retained. -/
def physicalClock (j : ℕ) (ω : Ω) : ℝ≥0 :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => (F i).clock j ω)

theorem le_physicalClock_iff (j : ℕ) (ω : Ω) (t : ℝ≥0) :
    t ≤ physicalClock F j ω ↔ ∀ i, t ≤ (F i).clock j ω := by
  simp [physicalClock,Finset.le_inf'_iff]

theorem lt_physicalClock_iff (j : ℕ) (ω : Ω) (t : ℝ≥0) :
    t < physicalClock F j ω ↔ ∀ i, t < (F i).clock j ω := by
  simp [physicalClock,Finset.lt_inf'_iff]

theorem physicalClock_le_horizon (j : ℕ) (ω : Ω) :
    physicalClock F j ω ≤ scalarInteriorHorizon j :=
  (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n+1)))).trans ((F 0).clock_le_horizon j ω)

theorem physicalClock_isStoppingTime (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (physicalClock F j ω : WithTop ℝ≥0)) := by
  intro t
  have he : {ω | (physicalClock F j ω : WithTop ℝ≥0) ≤ t} =
      ⋃ i, {ω | ((F i).clock j ω : WithTop ℝ≥0) ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, WithTop.coe_le_coe, physicalClock,
      Finset.inf'_le_iff, Finset.mem_univ, true_and]
  rw [he]
  exact MeasurableSet.iUnion fun i => (F i).clock_isStoppingTime j t

def stageClock (δ : ℝ) (j : ℕ) (ω : Ω) : ℝ≥0 :=
  min (physicalClock F j ω) (interlacingGapExit δ (raw F j) (scalarInteriorHorizon j) ω)

theorem stageClock_le_physical (δ : ℝ) (j : ℕ) (ω : Ω) : stageClock F δ j ω ≤ physicalClock F j ω :=
  min_le_left _ _

theorem stageClock_le_horizon (δ : ℝ) (j : ℕ) (ω : Ω) : stageClock F δ j ω ≤ scalarInteriorHorizon j :=
  (stageClock_le_physical F δ j ω).trans (physicalClock_le_horizon F j ω)

theorem stageClock_isStoppingTime (δ : ℝ) (j : ℕ) :
    IsStoppingTime ℱ (fun ω => (stageClock F δ j ω : WithTop ℝ≥0)) := by
  simpa only [stageClock,← WithTop.coe_inf] using
    (physicalClock_isStoppingTime F j).min
      (interlacingGapExit_isStoppingTime ℱ δ (raw F j) (raw_adapted F j)
        (raw_continuous F j) (scalarInteriorHorizon j))

theorem raw_strictMono {δ : ℝ} (hδ : 0 < δ)
    (hinit : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (j : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ stageClock F δ j ω) :
    StrictMono (raw F j t ω) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hg := interlacingGapExit_gaps δ hδ (raw F j) (raw_continuous F j)
    (fun ω i => by rw [raw_initial]; exact hinit i) (scalarInteriorHorizon j) ω t
    (ht.trans (min_le_right _ _)) i
  exact sub_pos.mp (hδ.trans_le hg)

theorem path_eq_raw_on_common_prefix :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ physicalClock F j ω → path F t ω = raw F j t ω := by
  filter_upwards [ae_all_iff.mpr fun i => (F i).path_push_prefix] with ω hI j t ht
  exact funext fun i => (hI i j t ((le_physicalClock_iff F j ω t).mp ht i)).1

theorem physicalClock_ae_monotone : ∀ᵐ ω ∂P, Monotone (fun j => physicalClock F j ω) := by
  filter_upwards [ae_all_iff.mpr fun i => (F i).consistency_event] with ω hω j k hjk
  exact (le_physicalClock_iff F k ω _).mpr fun i =>
    ((le_physicalClock_iff F j ω _).mp le_rfl i).trans (hω i j k hjk).1

theorem physicalClock_covers_before_lifetimes :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω) ↔
      ∃ j, t < physicalClock F j ω := by
  filter_upwards [ae_all_iff.mpr fun i => (F i).consistency_event] with ω hω t
  constructor
  · intro ht
    choose j hj using fun i => ((F i).clock_lt_lifetime_coverage ω t).mp (ht i)
    let k := Finset.univ.sup j
    exact ⟨k,(lt_physicalClock_iff F k ω t).mpr fun i =>
      (hj i).trans_le (hω i (j i) k (Finset.le_sup (Finset.mem_univ i))).1⟩
  · rintro ⟨j,hj⟩ i
    exact ((F i).clock_lt_lifetime_coverage ω t).mpr
      ⟨j,(lt_physicalClock_iff F j ω t).mp hj i⟩

private theorem adjacentGapControl_le_of_gapParameter_le {δ ε : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) {z : Fin (n+1) → ℝ} (hz : StrictMono z) :
    adjacentGapControl δ z ≤ adjacentGapControl ε z := by
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max le_rfl
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hz i.castSucc_lt_succ).le) hδ hδε

variable (δ : ℕ → ℝ)

theorem stageClock_ae_monotone (hδ : ∀ j, 0 < δ j) (hδm : Antitone δ)
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ y i.succ - y i.castSucc) :
    ∀ᵐ ω ∂P, Monotone (fun j => stageClock F (δ j) j ω) := by
  filter_upwards [physicalClock_ae_monotone F, path_eq_raw_on_common_prefix F]
    with ω hpc hp j k hjk
  apply le_min ((stageClock_le_physical F _ j ω).trans (hpc hjk))
  by_contra! hbad
  let u := interlacingGapExit (δ k) (raw F k) (scalarInteriorHorizon k) ω
  have huj : u < stageClock F (δ j) j ω := hbad
  have hup : u ≤ physicalClock F j ω :=
    huj.le.trans (stageClock_le_physical F _ j ω)
  have hRaw : raw F j u ω = raw F k u ω :=
    (hp j u hup).symm.trans (hp k u (hup.trans (hpc hjk)))
  have hmono : StrictMono (raw F j u ω) := raw_strictMono F (hδ j) (hinit j) j ω huj.le
  have hbefore := boundedClosedExitTime_before
    (interlacingGapSensor (δ j) (raw F j)) (scalarInteriorHorizon j) ω u
    (huj.trans_le (min_le_right _ _))
  have huT : u < scalarInteriorHorizon k :=
    (huj.trans_le (stageClock_le_horizon F _ j ω)).trans_le (scalarInteriorHorizon_monotone hjk)
  have htouch := boundedClosedExitTime_touch
    (interlacingGapSensor (δ k) (raw F k)) (scalarInteriorHorizon k) ω
    ((interlacingGapControl_process ℱ (δ k) _ (raw_adapted F k)
      (raw_continuous F k)).2.2.2 ω) huT
  change 0 < 1 - adjacentGapControl (δ j) (raw F j u ω) at hbefore
  change 1 - adjacentGapControl (δ k) (raw F k u ω) ≤ 0 at htouch
  rw [← hRaw] at htouch
  have hle := adjacentGapControl_le_of_gapParameter_le (hδ k) (hδm hjk) hmono
  linarith

/-- The actual lifetime as the supremum of common exhaustion clocks. Its
strict survival event is proved below to be exactly the old collision-killed
event, including when an observation is on the collision itself. -/
def lifetime (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ j, (stageClock F (δ j) j ω : WithTop ℝ≥0)

theorem lifetime_isStoppingTime : IsStoppingTime ℱ (lifetime F δ) := by
  intro t
  have he : {ω | lifetime F δ ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ j, {ω | (stageClock F (δ j) j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [lifetime,iSup_le_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => stageClock_isStoppingTime F (δ j) j t

theorem lt_lifetime_iff (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) < lifetime F δ ω ↔ ∃ j, t < stageClock F (δ j) j ω := by
  simp only [lifetime,lt_iSup_iff,WithTop.coe_lt_coe]

theorem lifetime_pos (hδ : 0 < δ 0)
    (hinit : ∀ i : Fin n, 2*δ 0 ≤ y i.succ-y i.castSucc) (ω : Ω) :
    (0 : WithTop ℝ≥0) < lifetime F δ ω := by
  apply (lt_lifetime_iff F δ ω 0).mpr
  refine ⟨0,lt_min ((lt_physicalClock_iff F 0 ω 0).mpr (fun i => (F i).clock_pos 0 ω)) ?_⟩
  apply boundedClosedExitTime_pos_of_positive_initial _ _ _
    ((interlacingGapControl_process ℱ (δ 0) _ (raw_adapted F 0) (raw_continuous F 0)).2.2.2 ω)
    _ (scalarInteriorHorizon_pos 0)
  change 0 < 1-adjacentGapControl (δ 0) (raw F 0 0 ω)
  rw [raw_initial,(adjacentGapControl_properties (δ 0) hδ _).2.1 hinit,sub_zero]
  exact zero_lt_one

private theorem eventually_adjacentGaps_least
    (g : ℝ≥0 → Fin (n+1) → ℝ) (hg : Continuous g) (t : ℝ≥0)
    (hstrict : ∀ s ≤ t, StrictMono (g s)) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, ∀ s ≤ t, ∀ i : Fin n, 2*δ j ≤ g s i.succ - g s i.castSucc := by
  have h : ∀ᶠ j : ℕ in atTop, ∀ i : Fin n, ∀ s ≤ t, 2*δ j ≤ g s i.succ - g s i.castSucc := by
    apply Filter.eventually_all.mpr
    intro i
    let d (s : ℝ≥0) := g s i.succ - g s i.castSucc
    have hd : Continuous d :=
      ((continuous_apply i.succ).comp hg).sub ((continuous_apply i.castSucc).comp hg)
    obtain ⟨s,hs,hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
      (nonempty_Icc.mpr zero_le) hd.continuousOn
    have hspos : 0 < d s := sub_pos.mpr (hstrict s hs.2 i.castSucc_lt_succ)
    have hh : ∀ᶠ j : ℕ in atTop, δ j < d s / 2 :=
      hδ0.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hh] with j hj q hq
    exact (show 2*δ j ≤ d s by linarith).trans (hmin ⟨zero_le,hq⟩)
  exact h.mono fun _ hj s hs i => hj i s hs

/-- Exact characterization of the strict clock event on one full-probability
set, simultaneously at all observation times. -/
theorem lt_lifetime_iff_no_collision (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ y i.succ - y i.castSucc) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime F δ ω ↔
      ω ∉ collisionEvent (path F) t ∧ ∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω := by
  filter_upwards [physicalClock_ae_monotone F,physicalClock_covers_before_lifetimes F,
    path_eq_raw_on_common_prefix F] with ω hmono hcover hp t
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := (lt_lifetime_iff F δ ω t).mp ht
    have hjp : t < physicalClock F j ω := hj.trans_le (stageClock_le_physical F _ j ω)
    refine ⟨?_,(hcover t).mpr ⟨j,hjp⟩⟩
    rintro ⟨s,hs,hcoll⟩
    have hs' := hs.trans hj.le
    rw [hp j s (hs.trans hjp.le)] at hcoll
    exact hcoll (raw_strictMono F (hδ j) (hinit j) j ω hs').injective
  · rintro ⟨hnc,hlife⟩
    obtain ⟨j,hj⟩ := (hcover t).mp hlife
    have hstrict (s : ℝ≥0) (hs : s ≤ t) : StrictMono (raw F j s ω) := by
      apply strictMono_of_no_collision (fun r => raw F j r ω) (raw_continuous F j ω)
      · rw [raw_initial]
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ)<2) (hδ j)).trans_le (hinit j i))
      · intro r hr
        rw [← hp j r (hr.trans (hs.trans hj.le))]
        by_contra he
        exact hnc ⟨r,hr.trans hs,he⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      (eventually_adjacentGaps_least δ (fun r => raw F j r ω)
        (raw_continuous F j ω) t hstrict hδ0)
    let l := max j k
    have hjl : j ≤ l := le_max_left _ _
    have hkl : k ≤ l := le_max_right _ _
    have hl : t < physicalClock F l ω := hj.trans_le (hmono hjl)
    apply (lt_lifetime_iff F δ ω t).mpr
    refine ⟨l,lt_min hl ?_⟩
    by_contra! hq
    let u := interlacingGapExit (δ l) (raw F l) (scalarInteriorHorizon l) ω
    have hut : u ≤ t := hq
    have huT := (hut.trans_lt hl).trans_le (physicalClock_le_horizon F l ω)
    have htouch := boundedClosedExitTime_touch (interlacingGapSensor (δ l) (raw F l))
      (scalarInteriorHorizon l) ω ((interlacingGapControl_process ℱ (δ l) _
        (raw_adapted F l) (raw_continuous F l)).2.2.2 ω) huT
    have hsame : raw F l u ω = raw F j u ω :=
      (hp l u (hut.trans hl.le)).symm.trans (hp j u (hut.trans hj.le))
    change 1 - adjacentGapControl (δ l) (raw F l u ω) ≤ 0 at htouch
    rw [hsame,(adjacentGapControl_properties (δ l) (hδ l) _).2.1 (hk l hkl u hut),sub_zero] at htouch
    exact (not_le_of_gt zero_lt_one) htouch

/-- The common killing clock retains exactly the original terminal measure
of the autonomous collision-killed row. -/
theorem lifetimeCollisionKilledLaw_eq_of_clock (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hinit : ∀ j (i : Fin n), 2*δ j ≤ y i.succ - y i.castSucc) (t : ℝ≥0) :
    ScalarStartLaw.lifetimeCollisionKilledLaw P (path F) (fun i => (F i).lifetime) t =
      Measure.map (path F t) (P.restrict {ω | (t : WithTop ℝ≥0) < lifetime F δ ω}) := by
  unfold ScalarStartLaw.lifetimeCollisionKilledLaw
  have hEvents : ((collisionEvent (path F) t)ᶜ ∩
      {ω | ∀ i, (t : WithTop ℝ≥0) < (F i).lifetime ω}) =ᵐ[P]
        {ω | (t : WithTop ℝ≥0) < lifetime F δ ω} :=
    (lt_lifetime_iff_no_collision F δ hδ hδ0 hinit).mono fun _ hω => propext (hω t).symm
  rw [Measure.restrict_congr_set hEvents]

/-- The scalar-stage clock and the compact constructor use literally the
same instantaneous lower sensor after matching their raw paths. -/
theorem stageClock_eq_closedExit (δ : ℝ) (j : ℕ) (ω : Ω) :
    stageClock F δ j ω = lowerClock (raw F j) δ (E.cutoff j) (scalarInteriorHorizon j) ω := by
  let T := scalarInteriorHorizon j
  let q (t : ℝ≥0) (ω : Ω) :=
    Finset.univ.inf' Finset.univ_nonempty (fun i => E.cutoff j-raw F j t ω i)
  have hk (i : Fin (n+1)) : (F i).clock j =
      boundedClosedExitTime (fun t ω => E.cutoff j-raw F j t ω i) T := by
    exact scalarOneWallClock_eq_closedExit E j _
  have hκ : physicalClock F j ω = boundedClosedExitTime q T ω := by
    apply le_antisymm
    · apply le_csInf ⟨T,Or.inr (mem_singleton _)⟩
      rintro r (⟨hr,hs⟩ | rfl)
      · obtain ⟨i,_,hi⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp hs
        apply (((le_physicalClock_iff F j ω _).mp le_rfl i).trans _)
        rw [hk i]
        apply csInf_le ⟨0,fun _ _ => bot_le⟩
        exact Or.inl ⟨hr,hi⟩
      · exact physicalClock_le_horizon F j ω
    · apply (le_physicalClock_iff F j ω _).mpr
      intro i
      rw [hk i]
      exact yw_closed_exit_antitone_sensor _ _ _ ω (fun t => Finset.inf'_le _ (Finset.mem_univ i))
  unfold stageClock
  change min (physicalClock F j ω) (interlacingGapExit δ (raw F j) T ω) =
    boundedClosedExitTime (fun t ω => min (q t ω) (interlacingGapSensor δ (raw F j) t ω)) T ω
  rw [hκ]
  symm
  simpa only [interlacingGapExit,min_self] using
    boundedClosedExitTime_min_sensor_horizon q (interlacingGapSensor δ (raw F j)) T T ω

end LowerFamily

section SourceComparison
variable {a d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {y : Fin (n+1) → ℝ}
  (E : ScalarOneWallExhaustion I true wall)
  (F : ∀ i, ScalarOneWallFamily P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun x => Real.sqrt (2*a x)) d E (fun _ => y i))
  (S : ∀ j, LowerPrefix (P := P) (B := B) (hB := hB) (ℱ := ℱ) (hBa := hBa) (hind := hind)
    (fun x => Real.sqrt (2*a x)) d wall (E.cutoff j) (scalarInteriorHorizon j) y)
  (δ : ℕ → ℝ)

/-- The actual constructed lower stages share the original scalar maximal
coordinate paths and physical pushes on every compact common prefix. -/
theorem lowerFamily_compactComparisons
    (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)
    (Ly : ℝ≥0) (hd : LipschitzOnWith Ly d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ z ∈ I, x ≠ z →
      (Real.sqrt (a x)-Real.sqrt (a z))^2 ≤ ρ |x-z|) :
    ∀ᵐ ω ∂P, ∀ j,
      lowerClock (S j).raw (δ j) (E.cutoff j) (scalarInteriorHorizon j) ω =
        LowerFamily.stageClock F (δ j) j ω ∧
      ∀ t ≤ LowerFamily.physicalClock F j ω,
        (S j).raw t ω = LowerFamily.path F t ω ∧
        ∀ i, ((S j).equation i).lowerPush ω t = (F i).push t ω := by
  have hCompare (j : ℕ) (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, (F i).clock j ω = (S j).coordinateClock i ω ∧
        ∀ t ≤ (F i).clock j ω,
          LowerFamily.raw F j t ω i = (S j).raw t ω i ∧
            ((F i).compact j).push ω t = ((S j).equation i).lowerPush ω t := by
    obtain ⟨hb,_,hN⟩ := D.compact_coefficients R true (E.wall_gap j) (E.chart_subset j) Ly hd hρ hNoise
    exact (S j).agrees_scalarOneWall i ((F i).compact j) hρ 2 Ly
      (by simpa only [NNReal.coe_ofNat] using hN) hb
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hCompare j),
    ae_all_iff.mpr fun i => (F i).path_push_prefix,
    LowerFamily.path_eq_raw_on_common_prefix F] with ω hComp hPush hPath j
  let T := scalarInteriorHorizon j
  let θ := LowerFamily.physicalClock F j ω
  have hA (t : ℝ≥0) (ht : t ≤ θ) : (S j).raw t ω = LowerFamily.raw F j t ω :=
    funext fun i => ((hComp j i).2 t ((LowerFamily.le_physicalClock_iff F j ω t).mp ht i)).1.symm
  refine ⟨?_,fun t ht => ⟨(hA t ht).trans (hPath j t ht).symm,fun i => ?_⟩⟩
  · rw [LowerFamily.stageClock_eq_closedExit]
    apply scalar_closedExit_eq_of_shared_prefix
      (lowerSensor (S j).raw (δ j) (E.cutoff j))
      (lowerSensor (LowerFamily.raw F j) (δ j) (E.cutoff j)) T ω
      (lowerSensor_continuous (S j).raw _ _ (S j).raw_continuous ω)
      (lowerSensor_continuous (LowerFamily.raw F j) _ _ (LowerFamily.raw_continuous F j) ω)
    intro t ht
    have hlt : t ≤ θ := ((ht.trans (min_le_right _ _)).trans_eq
      (LowerFamily.stageClock_eq_closedExit F (δ j) j ω).symm).trans
        (LowerFamily.stageClock_le_physical F (δ j) j ω)
    unfold lowerSensor interlacingGapSensor
    rw [hA t hlt]
  · have hti := (LowerFamily.le_physicalClock_iff F j ω t).mp ht i
    exact ((hComp j i).2 t hti).2.symm.trans (hPush i j t hti).2.symm

end SourceComparison

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
