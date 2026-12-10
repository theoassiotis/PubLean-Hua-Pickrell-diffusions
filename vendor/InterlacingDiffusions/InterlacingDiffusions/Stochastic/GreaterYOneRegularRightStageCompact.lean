module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageData

/-! Opposite unequal stages above a right-reflected autonomous lower row.
Both upper walls are actual adjacent lower coordinates. The clock omits
the physical right endpoint and localizes only at the artificial left end. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Ω → Fin (n+1) → ℝ} (G : LowerRow ℱ n I wall y)

/-- Physical right reflection is marked true and omitted from the sensor. -/
def sensor (δ l : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  min (interlacingGapSensor δ G.path t ω)
    (regularWallVectorSensor (fun _ : Fin (n+1) => false) (fun _ => true) l wall (G.path t ω))

def clock (δ l : ℝ) (T : ℝ≥0) : Ω → ℝ≥0 := boundedClosedExitTime (sensor G δ l) T

theorem sensor_continuous (δ l : ℝ) (ω : Ω) : Continuous (fun t => sensor G δ l t ω) :=
  ((interlacingGapControl_process ℱ δ G.path G.adapted G.continuous).2.2.2 ω).min
    ((regularWallVectorSensor_continuous _ _ l wall).comp (G.continuous ω))

theorem sensor_adapted (δ l : ℝ) : StronglyAdapted ℱ (sensor G δ l) := fun t =>
  (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    (((interlacingGapControl_process ℱ δ G.path G.adapted G.continuous).2.2.1 t).prodMk
      ((regularWallVectorSensor_continuous _ _ l wall).comp_stronglyMeasurable (G.adapted t)))

theorem clock_isStoppingTime (δ l : ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (clock G δ l T ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _ (sensor_adapted G δ l)
    (sensor_continuous G δ l) T

theorem clock_le_horizon (δ l : ℝ) (T : ℝ≥0) (ω : Ω) : clock G δ l T ω ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem clock_le_gap (δ l : ℝ) (T : ℝ≥0) (ω : Ω) :
    clock G δ l T ω ≤ interlacingGapExit δ G.path T ω :=
  regularWallCompactClock_le_wall _ _ _ _ _ _ _ _

theorem clock_pos {δ l : ℝ} (hδ : 0 < δ)
    (hgap : ∀ ω (i : Fin n), 2*δ ≤ y ω i.succ-y ω i.castSucc)
    (hleft : ∀ ω i, l < y ω i) {T : ℝ≥0} (hT : 0 < T) (ω : Ω) :
    0 < clock G δ l T ω := by
  apply boundedClosedExitTime_pos_of_positive_initial _ _ _ (sensor_continuous G δ l ω) _ hT
  apply lt_min
  · change 0 < 1-adjacentGapControl δ (G.path 0 ω)
    rw [G.initial, (adjacentGapControl_properties δ hδ _).2.1 (hgap ω), sub_zero]
    exact zero_lt_one
  · apply regularWallVectorSensor_pos_iff.mpr
    intro i
    exact ⟨fun _ => by rw [G.initial]; exact hleft ω i, fun h => Bool.noConfusion h⟩

theorem strictMono_through {δ l : ℝ} (hδ : 0 < δ)
    (hgap : ∀ ω (i : Fin n), 2*δ ≤ y ω i.succ-y ω i.castSucc)
    (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ clock G δ l T ω) :
    StrictMono (G.path t ω) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hg := interlacingGapExit_gaps δ hδ G.path G.continuous
    (fun ω i => by rw [G.initial]; exact hgap ω i) T ω t
    (ht.trans (clock_le_gap G δ l T ω)) i
  exact sub_pos.mp (hδ.trans_le hg)

theorem domain_through {δ l : ℝ} (hδ : 0 < δ)
    (hgap : ∀ ω (i : Fin n), 2*δ ≤ y ω i.succ-y ω i.castSucc)
    (hleft : ∀ ω i, l ≤ y ω i) (hside : ∀ x ∈ I, x < wall)
    (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ clock G δ l T ω) (i : Fin (n+1)) :
    G.path t ω i ∈ Icc l wall := by
  have hq : 0 ≤ interlacingGapSensor δ G.path 0 ω := by
    change 0 ≤ 1-adjacentGapControl δ (G.path 0 ω)
    rw [G.initial,(adjacentGapControl_properties δ hδ _).2.1 (hgap ω),sub_zero]
    exact zero_le_one
  have h := regularWallCompactClock_within_artificial
    ((interlacingGapControl_process ℱ δ G.path G.adapted G.continuous).2.2.2 ω)
    (G.continuous ω) hq (pL := fun _ => false) (pU := fun _ => true)
    (u := wall) (fun i => ⟨fun _ => by rw [G.initial]; exact hleft ω i, fun h => Bool.noConfusion h⟩)
    t ht i
  refine ⟨h.1 rfl, ?_⟩
  rcases G.domain ω t i with he | hi
  · exact he.le
  · exact (hside _ hi).le

/-- Actual lower coordinates, frozen at their common stage clock. -/
def walls (δ l : ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Ω) : Fin (n+1) → ℝ :=
  G.path (min t (clock G δ l T ω)) ω

theorem walls_continuous (δ l : ℝ) (T : ℝ≥0) (ω : Ω) :
    Continuous (fun t => walls G δ l T t ω) :=
  (G.continuous ω).comp (continuous_id.min continuous_const)

theorem walls_adapted (δ l : ℝ) (T : ℝ≥0) : StronglyAdapted ℱ (walls G δ l T) := by
  have he : stoppedProcess G.path (fun ω => (clock G δ l T ω : WithTop ℝ≥0)) = walls G δ l T := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  rw [← he]
  exact G.adapted.stoppedProcess G.continuous (clock_isStoppingTime G δ l T)

theorem walls_initial (δ l : ℝ) (T : ℝ≥0) (ω : Ω) : walls G δ l T 0 ω = y ω := by
  simp [walls,G.initial]

theorem walls_eq_path (δ l : ℝ) (T : ℝ≥0) (ω : Ω) (t : ℝ≥0)
    (ht : t ≤ clock G δ l T ω) : walls G δ l T t ω = G.path t ω := by
  simp only [walls,min_eq_left ht]

def wallPath (δ l : ℝ) (T : ℝ≥0) (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun t => walls G δ l T t ω i,(continuous_apply i).comp (walls_continuous G δ l T ω)⟩

def lower (δ l : ℝ) (T : ℝ≥0) (i : Fin n) := wallPath G δ l T i.castSucc

def upper (δ l : ℝ) (T : ℝ≥0) (i : Fin n) := wallPath G δ l T i.succ

/-- Constructed upper equations use both adjacent actual lower walls and
retain the supplied upper Brownian drivers and original coefficients. -/
theorem exists_prefixes {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
    {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
    {hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} (δ l : ℝ) (T : ℝ≥0) (x : Fin n → ℝ)
    (hlw : l < wall) (hδ : 0 < δ)
    (hgap : ∀ ω (i : Fin n), 2*δ ≤ y ω i.succ-y ω i.castSucc)
    (hleft : ∀ ω i, l ≤ y ω i) (hside : ∀ z ∈ I, z < wall)
    (hxy : ∀ ω, greaterYInterlaces x (y ω))
    (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l wall))
    (hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l wall))
    (hN : ∀ z ∈ Icc l wall, ∀ v ∈ Icc l wall,
      (Real.sqrt (2*a z)-Real.sqrt (2*a v))^2 ≤ (K : ℝ)*|z-v|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N) :
    Nonempty (CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
      (fun z => Real.sqrt (2*a z)) b l wall T (lower G δ l T) (upper G δ l T) (fun i _ => x i)) := by
  have hWa (i : Fin (n+1)) : Adapted ℱ (fun t ω => wallPath G δ l T i ω t) :=
    fun t => ((continuous_apply i).comp_stronglyMeasurable (walls_adapted G δ l T t)).measurable
  exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull b
    (fun z => Real.sqrt (2*a z)) l wall hlw.le L hb hσ scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv) (fun i _ => x i) (fun _ => stronglyMeasurable_const)
    (lower G δ l T) (upper G δ l T) (fun i => hWa i.castSucc) (fun i => hWa i.succ) T
    (fun i ω t _ => strictMono_through G hδ hgap T ω _ (min_le_right t _) i.castSucc_lt_succ)
    (fun i ω => by simpa only [lower,wallPath,ContinuousMap.coe_mk,walls_initial] using (hxy ω i).1)
    (fun i ω => by simpa only [upper,wallPath,ContinuousMap.coe_mk,walls_initial] using (hxy ω i).2)
    (fun i ω t _ => ⟨(domain_through G hδ hgap hleft hside T ω _ (min_le_right t _) i.castSucc).1,
      (domain_through G hδ hgap hleft hside T ω _ (min_le_right t _) i.succ).2⟩)

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
