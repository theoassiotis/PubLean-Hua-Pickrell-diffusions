module

public import InterlacingDiffusions.Reflection.InitialContactRegulators
public import InterlacingDiffusions.Reflection.Concatenation
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Continuous monotone limits of compatible positive-time regulators. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Endpoint control of all differences upgrades bounded pointwise
monotone convergence to a continuous increasing regulator at zero. -/
theorem exists_continuous_regulator_limit
    (f : ℕ → C(ℝ≥0, ℝ))
    (ht : ∀ n, Monotone (f n)) (hn : ∀ t, Monotone (fun n => f n t))
    (hb : ∀ t, BddAbove (range (fun n => f n t)))
    (hz : ∀ n, f n 0 = 0)
    (hd : ∀ m n H t, t ≤ H → dist (f m t) (f n t) ≤ dist (f m H) (f n H)) :
    ∃ k : StieltjesFunction ℝ≥0, Continuous k ∧ k 0 = 0 ∧
      ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (k t)) := by
  let p (t : ℝ≥0) : ℝ := ⨆ n, f n t
  have hp (t : ℝ≥0) : Tendsto (fun n => f n t) atTop (𝓝 (p t)) :=
    tendsto_atTop_ciSup (hn t) (hb t)
  have hu (H : ℝ≥0) : TendstoUniformlyOn (fun n t => f n t) p atTop (Iic H) := by
    have hc : UniformCauchySeqOn (fun n t => f n t) atTop (Iic H) := by
      apply Metric.uniformCauchySeqOn_iff.mpr
      intro ε hε
      have hcH := (hp H).cauchySeq
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hcH ε hε
      exact ⟨N,fun m hm n hn t ht => (hd m n H t ht).trans_lt (hN m hm n hn)⟩
    exact hc.tendstoUniformlyOn_of_tendsto (fun t _ => hp t)
  have hcp : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : ContinuousOn p (Iic (t+1)) :=
      (hu (t+1)).continuousOn (Eventually.of_forall fun n => (f n).continuous.continuousOn).frequently
    exact (hc t (by simp)).continuousAt
      (mem_of_superset (Iio_mem_nhds (lt_add_of_pos_right t zero_lt_one)) Iio_subset_Iic_self)
  have hmp : Monotone p := by
    intro s t hst
    exact le_of_tendsto_of_tendsto' (hp s) (hp t) (fun n => ht n hst)
  let k : StieltjesFunction ℝ≥0 :=
    ⟨p,hmp,fun _ => hcp.continuousAt.continuousWithinAt⟩
  refine ⟨k,hcp,?_,hp⟩
  exact tendsto_nhds_unique (hp 0) (by simpa only [hz] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

/-- A countable sequence of strictly positive restart times decreasing to zero. -/
def initialContactTime (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)

theorem initialContactTime_pos (n : ℕ) : 0 < initialContactTime n := by
  unfold initialContactTime
  positivity

theorem initialContactTime_antitone : Antitone initialContactTime := by
  intro m n hmn
  unfold initialContactTime
  gcongr

theorem initialContactTime_tendsto : Tendsto initialContactTime atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Elementary endpoint control for increasing regulators which differ
only by their accumulated push before the later restart time. -/
theorem compatible_regulators_endpoint_control
    (a : ℕ → ℝ≥0) (k : ℕ → StieltjesFunction ℝ≥0)
    (hz : ∀ n, k n 0 = 0)
    (hf : ∀ n t, t ≤ a n → k n t = 0)
    (hc : ∀ m n, m ≤ n → ∀ t, a m ≤ t → k n t = k n (a m) + k m t) :
    (∀ t, Monotone (fun n => k n t)) ∧
    (∀ m n H t, t ≤ H → dist (k m t) (k n t) ≤ dist (k m H) (k n H)) := by
  have hn (t : ℝ≥0) : Monotone (fun n => k n t) := by
    intro m n hmn
    change k m t ≤ k n t
    by_cases hat : a m ≤ t
    · rw [hc m n hmn t hat]
      have hp : 0 ≤ k n (a m) := by simpa only [hz] using (k n).mono (show (0 : ℝ≥0) ≤ a m from bot_le)
      linarith
    · rw [hf m t (le_of_not_ge hat)]
      simpa only [hz] using (k n).mono (show (0 : ℝ≥0) ≤ t from bot_le)
  refine ⟨hn,?_⟩
  suffices hs : ∀ m n, m ≤ n → ∀ H t, t ≤ H →
      dist (k m t) (k n t) ≤ dist (k m H) (k n H) by
    intro m n H t ht
    rcases le_total m n with hmn | hnm
    · exact hs m n hmn H t ht
    · simpa only [dist_comm] using hs n m hnm H t ht
  intro m n hmn H t ht
  simp only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hn t hmn)),
    abs_of_nonpos (sub_nonpos.mpr (hn H hmn))]
  by_cases haH : a m ≤ H
  · rw [hc m n hmn H haH]
    by_cases hat : a m ≤ t
    · rw [hc m n hmn t hat]
      linarith
    · rw [hf m t (le_of_not_ge hat)]
      have hnt := (k n).mono (le_of_not_ge hat)
      linarith
  · rw [hf m H (le_of_not_ge haH),hf m t (ht.trans (le_of_not_ge haH))]
    have hnt := (k n).mono ht
    linarith

/-- One finite positive-time endpoint bound controls every finite horizon,
using the exact positive-time increment compatibility. -/
theorem compatible_regulators_bddAbove
    (a : ℕ → ℝ≥0) (k : ℕ → StieltjesFunction ℝ≥0)
    (hz : ∀ n, k n 0 = 0) (hn : ∀ t, Monotone (fun n => k n t))
    (hc : ∀ m n, m ≤ n → ∀ t, a m ≤ t → k n t = k n (a m) + k m t)
    (T : ℝ≥0) (ha : ∃ N, a N ≤ T) (hb : BddAbove (range (fun n => k n T))) :
    ∀ t, BddAbove (range (fun n => k n t)) := by
  obtain ⟨N,hN⟩ := ha
  obtain ⟨M,hM⟩ := hb
  have hM₀ : 0 ≤ M := by
    have h := (k N).mono (show (0 : ℝ≥0) ≤ T from bot_le)
    rw [hz] at h
    exact h.trans (hM (mem_range_self N))
  intro t
  refine ⟨M+k N t,?_⟩
  rintro _ ⟨n,rfl⟩
  change k n t ≤ M+k N t
  by_cases hNn : N ≤ n
  · have hnb : k n (a N) ≤ M := ((k n).mono hN).trans (hM (mem_range_self n))
    by_cases hat : a N ≤ t
    · rw [hc N n hNn t hat]
      linarith
    · have hnt := (k n).mono (le_of_not_ge hat)
      have hNt : 0 ≤ k N t := by simpa only [hz] using (k N).mono (show (0 : ℝ≥0) ≤ t from bot_le)
      linarith
  · have hnt : k n t ≤ k N t := hn t (le_of_not_ge hNn)
    linarith

variable (D : ClosedWallData) (hsep : ∀ t : ℝ≥0, 0 < t → D.lower t < D.upper t)

/-- The genuine lower push on a positive tail, extended constantly to zero. -/
def ClosedWallData.delayedLowerPush (n : ℕ) : StieltjesFunction ℝ≥0 :=
  shiftStieltjes (D.positiveRestart hsep (initialContactTime n) (initialContactTime_pos n)).lowerPush
    (initialContactTime n)

/-- The genuine upper push on a positive tail, extended constantly to zero. -/
def ClosedWallData.delayedUpperPush (n : ℕ) : StieltjesFunction ℝ≥0 :=
  shiftStieltjes (D.positiveRestart hsep (initialContactTime n) (initialContactTime_pos n)).upperPush
    (initialContactTime n)

theorem ClosedWallData.delayedLowerPush_continuous (n : ℕ) :
    Continuous (D.delayedLowerPush hsep n) := continuous_shiftStieltjes _
  (D.positiveRestart hsep _ _).continuous_lower _

theorem ClosedWallData.delayedUpperPush_continuous (n : ℕ) :
    Continuous (D.delayedUpperPush hsep n) := continuous_shiftStieltjes _
  (D.positiveRestart hsep _ _).continuous_upper _

@[simp] theorem ClosedWallData.delayedLowerPush_zero (n : ℕ) :
    D.delayedLowerPush hsep n 0 = 0 := by
  change (D.positiveRestart hsep _ _).lowerPush (0-initialContactTime n) = 0
  simpa only [zero_tsub] using (D.positiveRestart hsep _ _).lower_zero

@[simp] theorem ClosedWallData.delayedUpperPush_zero (n : ℕ) :
    D.delayedUpperPush hsep n 0 = 0 := by
  change (D.positiveRestart hsep _ _).upperPush (0-initialContactTime n) = 0
  simpa only [zero_tsub] using (D.positiveRestart hsep _ _).upper_zero

theorem ClosedWallData.delayedPush_flat (n : ℕ) (t : ℝ≥0) (ht : t ≤ initialContactTime n) :
    D.delayedLowerPush hsep n t = 0 ∧ D.delayedUpperPush hsep n t = 0 := by
  change (D.positiveRestart hsep _ _).lowerPush (t-initialContactTime n) = 0 ∧
    (D.positiveRestart hsep _ _).upperPush (t-initialContactTime n) = 0
  rw [tsub_eq_zero_of_le ht]
  exact ⟨(D.positiveRestart hsep _ _).lower_zero,(D.positiveRestart hsep _ _).upper_zero⟩

theorem ClosedWallData.delayedPush_compatible (m n : ℕ) (hmn : m ≤ n)
    (t : ℝ≥0) (ht : initialContactTime m ≤ t) :
    D.delayedLowerPush hsep n t =
        D.delayedLowerPush hsep n (initialContactTime m) + D.delayedLowerPush hsep m t ∧
    D.delayedUpperPush hsep n t =
        D.delayedUpperPush hsep n (initialContactTime m) + D.delayedUpperPush hsep m t :=
  D.positiveRestart_add hsep _ _ _ (initialContactTime_pos n)
    (initialContactTime_antitone hmn) ht

theorem ClosedWallData.delayedLowerPush_control :
    (∀ t, Monotone (fun n => D.delayedLowerPush hsep n t)) ∧
    (∀ m n H t, t ≤ H → dist (D.delayedLowerPush hsep m t) (D.delayedLowerPush hsep n t) ≤
      dist (D.delayedLowerPush hsep m H) (D.delayedLowerPush hsep n H)) :=
  compatible_regulators_endpoint_control initialContactTime (D.delayedLowerPush hsep)
    (D.delayedLowerPush_zero hsep) (fun n t ht => (D.delayedPush_flat hsep n t ht).1)
    (fun m n hmn t ht => (D.delayedPush_compatible hsep m n hmn t ht).1)

theorem ClosedWallData.delayedUpperPush_control :
    (∀ t, Monotone (fun n => D.delayedUpperPush hsep n t)) ∧
    (∀ m n H t, t ≤ H → dist (D.delayedUpperPush hsep m t) (D.delayedUpperPush hsep n t) ≤
      dist (D.delayedUpperPush hsep m H) (D.delayedUpperPush hsep n H)) :=
  compatible_regulators_endpoint_control initialContactTime (D.delayedUpperPush hsep)
    (D.delayedUpperPush_zero hsep) (fun n t ht => (D.delayedPush_flat hsep n t ht).2)
    (fun m n hmn t ht => (D.delayedPush_compatible hsep m n hmn t ht).2)

/-- Bounded accumulated pushes at one positive horizon produce continuous
increasing limits, with no atom or initial push at time zero. -/
theorem ClosedWallData.exists_continuous_push_limits
    (T : ℝ≥0) (hT : 0 < T)
    (hL : BddAbove (range (fun n => D.delayedLowerPush hsep n T)))
    (hU : BddAbove (range (fun n => D.delayedUpperPush hsep n T))) :
    ∃ L U : StieltjesFunction ℝ≥0,
      Continuous L ∧ Continuous U ∧ L 0 = 0 ∧ U 0 = 0 ∧
      (∀ t, Tendsto (fun n => D.delayedLowerPush hsep n t) atTop (𝓝 (L t))) ∧
      (∀ t, Tendsto (fun n => D.delayedUpperPush hsep n t) atTop (𝓝 (U t))) := by
  have ha : ∃ N, initialContactTime N ≤ T := by
    have he := (tendsto_order.mp initialContactTime_tendsto).2 T hT
    obtain ⟨N,hN⟩ := he.exists
    exact ⟨N,hN.le⟩
  have hbL := compatible_regulators_bddAbove initialContactTime (D.delayedLowerPush hsep)
    (D.delayedLowerPush_zero hsep) (D.delayedLowerPush_control hsep).1
    (fun m n hmn t ht => (D.delayedPush_compatible hsep m n hmn t ht).1) T ha hL
  have hbU := compatible_regulators_bddAbove initialContactTime (D.delayedUpperPush hsep)
    (D.delayedUpperPush_zero hsep) (D.delayedUpperPush_control hsep).1
    (fun m n hmn t ht => (D.delayedPush_compatible hsep m n hmn t ht).2) T ha hU
  obtain ⟨L,hLc,hL₀,hLp⟩ := exists_continuous_regulator_limit
    (fun n => ⟨D.delayedLowerPush hsep n,D.delayedLowerPush_continuous hsep n⟩)
    (fun n => (D.delayedLowerPush hsep n).mono) (D.delayedLowerPush_control hsep).1
    hbL (D.delayedLowerPush_zero hsep) (D.delayedLowerPush_control hsep).2
  obtain ⟨U,hUc,hU₀,hUp⟩ := exists_continuous_regulator_limit
    (fun n => ⟨D.delayedUpperPush hsep n,D.delayedUpperPush_continuous hsep n⟩)
    (fun n => (D.delayedUpperPush hsep n).mono) (D.delayedUpperPush_control hsep).1
    hbU (D.delayedUpperPush_zero hsep) (D.delayedUpperPush_control hsep).2
  exact ⟨L,U,hLc,hUc,hL₀,hU₀,hLp,hUp⟩

/-- The limiting lower push has exactly the genuine classical increments
on every strictly positive restarted tail. -/
theorem ClosedWallData.lowerPush_limit_increment
    (L : StieltjesFunction ℝ≥0)
    (hL : ∀ t, Tendsto (fun n => D.delayedLowerPush hsep n t) atTop (𝓝 (L t)))
    (a : ℝ≥0) (ha : 0 < a) (t : ℝ≥0) :
    L (a+t) - L a = (D.positiveRestart hsep a ha).lowerPush t := by
  have he : (fun n => D.delayedLowerPush hsep n (a+t)-D.delayedLowerPush hsep n a)
      =ᶠ[atTop] fun _ => (D.positiveRestart hsep a ha).lowerPush t := by
    filter_upwards [(tendsto_order.mp initialContactTime_tendsto).2 a ha] with n hn
    have h := (D.positiveRestart_cocycle hsep (initialContactTime n) a
      (initialContactTime_pos n) hn.le t).1
    change (D.positiveRestart hsep _ _).lowerPush ((a+t)-initialContactTime n) -
      (D.positiveRestart hsep _ _).lowerPush (a-initialContactTime n) = _
    simpa only [tsub_add_eq_add_tsub hn.le] using h
  exact tendsto_nhds_unique ((hL (a+t)).sub (hL a)) (tendsto_const_nhds.congr' he.symm)

/-- The limiting upper push has exactly the genuine classical increments
on every strictly positive restarted tail. -/
theorem ClosedWallData.upperPush_limit_increment
    (U : StieltjesFunction ℝ≥0)
    (hU : ∀ t, Tendsto (fun n => D.delayedUpperPush hsep n t) atTop (𝓝 (U t)))
    (a : ℝ≥0) (ha : 0 < a) (t : ℝ≥0) :
    U (a+t) - U a = (D.positiveRestart hsep a ha).upperPush t := by
  have he : (fun n => D.delayedUpperPush hsep n (a+t)-D.delayedUpperPush hsep n a)
      =ᶠ[atTop] fun _ => (D.positiveRestart hsep a ha).upperPush t := by
    filter_upwards [(tendsto_order.mp initialContactTime_tendsto).2 a ha] with n hn
    have h := (D.positiveRestart_cocycle hsep (initialContactTime n) a
      (initialContactTime_pos n) hn.le t).2
    change (D.positiveRestart hsep _ _).upperPush ((a+t)-initialContactTime n) -
      (D.positiveRestart hsep _ _).upperPush (a-initialContactTime n) = _
    simpa only [tsub_add_eq_add_tsub hn.le] using h
  exact tendsto_nhds_unique ((hU (a+t)).sub (hU a)) (tendsto_const_nhds.congr' he.symm)

end InterlacingDiffusions.Reflection
