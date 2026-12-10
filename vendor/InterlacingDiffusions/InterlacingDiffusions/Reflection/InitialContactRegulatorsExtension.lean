module

public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! Conditional classical reflection at an initial wall contact. The
bounded-push premise is retained explicitly; no automatic variation bound
for arbitrary continuous or stochastic walls is asserted. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Reflection

/-- Continuous regulators inherit their full contact support from every
positive-time restart. Continuity also removes any possible atom at zero. -/
theorem stieltjes_contact_of_positive_restarts
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (f g : C(ℝ≥0,ℝ))
    (hc : ∀ a : ℝ≥0, 0 < a →
      (restartStieltjes k hk a).measure {t | f (a+t) < g (a+t)} = 0) :
    k.measure {t | f t < g t} = 0 := by
  let E : Set ℝ≥0 := {t | f t < g t}
  have hzero : k.measure {0} = 0 := by
    rw [StieltjesFunction.measure_singleton,
      hk.continuousAt.continuousWithinAt.leftLim_eq,sub_self,ENNReal.ofReal_zero]
  have htail (a : ℝ≥0) (ha : 0 < a) : k.measure (E ∩ Ici a) = 0 := by
    have h := hc a ha
    have hset : MeasurableSet {t : ℝ≥0 | f (a+t) < g (a+t)} :=
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    rw [restartStieltjes_measure,Measure.comap_apply _
      (fun _ _ h => add_left_cancel h) (fun _ h => measurableSet_add_nnreal_image a h) _ hset] at h
    have himage : (fun t : ℝ≥0 => a+t) '' {t | f (a+t) < g (a+t)} = E ∩ Ici a := by
      ext t
      constructor
      · rintro ⟨s,hs,rfl⟩
        exact ⟨hs,show a ≤ a+s from le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ s from bot_le)⟩
      · rintro ⟨ht,hat⟩
        refine ⟨t-a,?_,add_tsub_cancel_of_le hat⟩
        change f (a+(t-a)) < g (a+(t-a))
        rw [add_tsub_cancel_of_le (show a ≤ t from hat)]
        exact ht
    rwa [himage] at h
  apply measure_mono_null (t := {0} ∪ ⋃ n : ℕ, E ∩ Ici (initialContactTime n))
  · intro t ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
      obtain ⟨n,hn⟩ := ((tendsto_order.mp initialContactTime_tendsto).2 t htpos).exists
      exact Or.inr (mem_iUnion.mpr ⟨n,ht,hn.le⟩)
  · exact measure_union_null hzero (measure_iUnion_null fun n => htail _ (initialContactTime_pos n))

variable (D : ClosedWallData) (hsep : ∀ t : ℝ≥0, 0 < t → D.lower t < D.upper t)

/-- A finite bound on both accumulated positive-time pushes at one
positive horizon gives genuine continuous classical regulators at zero. -/
theorem ClosedWallData.exists_twoWallSolution_of_bounded_delayedPush
    (T : ℝ≥0) (hT : 0 < T)
    (hL : BddAbove (range (fun n => D.delayedLowerPush hsep n T)))
    (hU : BddAbove (range (fun n => D.delayedUpperPush hsep n T))) :
    ∃ S : TwoWallSolution D.input D.lower D.upper,
      S.path = closedWallMap D ∧
      ∀ a : ℝ≥0, ∀ ha : 0 < a,
        (S.restart a).lowerPush = (D.positiveRestart hsep a ha).lowerPush ∧
        (S.restart a).upperPush = (D.positiveRestart hsep a ha).upperPush := by
  obtain ⟨L,U,hLc,hUc,hL₀,hU₀,hLp,hUp⟩ := D.exists_continuous_push_limits hsep T hT hL hU
  have hLi (a : ℝ≥0) (ha : 0 < a) :
      restartStieltjes L hLc a = (D.positiveRestart hsep a ha).lowerPush :=
    StieltjesFunction.ext (D.lowerPush_limit_increment hsep L hLp a ha)
  have hUi (a : ℝ≥0) (ha : 0 < a) :
      restartStieltjes U hUc a = (D.positiveRestart hsep a ha).upperPush :=
    StieltjesFunction.ext (D.upperPush_limit_increment hsep U hUp a ha)
  have hcontactL : L.measure {t | D.lower t < closedWallMap D t} = 0 := by
    apply stieltjes_contact_of_positive_restarts L hLc D.lower (closedWallMap D)
    intro a ha
    rw [hLi a ha]
    have h := (D.positiveRestart hsep a ha).lower_contact
    rw [D.positiveRestart_path hsep a ha] at h
    exact h
  have hcontactU : U.measure {t | closedWallMap D t < D.upper t} = 0 := by
    apply stieltjes_contact_of_positive_restarts U hUc (closedWallMap D) D.upper
    intro a ha
    rw [hUi a ha]
    have h := (D.positiveRestart hsep a ha).upper_contact
    rw [D.positiveRestart_path hsep a ha] at h
    exact h
  have hdecomp (t : ℝ≥0) : closedWallMap D t = D.input t + L t - U t := by
    by_cases ht0 : t = 0
    · simpa only [ht0,hL₀,hU₀,add_zero,sub_zero] using closedWallMap_zero D
    have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    let rhs (n : ℕ) := D.input t-D.input (initialContactTime n) +
      closedWallMap D (initialContactTime n) + L t-L (initialContactTime n) -
        (U t-U (initialContactTime n))
    have he : rhs =ᶠ[atTop] fun _ => closedWallMap D t := by
      filter_upwards [(tendsto_order.mp initialContactTime_tendsto).2 t htpos] with n hn
      let a := initialContactTime n
      have h := (D.positiveRestart hsep a (initialContactTime_pos n)).decomposition (t-a)
      have hL := D.lowerPush_limit_increment hsep L hLp a (initialContactTime_pos n) (t-a)
      have hU := D.upperPush_limit_increment hsep U hUp a (initialContactTime_pos n) (t-a)
      rw [add_tsub_cancel_of_le hn.le] at hL hU
      rw [D.positiveRestart_path_apply hsep a (initialContactTime_pos n),
        restartInput_apply,add_tsub_cancel_of_le hn.le,← hL,← hU] at h
      dsimp only [rhs]
      dsimp only [a] at h
      linarith only [h]
    have hz : Tendsto (fun n => D.input (initialContactTime n)) atTop (𝓝 (D.input 0)) :=
      D.input.continuous.continuousAt.tendsto.comp initialContactTime_tendsto
    have hx : Tendsto (fun n => closedWallMap D (initialContactTime n)) atTop
        (𝓝 (closedWallMap D 0)) :=
      (closedWallMap D).continuous.continuousAt.tendsto.comp initialContactTime_tendsto
    have hlt : Tendsto (fun n => L (initialContactTime n)) atTop (𝓝 (L 0)) :=
      hLc.continuousAt.tendsto.comp initialContactTime_tendsto
    have hut : Tendsto (fun n => U (initialContactTime n)) atTop (𝓝 (U 0)) :=
      hUc.continuousAt.tendsto.comp initialContactTime_tendsto
    have hlim : Tendsto rhs atTop
        (𝓝 (D.input t-D.input 0+closedWallMap D 0+L t-L 0-(U t-U 0))) :=
      (((tendsto_const_nhds.sub hz).add hx).add_const (L t) |>.sub hlt).sub
        (tendsto_const_nhds.sub hut)
    have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)
    rw [closedWallMap_zero,hL₀,hU₀] at heq
    linarith
  let S : TwoWallSolution D.input D.lower D.upper := {
    path := closedWallMap D
    lowerPush := L
    upperPush := U
    continuous_lower := hLc
    continuous_upper := hUc
    lower_zero := hL₀
    upper_zero := hU₀
    decomposition := hdecomp
    lower_bound := fun t => (closedWallMap_bounds D t).1
    upper_bound := fun t => (closedWallMap_bounds D t).2
    lower_contact := hcontactL
    upper_contact := hcontactU }
  exact ⟨S,rfl,fun a ha => ⟨hLi a ha,hUi a ha⟩⟩

/-- The explicit uniform bound is imposed only on genuine accumulated
pushes from positive starts to one fixed positive horizon. -/
theorem ClosedWallData.exists_twoWallSolution_of_bounded_positivePush
    (T : ℝ≥0) (hT : 0 < T)
    (hb : ∃ M : ℝ, ∀ a : ℝ≥0, ∀ ha : 0 < a, a ≤ T →
      (D.positiveRestart hsep a ha).lowerPush (T-a) ≤ M ∧
      (D.positiveRestart hsep a ha).upperPush (T-a) ≤ M) :
    ∃ S : TwoWallSolution D.input D.lower D.upper, S.path = closedWallMap D := by
  obtain ⟨M,hM⟩ := hb
  have hbL : BddAbove (range (fun n => D.delayedLowerPush hsep n T)) := by
    refine ⟨max M 0,?_⟩
    rintro _ ⟨n,rfl⟩
    change D.delayedLowerPush hsep n T ≤ max M 0
    by_cases hn : initialContactTime n ≤ T
    · exact (hM _ (initialContactTime_pos n) hn).1.trans (le_max_left _ _)
    · rw [(D.delayedPush_flat hsep n T (le_of_not_ge hn)).1]
      exact le_max_right _ _
  have hbU : BddAbove (range (fun n => D.delayedUpperPush hsep n T)) := by
    refine ⟨max M 0,?_⟩
    rintro _ ⟨n,rfl⟩
    change D.delayedUpperPush hsep n T ≤ max M 0
    by_cases hn : initialContactTime n ≤ T
    · exact (hM _ (initialContactTime_pos n) hn).2.trans (le_max_left _ _)
    · rw [(D.delayedPush_flat hsep n T (le_of_not_ge hn)).2]
      exact le_max_right _ _
  obtain ⟨S,hS,_⟩ := D.exists_twoWallSolution_of_bounded_delayedPush hsep T hT hbL hbU
  exact ⟨S,hS⟩

/-- It suffices that both genuine accumulated pushes remain uniformly
bounded as the positive restart time decreases to zero. No bound away
from that initial neighbourhood is required. -/
theorem ClosedWallData.exists_twoWallSolution_of_bounded_positivePush_near_zero
    (T : ℝ≥0) (hT : 0 < T)
    (hb : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ M : ℝ,
      ∀ a : ℝ≥0, ∀ ha : 0 < a, a ≤ ε → a ≤ T →
        (D.positiveRestart hsep a ha).lowerPush (T-a) ≤ M ∧
        (D.positiveRestart hsep a ha).upperPush (T-a) ≤ M) :
    ∃ S : TwoWallSolution D.input D.lower D.upper, S.path = closedWallMap D := by
  obtain ⟨ε,hε,M,hM⟩ := hb
  have he : ∀ᶠ n in atTop,
      D.delayedLowerPush hsep n T ≤ M ∧ D.delayedUpperPush hsep n T ≤ M := by
    filter_upwards [(tendsto_order.mp initialContactTime_tendsto).2 ε hε,
      (tendsto_order.mp initialContactTime_tendsto).2 T hT] with n hnε hnT
    exact hM _ (initialContactTime_pos n) hnε.le hnT.le
  have hbL : BddAbove (range (fun n => D.delayedLowerPush hsep n T)) := by
    refine ⟨M,?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨N,hN,hnN⟩ := (he.and (eventually_ge_atTop n)).exists
    exact ((D.delayedLowerPush_control hsep).1 T hnN).trans hN.1
  have hbU : BddAbove (range (fun n => D.delayedUpperPush hsep n T)) := by
    refine ⟨M,?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨N,hN,hnN⟩ := (he.and (eventually_ge_atTop n)).exists
    exact ((D.delayedUpperPush_control hsep).1 T hnN).trans hN.2
  obtain ⟨S,hS,_⟩ := D.exists_twoWallSolution_of_bounded_delayedPush hsep T hT hbL hbU
  exact ⟨S,hS⟩

end InterlacingDiffusions.Reflection
