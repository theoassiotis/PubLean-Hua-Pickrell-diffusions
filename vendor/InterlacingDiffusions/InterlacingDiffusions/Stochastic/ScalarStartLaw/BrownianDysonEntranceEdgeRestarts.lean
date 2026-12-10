module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntranceEdges
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushes

/-! The physical edge pushes on a positive restart are increments of their
classical one-wall pushes from time zero. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Multilevel
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem push_eq_zero_of_no_contact {k : StieltjesFunction ℝ≥0} {t : ℝ≥0}
    (h₀ : k 0 = 0) (h : ∀ᵐ _u ∂k.measure.restrict (Iic t), False) :
    k t = 0 := by
  have hnull : k.measure (Iic t) = 0 := by
    have he : k.measure.restrict (Iic t) univ = 0 := by simpa using ae_iff.mp h
    rwa [Measure.restrict_apply_univ] at he
  rw [stieltjes_measure_Iic_nnreal,h₀,sub_zero,ENNReal.ofReal_eq_zero] at hnull
  have hle := k.mono (show (0 : ℝ≥0) ≤ t from bot_le)
  rw [h₀] at hle
  exact hnull.antisymm hle

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i s ω) inferInstance) (ℱ s) μ}
  {ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n} {N : ℕ}
  {ν : Measure (GTInteriorRow (univ : Set ℝ) N)}
  {G : BrownianGTArrayOnBasis (B := B) hB hBa hind ξ N ν} {n : ℕ}

theorem BrownianGTStieltjesPushReadout.ae_zero_lower_at_first (hn : n < N)
    (R : BrownianGTStieltjesPushReadout G n 0) :
    ∀ᵐ ω ∂μ, ∀ t, R.lower ω t = 0 := by
  let S (k : ℕ) := (G.upper_equation n hn (prefixTime k)).some
  have hStage (k : ℕ) := ((S k).equation 0).lower_zero.and
    ((S k).readout.and ((S k).lower_contact 0))
  filter_upwards [R.readout,ae_all_iff.mpr hStage] with ω hr hs t
  let k := ⌈t⌉₊
  have ht : t ≤ prefixTime k := le_prefixTime_ceil t
  rw [(hr t).1, ← ((hs k).2.1 t ht 0).2.1]
  have hz : ∀ᵐ _u ∂(((S k).equation 0).lowerPush ω).measure.restrict (Iic (prefixTime k)), False := by
    filter_upwards [(hs k).2.2] with u hu
    simp [MultilevelRowContact,brownianGTCoefficients] at hu
  have hz' : ((S k).equation 0).lowerPush ω (prefixTime k) = 0 :=
    push_eq_zero_of_no_contact (hs k).1 hz
  have h := ((S k).equation 0).lowerPush ω |>.mono ht
  have h' := ((S k).equation 0).lowerPush ω |>.mono (show (0 : ℝ≥0) ≤ t from bot_le)
  rw [hz'] at h
  rw [(hs k).1] at h'
  exact h.antisymm h'

theorem BrownianGTStieltjesPushReadout.ae_zero_upper_at_last (hn : n < N)
    (R : BrownianGTStieltjesPushReadout G n (Fin.last (n+1))) :
    ∀ᵐ ω ∂μ, ∀ t, R.upper ω t = 0 := by
  let i := Fin.last (n+1)
  let S (k : ℕ) := (G.upper_equation n hn (prefixTime k)).some
  have hStage (k : ℕ) := ((S k).equation i).upper_zero.and
    ((S k).readout.and ((S k).upper_contact i))
  filter_upwards [R.readout,ae_all_iff.mpr hStage] with ω hr hs t
  let k := ⌈t⌉₊
  have ht : t ≤ prefixTime k := le_prefixTime_ceil t
  rw [(hr t).2, ← ((hs k).2.1 t ht i).2.2]
  have hz : ∀ᵐ _u ∂(((S k).equation i).upperPush ω).measure.restrict (Iic (prefixTime k)), False := by
    filter_upwards [(hs k).2.2] with u hu
    simp [i,MultilevelRowContact,brownianGTCoefficients] at hu
  have hz' : ((S k).equation i).upperPush ω (prefixTime k) = 0 :=
    push_eq_zero_of_no_contact (hs k).1 hz
  have h := ((S k).equation i).upperPush ω |>.mono ht
  have h' := ((S k).equation i).upperPush ω |>.mono (show (0 : ℝ≥0) ≤ t from bot_le)
  rw [hz'] at h
  rw [(hs k).1] at h'
  exact h.antisymm h'

namespace BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

variable (N : ℕ) (c : ℝ) (s : PositiveBrownianTime) (n : ℕ) (hn : n < N)
  (G : let H := constructedBrownianGTDriver_shiftedBasis N s.val
    BrownianGTArrayOnBasis
      (B := brownianGTShiftDriver (constructedBrownianGTDriver N) s.val)
      H.brownian H.adapted H.increment_indep (coincidentGibbsObservation N c s.val) N
      (coincidentTopEntrance N c s))
  (hG : ∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t, (G.ref k).path t p = coincidentRow N c k (s.val+t) p)

include hn hG in
theorem coincidentEdgeUpperPush_restart
    (R : BrownianGTStieltjesPushReadout G n 0) :
    ∀ᵐ p ∂P N, ∀ t, R.lower p t = 0 ∧
      R.upper p t = coincidentEdgeUpperPush N c n (s.val+t) p - coincidentEdgeUpperPush N c n s.val p := by
  filter_upwards [R.ae_zero_lower_at_first hn,R.readout,
    G.ae_unit_path_equation (n+1) (Nat.succ_le_of_lt hn),hG,
    coincidentInputs_shift_ae N c s.val,coincidentGibbsObservation_val_ae N c s]
    with p hzero hR hEq hPath hIn hInit t
  refine ⟨hzero t,?_⟩
  have he := hEq t 0
  rw [← (hR t).1,← (hR t).2,hzero t,← hIn _ (Nat.succ_le_of_lt hn) 0 t,
    hInit _ (Nat.succ_le_of_lt hn) 0,hPath _ (Nat.succ_le_of_lt hn) t] at he
  rw [coincidentEdgeUpperPush_eq,coincidentEdgeUpperPush_eq]
  change coincidentRow N c (n+1) (s.val+t) p 0 = _ at he
  change _ = _ - _ - (_ - closedGTMap (coincidentInputs N c p) (n+1) 0 s.val)
  linarith only [he]

include hn hG in
theorem coincidentEdgeLowerPush_restart
    (R : BrownianGTStieltjesPushReadout G n (Fin.last (n+1))) :
    ∀ᵐ p ∂P N, ∀ t,
      R.lower p t = coincidentEdgeLowerPush N c n (s.val+t) p - coincidentEdgeLowerPush N c n s.val p ∧
      R.upper p t = 0 := by
  filter_upwards [R.ae_zero_upper_at_last hn,R.readout,
    G.ae_unit_path_equation (n+1) (Nat.succ_le_of_lt hn),hG,
    coincidentInputs_shift_ae N c s.val,coincidentGibbsObservation_val_ae N c s]
    with p hzero hR hEq hPath hIn hInit t
  refine ⟨?_,hzero t⟩
  let i := Fin.last (n+1)
  have he := hEq t i
  rw [← (hR t).1,← (hR t).2,hzero t,← hIn _ (Nat.succ_le_of_lt hn) i t,
    hInit _ (Nat.succ_le_of_lt hn) i,hPath _ (Nat.succ_le_of_lt hn) t] at he
  rw [coincidentEdgeLowerPush_eq,coincidentEdgeLowerPush_eq]
  change coincidentRow N c (n+1) (s.val+t) p i = _ at he
  change _ = _ - _ - (closedGTMap (coincidentInputs N c p) (n+1) i s.val - _)
  linarith only [he]

end BrownianGTCoalescence
end InterlacingDiffusions.Stochastic.ScalarStartLaw
