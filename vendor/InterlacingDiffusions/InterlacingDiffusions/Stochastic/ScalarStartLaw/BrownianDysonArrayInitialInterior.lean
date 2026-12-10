module

public import InterlacingDiffusions.Stochastic.InitialContactIntegrablePush
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesBound

/-! Apply the separated Brownian estimate uniformly to positive-time
restarts of an interior coordinate, assuming only the integrable
already-glued pushes of its two lower-row walls. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Analysis
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)

/-- Genuine global regulators of a coordinate together with the readout
on its reference Brownian restarts. -/
structure CoincidentCoordinateRegulators (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin (n+1))
    (T : ℝ≥0) where
  lower : (Driver N) → StieltjesFunction ℝ≥0
  upper : (Driver N) → StieltjesFunction ℝ≥0
  continuous_lower : ∀ p, Continuous (lower p)
  continuous_upper : ∀ p, Continuous (upper p)
  lower_zero : ∀ p, lower p 0 = 0
  upper_zero : ∀ p, upper p 0 = 0
  terminal_integrable : Integrable (fun p => lower p T + upper p T) (P N)
  decomposition : ∀ᵐ p ∂P N, ∀ t,
    coincidentRow N c n t p i = (coincidentInputs N c p).path n i t + lower p t - upper p t
  restart : ∀ (s : PositiveBrownianTime) (G : CoincidentRestartArray N c s),
    (∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t, (G.ref k).path t p = coincidentRow N c k (s.val+t) p) →
      ∀ᵐ p ∂P N, ∀ t,
        (G.ref n).lowerPush t p i = lower p (s.val+t) - lower p s.val ∧
        (G.ref n).upperPush t p i = upper p (s.val+t) - upper p s.val

private theorem integral_coincidentIntervalWall_bound {N : ℕ} {c : ℝ} {s : PositiveBrownianTime}
    {n : ℕ} {j : Fin n} {G : CoincidentRestartArray N c s}
    (R : CoincidentIntervalRestart N c s n j G)
    (hG : ∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t, (G.ref k).path t p = coincidentRow N c k (s.val+t) p)
    {d T : ℝ≥0} (hd : s.val+d ≤ T)
    (L : CoincidentCoordinateRegulators N c n j.castSucc T)
    (U : CoincidentCoordinateRegulators N c n j.succ T)
    (hm : AEStronglyMeasurable (intervalWallVariation R.lowerPush R.upperPush d) (P N)) :
    Integrable (intervalWallVariation R.lowerPush R.upperPush d) (P N) ∧
      (∫ p, intervalWallVariation R.lowerPush R.upperPush d p ∂P N) ≤
        ∫ p, (L.lower p T + L.upper p T) + (U.lower p T + U.upper p T) ∂P N := by
  let V := intervalWallVariation R.lowerPush R.upperPush d
  let M := fun p => (L.lower p T + L.upper p T) + (U.lower p T + U.upper p T)
  have hM : Integrable M (P N) := L.terminal_integrable.add U.terminal_integrable
  have hv : ∀ᵐ p ∂P N, 0 ≤ V p ∧ V p ≤ M p := by
    filter_upwards [R.readout 0,R.readout 2,L.restart s G hG,U.restart s G hG] with p hl hu hL hU
    have hL' := hL d
    have hU' := hU d
    have hr0 := hl d
    have hr2 := hu d
    change R.lowerPush 0 p d = (G.ref n).lowerPush d p j.castSucc ∧
      R.upperPush 0 p d = (G.ref n).upperPush d p j.castSucc at hr0
    change R.lowerPush 2 p d = (G.ref n).lowerPush d p j.succ ∧
      R.upperPush 2 p d = (G.ref n).upperPush d p j.succ at hr2
    have hn (i : Fin 3) : 0 ≤ R.lowerPush i p d ∧ 0 ≤ R.upperPush i p d := by
      constructor
      · simpa only [R.lower_zero i p] using (R.lowerPush i p).mono (show (0 : ℝ≥0) ≤ d from bot_le)
      · simpa only [R.upper_zero i p] using (R.upperPush i p).mono (show (0 : ℝ≥0) ≤ d from bot_le)
    constructor
    · change 0 ≤ R.lowerPush 0 p d + R.upperPush 0 p d + R.lowerPush 2 p d + R.upperPush 2 p d
      linarith only [(hn 0).1,(hn 0).2,(hn 2).1,(hn 2).2]
    · change R.lowerPush 0 p d + R.upperPush 0 p d + R.lowerPush 2 p d + R.upperPush 2 p d ≤ M p
      rw [hr0.1,hr0.2,hr2.1,hr2.2,hL'.1,hL'.2,hU'.1,hU'.2]
      have hnon (k : StieltjesFunction ℝ≥0) (hk : k 0 = 0) : 0 ≤ k s.val := by
        simpa only [hk] using k.mono (show (0 : ℝ≥0) ≤ s.val from bot_le)
      dsimp only [M]
      linarith only [(L.lower p).mono hd,(L.upper p).mono hd,(U.lower p).mono hd,(U.upper p).mono hd,
        hnon (L.lower p) (L.lower_zero p),hnon (L.upper p) (L.upper_zero p),
        hnon (U.lower p) (U.lower_zero p),hnon (U.upper p) (U.upper_zero p)]
  have hI : Integrable V (P N) := hM.mono' hm (hv.mono fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2)
  exact ⟨hI,integral_mono_ae hI hM (hv.mono fun _ h => h.2)⟩

set_option maxHeartbeats 2400000 in
theorem exists_coincidentInteriorRegulators_of_wallRegulators
    (N : ℕ) (c : ℝ) (n : ℕ) (hn : n < N) (j : Fin n) (T : ℝ≥0) (hT : 0 < T)
    (L : CoincidentCoordinateRegulators N c n j.castSucc T)
    (U : CoincidentCoordinateRegulators N c n j.succ T)
    (wallMeas : ∀ (s : PositiveBrownianTime) (G : CoincidentRestartArray N c s)
      (_hG : ∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t, (G.ref k).path t p = coincidentRow N c k (s.val+t) p)
      (R : CoincidentIntervalRestart N c s n j G) (d : ℝ≥0),
      AEStronglyMeasurable (intervalWallVariation R.lowerPush R.upperPush d) (P N)) :
    ∃ Q : IntegrableInitialContactPushes (P N) (coincidentInteriorWallData N c n j) T,
      ∃ R : CoincidentCoordinateRegulators N c (n+1) j.castSucc.succ T,
        R.lower = Q.lower ∧ R.upper = Q.upper := by
  let s (m : ℕ) : PositiveBrownianTime := ⟨initialContactTime m,initialContactTime_pos m⟩
  let G (m : ℕ) : CoincidentRestartArray N c (s m) := (exists_coincidentArray_restart N c (s m)).choose
  have hG (m : ℕ) : ∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t,
      ((G m).ref k).path t p = coincidentRow N c k ((s m).val+t) p :=
    (exists_coincidentArray_restart N c (s m)).choose_spec
  let R (m : ℕ) := Classical.choice (exists_coincidentIntervalRestart N c (s m) n hn j (G m) (hG m))
  let A (t : ℝ≥0) (m : ℕ) (p : Driver N) :=
    (R m).lowerPush 1 p (t-(s m).val) + (R m).upperPush 1 p (t-(s m).val)
  let D := coincidentInteriorWallData N c n j
  have hD : ∀ᵐ p ∂P N, ∃ hs : ∀ t : ℝ≥0, 0 < t → (D p).lower t < (D p).upper t,
      ∀ t m, A t m p = (D p).delayedLowerPush hs m t + (D p).delayedUpperPush hs m t := by
    filter_upwards [ae_all_iff.mpr fun m => (R m).interior_regulators,
      coincidentRow_strict_all_positive N c] with p hp hStrict
    have hSep (t : ℝ≥0) (ht : 0 < t) : (D p).lower t < (D p).upper t :=
      hStrict n hn.le t ht Fin.castSucc_lt_succ
    refine ⟨hSep,?_⟩
    intro t m
    obtain ⟨hs,hL,hU⟩ := hp m
    change (R m).lowerPush 1 p (t-(s m).val) + (R m).upperPush 1 p (t-(s m).val) =
      ((D p).positiveRestart hs (s m).val (s m).property).lowerPush (t-(s m).val) +
      ((D p).positiveRestart hs (s m).val (s m).property).upperPush (t-(s m).val)
    rw [hL,hU]
  have hM (t : ℝ≥0) (m : ℕ) : AEStronglyMeasurable (A t m) (P N) :=
    aestronglyMeasurable_intervalPushes_total _ (R m).path_adapted
      (Eventually.of_forall (R m).path_continuous) _ _
      (Eventually.of_forall ((R m).continuous_lower 1)) (Eventually.of_forall ((R m).continuous_upper 1))
      ((R m).net_adapted 1) ((R m).stays_in_interval.mono fun _ h t => (h t).2.2)
      (R m).interior_solution _
  let C := max 0 ((∫ p, coincidentRowsDominator N c T p ∂P N)/2 +
    2*(∫ p, (L.lower p T + L.upper p T) + (U.lower p T + U.upper p T) ∂P N) +
    9*(∫ r in Ioc (0 : ℝ) (T : ℝ), brownianEntranceInverseGapExpectation j.castSucc j.succ c r))
  have hEst (m : ℕ) : Integrable (A T m) (P N) ∧ (∫ p, A T m p ∂P N) ≤ C := by
    by_cases hsT : (s m).val ≤ T
    · have hd : (s m).val + (T-(s m).val) ≤ T := (add_tsub_cancel_of_le hsT).le
      have hWall := integral_coincidentIntervalWall_bound (R m) (hG m) hd L U
        (wallMeas (s m) (G m) (hG m) (R m) _)
      have hI := (R m).integral_interiorPushes_le hn (T-(s m).val) T hT hd hWall.1
      refine ⟨hI.1,le_trans ?_ (le_max_right _ _)⟩
      change (∫ p, (R m).lowerPush 1 p (T-(s m).val) +
        (R m).upperPush 1 p (T-(s m).val) ∂P N) ≤ _
      linarith only [hI.2,hWall.2]
    · have hz : A T m = 0 := by
        funext p
        simp [A,tsub_eq_zero_of_le (le_of_not_ge hsT),(R m).lower_zero,(R m).upper_zero]
      rw [hz]
      exact ⟨integrable_zero _ _ _, by simpa only [integral_zero'] using (le_max_left 0 _)⟩
  have hb := ae_bounded_of_integral_le_of_ae_monotone (A T) (fun m => (hEst m).1)
    (ae_delayedTotal_monotone_nonneg D T (A T) (hD.mono fun _ ⟨hs,he⟩ => ⟨hs,he T⟩))
    ⟨C,fun m => (hEst m).2⟩
  obtain ⟨Q⟩ := exists_integrableInitialContactPushes_of_ae_bounded D T hT A hD hM
    (fun m => (hEst m).1) hb C (fun m => (hEst m).2)
  refine ⟨Q,⟨Q.lower,Q.upper,Q.continuous_lower,Q.continuous_upper,Q.lower_zero,Q.upper_zero,
    Q.total_integrable,?_,?_⟩,rfl,rfl⟩
  · filter_upwards [Q.solution] with p hp t
    obtain ⟨S,hPath,hL,hU,_,_⟩ := hp
    have h := S.decomposition t
    rw [hPath,coincidentInteriorWallData_path,hL,hU] at h
    exact h
  · intro a G' hG'
    obtain ⟨R',hR'⟩ := coincidentArray_restart_stieltjesPushReadout N c a n hn j G' hG'
    filter_upwards [Q.solution,R'.readout,hR'] with p hp hRef hReg t
    obtain ⟨S,_,hL,hU,hs,hS⟩ := hp
    obtain ⟨hs',hrL,hrU⟩ := hReg
    have h := hS a.val a.property
    rw [← (hRef t).1,← (hRef t).2,hrL,hrU,← h.1,← h.2]
    change S.lowerPush (a.val+t) - S.lowerPush a.val = _ ∧
      S.upperPush (a.val+t) - S.upperPush a.val = _
    rw [hL,hU]
    exact ⟨rfl,rfl⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
