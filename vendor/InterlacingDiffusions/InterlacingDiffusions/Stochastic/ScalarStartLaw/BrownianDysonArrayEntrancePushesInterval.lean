module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesIto

/-! Actual three-coordinate positive restarts of the coincident Brownian array. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Reflection InterlacingDiffusions.Multilevel InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
local notation "F" N => constructedBrownianDriverFiltration (BrownianGTDriverIndex N)
local notation "Fs" => (fun N s => brownianGTShiftFiltration (F N) s)
local notation "Bₛ" => coincidentIntervalDriver
local notation "Xₛ" => coincidentIntervalPath

abbrev CoincidentRestartArray (N : ℕ) (c : ℝ) (s : PositiveBrownianTime) :=
  let H := constructedBrownianGTDriver_shiftedBasis N s.val
  BrownianGTArrayOnBasis (B := brownianGTShiftDriver (constructedBrownianGTDriver N) s.val)
    H.brownian H.adapted H.increment_indep (coincidentGibbsObservation N c s.val) N
    (coincidentTopEntrance N c s)

/-- The stochastic inputs to the interval Itô estimate, with the three
coordinates retaining both actual normalized Stieltjes pushes. -/
structure CoincidentIntervalRestart (N : ℕ) (c : ℝ) (s : PositiveBrownianTime)
    (n : ℕ) (j : Fin n) (G : CoincidentRestartArray N c s) where
  brownian : ∀ i, IsBrownianReal (Bₛ N n j s.val i) (P N)
  driver_adapted : ∀ i, StronglyAdapted (Fs N s.val) (Bₛ N n j s.val i)
  increment_indep : ∀ i u v, u ≤ v →
    Indep (MeasurableSpace.comap (fun p => Bₛ N n j s.val i v p-Bₛ N n j s.val i u p) inferInstance)
      (Fs N s.val u) (P N)
  cross_indep : ∀ i k, i ≠ k → ∀ u v, u ≤ v →
    IndepFun (fun p => Bₛ N n j s.val i v p-Bₛ N n j s.val i u p)
      (fun p => Bₛ N n j s.val k v p-Bₛ N n j s.val k u p) (P N)
  joint_indep : ∀ i k, i ≠ k → ∀ u v, u ≤ v →
    Indep (MeasurableSpace.comap (fun p =>
      (Bₛ N n j s.val i v p-Bₛ N n j s.val i u p,Bₛ N n j s.val k v p-Bₛ N n j s.val k u p)) inferInstance)
      (Fs N s.val u) (P N)
  path_adapted : StronglyAdapted (Fs N s.val) (Xₛ N c n j s.val)
  path_continuous : ∀ p, Continuous (fun t => Xₛ N c n j s.val t p)
  lowerPush : Fin 3 → (Driver N) → StieltjesFunction ℝ≥0
  upperPush : Fin 3 → (Driver N) → StieltjesFunction ℝ≥0
  continuous_lower : ∀ i p, Continuous (lowerPush i p)
  continuous_upper : ∀ i p, Continuous (upperPush i p)
  lower_zero : ∀ i p, lowerPush i p 0 = 0
  upper_zero : ∀ i p, upperPush i p 0 = 0
  net_adapted : ∀ i, StronglyAdapted (Fs N s.val) (fun t p => lowerPush i p t - upperPush i p t)
  unit_equation : ∀ i T, (fun p => Xₛ N c n j s.val T p i - Xₛ N c n j s.val 0 p i -
      (lowerPush i p T - upperPush i p T)) =ᵐ[P N]
    continuousLocalIto (brownian i) (Fs N s.val) (driver_adapted i) (increment_indep i)
      (fun _ _ => (1 : ℝ)) (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) T
  readout : ∀ i, ∀ᵐ p ∂P N, ∀ t,
    lowerPush i p t = (G.ref (coincidentIntervalRow n i)).lowerPush t p (coincidentIntervalCoordinate n j i) ∧
    upperPush i p t = (G.ref (coincidentIntervalRow n i)).upperPush t p (coincidentIntervalCoordinate n j i)
  stays_in_interval : ∀ᵐ p ∂P N, ∀ t,
    Xₛ N c n j s.val t p 0 ≤ Xₛ N c n j s.val t p 1 ∧
    Xₛ N c n j s.val t p 1 ≤ Xₛ N c n j s.val t p 2 ∧
    Xₛ N c n j s.val t p 0 < Xₛ N c n j s.val t p 2
  interior_solution : ∀ᵐ p ∂P N, ∃ (z l r : C(ℝ≥0, ℝ)) (S : TwoWallSolution z l r),
    (∀ t, Xₛ N c n j s.val t p 0 = l t ∧ Xₛ N c n j s.val t p 1 = S.path t ∧ Xₛ N c n j s.val t p 2 = r t) ∧
    lowerPush 1 p = S.lowerPush ∧ upperPush 1 p = S.upperPush
  interior_regulators : ∀ᵐ p ∂P N, ∃ hsep : ∀ t : ℝ≥0, 0 < t →
    (coincidentInteriorWallData N c n j p).lower t < (coincidentInteriorWallData N c n j p).upper t,
    lowerPush 1 p = ((coincidentInteriorWallData N c n j p).positiveRestart hsep s.val s.property).lowerPush ∧
    upperPush 1 p = ((coincidentInteriorWallData N c n j p).positiveRestart hsep s.val s.property).upperPush

set_option maxHeartbeats 2600000 in
/-- Assemble the actual interval from the original positions and reference
stochastic equations at any strictly positive start. -/
theorem exists_coincidentIntervalRestart (N : ℕ) (c : ℝ) (s : PositiveBrownianTime)
    (n : ℕ) (hn : n < N) (j : Fin n) (G : CoincidentRestartArray N c s)
    (hG : ∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t, (G.ref k).path t p = coincidentRow N c k (s.val+t) p) :
    Nonempty (CoincidentIntervalRestart N c s n j G) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    let n := m+1
    let H := constructedBrownianGTDriver_shiftedBasis N s.val
    have hm : m < N := (Nat.lt_succ_self m).trans hn
    obtain ⟨RL⟩ := G.exists_stieltjesPushReadout m hm j.castSucc H.null_initial
    obtain ⟨RU⟩ := G.exists_stieltjesPushReadout m hm j.succ H.null_initial
    obtain ⟨RM,hM⟩ := coincidentArray_restart_stieltjesPushReadout N c s n hn j G hG
    let L : Fin 3 → (Driver N) → StieltjesFunction ℝ≥0 := ![RL.lower,RM.lower,RU.lower]
    let U : Fin 3 → (Driver N) → StieltjesFunction ℝ≥0 := ![RL.upper,RM.upper,RU.upper]
    have hDrv := coincidentIntervalDriver_cross_joint N n hn j s.val
    refine ⟨{
      brownian := fun i => H.brownian (coincidentIntervalRow n i) (coincidentIntervalCoordinate n j i),
      driver_adapted := fun i => H.adapted (coincidentIntervalRow n i) (coincidentIntervalCoordinate n j i),
      increment_indep := fun i => H.increment_indep (coincidentIntervalRow n i) (coincidentIntervalCoordinate n j i),
      cross_indep := hDrv.1, joint_indep := hDrv.2,
      lowerPush := L, upperPush := U,
      path_adapted := ?_, path_continuous := ?_,
      continuous_lower := ?_, continuous_upper := ?_, lower_zero := ?_, upper_zero := ?_,
      net_adapted := ?_, unit_equation := ?_, readout := ?_, stays_in_interval := ?_, interior_solution := ?_,
      interior_regulators := hM }⟩
    · intro t
      have hm (i : Fin 3) : StronglyMeasurable[Fs N s.val t] (fun p => Xₛ N c n j s.val t p i) := by
        rw [brownianGTShiftFiltration_apply]
        change StronglyMeasurable[(F N) (s.val+t)] (fun p =>
          coincidentRow N c (coincidentIntervalRow n i) (s.val+t) p (coincidentIntervalCoordinate n j i))
        exact (continuous_apply (coincidentIntervalCoordinate n j i)).comp_stronglyMeasurable
          (coincidentRow_stronglyAdapted N c (coincidentIntervalRow n i) (s.val+t))
      let : MeasurableSpace (Driver N) := Fs N s.val t
      exact (Measurable.of_eval fun i => (hm i).measurable).stronglyMeasurable
    · intro p
      exact continuous_pi fun i => (continuous_apply _).comp
        ((continuous_coincidentRow N c (coincidentIntervalRow n i) p).comp (continuous_const.add continuous_id))
    · intro i
      fin_cases i
      · exact RL.continuous_lower
      · exact RM.continuous_lower
      · exact RU.continuous_lower
    · intro i
      fin_cases i
      · exact RL.continuous_upper
      · exact RM.continuous_upper
      · exact RU.continuous_upper
    · intro i
      fin_cases i
      · exact RL.lower_zero
      · exact RM.lower_zero
      · exact RU.lower_zero
    · intro i
      fin_cases i
      · exact RL.upper_zero
      · exact RM.upper_zero
      · exact RU.upper_zero
    · intro i
      fin_cases i
      · exact RL.net_adapted
      · exact RM.net_adapted
      · exact RU.net_adapted
    · have hIt (k : ℕ) (hk : k < N) (i : Fin (k+2))
          (R : BrownianGTStieltjesPushReadout G k i) (T : ℝ≥0) :
          (fun p => coincidentRow N c (k+1) (s.val+T) p i - coincidentRow N c (k+1) (s.val+0) p i -
            (R.lower p T - R.upper p T)) =ᵐ[P N]
          continuousLocalIto (H.brownian (k+1) i) (Fs N s.val)
            (H.adapted (k+1) i) (H.increment_indep (k+1) i)
            (fun _ _ => (1 : ℝ)) (fun _ => stronglyMeasurable_const)
            (Eventually.of_forall fun _ => continuous_const) T := by
        filter_upwards [R.ae_unit_ito_equation hk T,hG] with p hI hR
        rw [← congrFun (hR (k+1) (Nat.succ_le_of_lt hk) T) i,
          ← congrFun (hR (k+1) (Nat.succ_le_of_lt hk) 0) i]
        exact hI
      intro i T
      fin_cases i
      · exact hIt m hm j.castSucc RL T
      · exact hIt n hn j.castSucc.succ RM T
      · exact hIt m hm j.succ RU T
    · intro i
      fin_cases i
      · exact RL.readout
      · exact RM.readout
      · exact RU.readout
    · filter_upwards [coincidentRow_strict_all_positive N c] with p hp t
      have h := coincidentRow_interlaces N c n (s.val+t) p
      have hw : coincidentRow N c (n+1) (s.val+t) p j.castSucc.succ ≤
          coincidentRow N c n (s.val+t) p j.succ := by
        have h' := (h j.succ).1
        change coincidentRow N c (n+1) (s.val+t) p j.succ.castSucc ≤
          coincidentRow N c n (s.val+t) p j.succ at h'
        simpa only [Fin.succ_castSucc] using h'
      exact ⟨(h j.castSucc).2,hw,hp n hn.le (s.val+t)
        (s.property.trans_le (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ t from bot_le))) Fin.castSucc_lt_succ⟩
    · filter_upwards [hM] with p hp
      obtain ⟨hsep,hL,hU⟩ := hp
      let D := coincidentInteriorWallData N c n j p
      let S := D.positiveRestart hsep s.val s.property
      refine ⟨_,_,_,S,?_,hL,hU⟩
      intro t
      refine ⟨rfl,?_,rfl⟩
      exact ((D.positiveRestart_path_apply hsep s.val s.property t).trans
        (coincidentInteriorWallData_path N c n j p (s.val+t))).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
