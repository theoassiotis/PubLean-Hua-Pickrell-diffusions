module

public import InterlacingDiffusions.Reflection.InitialContactRegulatorsExtension
public import InterlacingDiffusions.Stochastic.ReflectedLipschitzDrift
public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! The additive drift equation in a closed moving interval, including
an initially collapsed gap. The path uses the closed-wall Skorokhod map. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Reflection
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {T : ℝ≥0}

/-- Add the actual time integral of the drift to the input path. The
closed moving walls and their initial compatibility are preserved. -/
def closedWallDriftData (D : ClosedWallData) (b : ℝ → ℝ) (hb : Continuous b)
    (y : C(CompactTime T, ℝ)) : ClosedWallData where
  input := D.input + compactExtend (reflectedDriftPrimitive b hb y)
  lower := D.lower
  upper := D.upper
  wall_order := D.wall_order
  initial_lower := by simpa only [ContinuousMap.add_apply,compactExtend_zero,
    reflectedDriftPrimitive_zero,add_zero] using D.initial_lower
  initial_upper := by simpa only [ContinuousMap.add_apply,compactExtend_zero,
    reflectedDriftPrimitive_zero,add_zero] using D.initial_upper

/-- The drift update followed by the closed-wall constraint on a compact
prefix. It remains well defined when both walls meet at time zero. -/
def closedWallDriftStep (D : ClosedWallData) (b : ℝ → ℝ) (hb : Continuous b)
    (y : C(CompactTime T, ℝ)) : C(CompactTime T, ℝ) :=
  compactRestrict T (closedWallMap (closedWallDriftData D b hb y))

/-- Fixed walls give a factor of two in the closed-wall drift iteration. -/
theorem lipschitzWith_closedWallDriftStep (D : ClosedWallData) (b : ℝ → ℝ)
    (L : ℝ≥0) (hb : LipschitzWith L b) :
    LipschitzWith (2*L*T) (closedWallDriftStep (T := T) D b hb.continuous) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  let y' := reflectedDriftPrimitive b hb.continuous y
  let z' := reflectedDriftPrimitive b hb.continuous z
  let ε : ℝ := (↑(L*T) : ℝ) * dist y z
  have hε : 0 ≤ ε := by positivity
  have hDrift : dist y' z' ≤ ε := (lipschitzWith_reflectedDriftPrimitive b L hb).dist_le_mul y z
  have hBound : ∀ s : ℝ≥0, |(closedWallDriftData D b hb.continuous y).input s -
      (closedWallDriftData D b hb.continuous z).input s| ≤ ε := by
    intro s
    have h := (ContinuousMap.dist_apply_le_dist (compactClamp T s) (f := y') (g := z')).trans hDrift
    rw [Real.dist_eq] at h
    change |(D.input s + y' (compactClamp T s)) - (D.input s + z' (compactClamp T s))| ≤ ε
    simpa only [add_sub_add_left_eq_sub] using h
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have h := closedWallMap_data_stability (closedWallDriftData D b hb.continuous y)
    (closedWallDriftData D b hb.continuous z) hε le_rfl le_rfl t.val
    (fun s _ => hBound s) (fun s _ => by simp [closedWallDriftData])
    (fun s _ => by simp [closedWallDriftData])
  change dist (closedWallMap (closedWallDriftData D b hb.continuous y) t.val)
    (closedWallMap (closedWallDriftData D b hb.continuous z) t.val) ≤ _
  rw [Real.dist_eq]
  simpa only [max_self,add_zero,ε,NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc] using h

/-- There is a unique continuous constrained path on a short prefix,
with no requirement of a positive initial wall gap. -/
theorem existsUnique_closedWall_lipschitz_drift_on_prefix
    (D : ClosedWallData) (b : ℝ → ℝ) (L : ℝ≥0) (hb : LipschitzWith L b)
    (hShort : 2*L*T < 1) :
    ∃! x : C(CompactTime T, ℝ), closedWallDriftStep D b hb.continuous x = x := by
  have h := show ContractingWith (2*L*T) (closedWallDriftStep (T := T) D b hb.continuous) from
    ⟨hShort,lipschitzWith_closedWallDriftStep (T := T) D b L hb⟩
  exact ⟨h.fixedPoint _,h.fixedPoint_isFixedPt,fun _ hx => h.fixedPoint_unique hx⟩

/-- The fixed point is adapted to the filtration of the supplied input
and walls. The compact prefix is extended by its terminal value. -/
theorem exists_closedWall_lipschitz_drift_adapted_on_prefix
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (D : Ω → ClosedWallData) (b : ℝ → ℝ) (L : ℝ≥0) (hb : LipschitzWith L b)
    (hShort : 2*L*T < 1)
    (hz : Adapted ℱ (fun t ω => (D ω).input t))
    (hl : Adapted ℱ (fun t ω => (D ω).lower t))
    (hu : Adapted ℱ (fun t ω => (D ω).upper t)) :
    ∃ X : Ω → C(CompactTime T, ℝ),
      (∀ ω, closedWallDriftStep (D ω) b hb.continuous (X ω) = X ω) ∧
      Adapted ℱ (fun t ω => compactExtend (X ω) t) := by
  let step (ω : Ω) := closedWallDriftStep (T := T) (D ω) b hb.continuous
  have hC (ω : Ω) : ContractingWith (2*L*T) (step ω) :=
    ⟨hShort,lipschitzWith_closedWallDriftStep (T := T) (D ω) b L hb⟩
  let X (ω : Ω) := (hC ω).fixedPoint (step ω)
  let U (n : ℕ) (ω : Ω) : C(CompactTime T, ℝ) := (step ω)^[n] 0
  have hStep (Y : Ω → C(CompactTime T, ℝ))
      (ha : Adapted ℱ (fun t ω => compactExtend (Y ω) t)) :
      Adapted ℱ (fun t ω => compactExtend (step ω (Y ω)) t) := by
    let drift (t : ℝ≥0) (ω : Ω) := b (compactExtend (Y ω) t)
    have hd : StronglyAdapted ℱ drift := fun t =>
      hb.continuous.comp_stronglyMeasurable (ha t).stronglyMeasurable
    have hIntegral : Adapted ℱ (fun t ω =>
        compactExtend (reflectedDriftPrimitive b hb.continuous (Y ω)) t) := by
      intro t
      change Measurable[ℱ t] (fun ω => compactExtend (reflectedDriftPrimitive b hb.continuous (Y ω)) t)
      have he : (fun ω => compactExtend (reflectedDriftPrimitive b hb.continuous (Y ω)) t) =
          fun ω => adaptedTimePrimitive drift (min t T) ω := by
        funext ω
        rw [compactExtend_apply,reflectedDriftPrimitive_apply]
        exact (adaptedTimePrimitive_eq_integral drift ω
          (hb.continuous.comp (compactExtend (Y ω)).continuous) (min t T)).symm
      rw [he]
      exact ((adaptedTimePrimitive_stronglyAdapted ℱ drift hd (min t T)).mono
        (ℱ.mono (min_le_left _ _))).measurable
    have hw := adapted_closedWallMap ℱ (fun ω => closedWallDriftData (D ω) b hb.continuous (Y ω))
      (fun t => (hz t).add (hIntegral t)) hl hu
    intro t
    change Measurable[ℱ t] (fun ω => closedWallMap (closedWallDriftData (D ω) b hb.continuous (Y ω)) (min t T))
    exact (hw (min t T)).mono (ℱ.mono (min_le_left _ _)) le_rfl
  have hU (n : ℕ) : Adapted ℱ (fun t ω => compactExtend (U n ω) t) := by
    induction n with
    | zero => exact fun _ => measurable_const
    | succ n ih =>
      simpa only [U,Function.iterate_succ_apply'] using hStep (U n) ih
  refine ⟨X,fun ω => (hC ω).fixedPoint_isFixedPt,?_⟩
  intro t
  let : MeasurableSpace Ω := ℱ t
  change Measurable (fun ω => compactExtend (X ω) t)
  apply measurable_of_tendsto_metrizable (fun n => hU n t)
  apply tendsto_pi_nhds.mpr
  intro ω
  have he : Continuous (fun u : C(CompactTime T, ℝ) => u (compactClamp T t)) :=
    continuous_eval_const _
  exact (he.continuousAt (x := X ω)).tendsto.comp ((hC ω).tendsto_iterate_fixedPoint 0)

/-- Bounded cumulative pushes of the unique positive-time restarts
recover both genuine classical regulators from time zero. -/
theorem exists_closedWall_lipschitz_drift_reflected_of_bounded_push
    (D : ClosedWallData) (b : ℝ → ℝ) (L : ℝ≥0) (hb : LipschitzWith L b)
    (hShort : 2*L*T < 1) (hT : 0 < T) (hSep : ∀ t : ℝ≥0, 0 < t → D.lower t < D.upper t)
    (hBdd : ∀ x : C(CompactTime T, ℝ), closedWallDriftStep D b hb.continuous x = x →
      let D' := closedWallDriftData D b hb.continuous x
      ∃ M : ℝ, ∀ a : ℝ≥0, ∀ ha : 0 < a, a ≤ T →
        (D'.positiveRestart hSep a ha).lowerPush (T-a) ≤ M ∧
        (D'.positiveRestart hSep a ha).upperPush (T-a) ≤ M) :
    ∃ x : C(CompactTime T, ℝ), ∃ S : TwoWallSolution
        (D.input + compactExtend (reflectedDriftPrimitive b hb.continuous x)) D.lower D.upper,
      compactRestrict T S.path = x := by
  obtain ⟨x,hx,_⟩ := existsUnique_closedWall_lipschitz_drift_on_prefix D b L hb hShort
  let D' := closedWallDriftData D b hb.continuous x
  obtain ⟨S,hS⟩ := D'.exists_twoWallSolution_of_bounded_positivePush hSep T hT (hBdd x hx)
  exact ⟨x,S,(congrArg (compactRestrict T) hS).trans hx⟩

end InterlacingDiffusions.Stochastic
