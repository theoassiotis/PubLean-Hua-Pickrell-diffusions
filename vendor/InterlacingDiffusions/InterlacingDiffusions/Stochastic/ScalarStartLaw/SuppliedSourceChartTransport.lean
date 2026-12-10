module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedReflectedChartLaw
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedLifetime

/-! Joint law of the two actual rows on the common ranked compact chart.
The lower drift is the original dual drift and the reflected upper drift
is the original primal drift. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialDualClock
open RandomInitialTwoLevelCompactStage (rawX clock wall_mem_inner lower_lt_upper lower upper)

section WallBounds

variable {Ω ι : Type*} {n : ℕ}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {z : ℝ} {E inner outer : ScalarInteriorExhaustion I z}
  {y : Ω → Fin (n+1) → ℝ}
  (F : ∀ j (i : Fin (n+1)), RandomInitialInteriorPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun r => Real.sqrt (2*a r)) (fun r => deriv a r-b r)
    (E.lower j) (E.upper j) (fun ω => y ω i) (scalarInteriorHorizon j))
  (w : InterlacingWallIndices ι (Fin (n+1)))
  (j : ℕ) (hy : ∀ ω, StrictMono (y ω))
  (hY₀ : ∀ ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))
  (hYIn : Icc (E.lower j) (E.upper j) ⊆ Ioo (inner.lower j) (inner.upper j))
  (hPad : outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)

include hy hY₀ hYIn hPad in
private theorem rankedStageWalls_bounded (ω : Ω) (t : ℝ≥0) (i : ι) :
    outer.lower j ≤ RandomInitialTwoLevelCompactStage.lower F w outer j i ω t ∧
      RandomInitialTwoLevelCompactStage.upper F w outer j i ω t ≤ outer.upper j := by
  have h (k : Fin (n+1)) : walls F j t ω k ∈ Ioo (inner.lower j) (inner.upper j) :=
    hYIn (walls_bounds F j ω t (hy ω) (hY₀ ω) k)
  constructor
  · cases hk : w.lower i with
    | none =>
      simp only [RandomInitialTwoLevelCompactStage.lower,InterlacingWallIndices.wall,hk,
        ContinuousMap.const_apply,le_refl]
    | some k =>
      simpa only [RandomInitialTwoLevelCompactStage.lower,InterlacingWallIndices.wall,hk,
        wallPath_apply] using hPad.1.le.trans (h k).1.le
  · cases hk : w.upper i with
    | none =>
      simp only [RandomInitialTwoLevelCompactStage.upper,InterlacingWallIndices.wall,hk,
        ContinuousMap.const_apply,le_refl]
    | some k =>
      simpa only [RandomInitialTwoLevelCompactStage.upper,InterlacingWallIndices.wall,hk,
        wallPath_apply] using (h k).2.le.trans hPad.2.le

private theorem rankedStageWalls_adapted (i : ι) :
    Adapted ℱ (fun t ω => RandomInitialTwoLevelCompactStage.lower F w outer j i ω t) ∧
      Adapted ℱ (fun t ω => RandomInitialTwoLevelCompactStage.upper F w outer j i ω t) := by
  have h (k : Fin (n+1)) : Adapted ℱ (fun t ω => wallPath F j k ω t) :=
    fun t => (wallPath_adapted F j k t).measurable
  exact ⟨InterlacingWallIndices.wall_adapted ℱ _ _ _ i h,
    InterlacingWallIndices.wall_adapted ℱ _ _ _ i h⟩

end WallBounds

/-- One common deterministic chart for both models yields the same
joint killed observation law. The upper and lower fields in a live
value are the two physical rows at that time. -/
theorem suppliedRankedCompactStage_killed_identDistrib
    {Ω Ω' ι δ : Type*} {n : ℕ} [Fintype ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {Bs : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {Cs : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω' → ℝ}
    (hBs : ∀ i, IsBrownianReal (Bs i) P) (hBsa : ∀ i, StronglyAdapted ℱ (Bs i))
    (hBsi : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Bs i t ω-Bs i s ω) inferInstance) (ℱ s) P)
    (hCs : ∀ i, IsBrownianReal (Cs i) Q) (hCsa : ∀ i, StronglyAdapted 𝒢 (Cs i))
    (hCsi : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Cs i t ω-Cs i s ω) inferInstance) (𝒢 s) Q)
    (driver : (ι ⊕ Fin (n+1)) → ℝ≥0 → δ) (initial : Fin (n+1) → δ)
    (W : Ω → δ → ℝ) (W' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, W ω (driver i t) = Bs i t ω)
    (hW' : ∀ i ω t, W' ω (driver i t) = Cs i t ω)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hnull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} {z : ℝ} (R : ScalarDiffusionRegularOn a b I)
    (E inner outer : ScalarInteriorExhaustion I z) (w : InterlacingWallIndices ι (Fin (n+1)))
    (x : ι → I)
    (F : ∀ j (i : Fin (n+1)), RandomInitialInteriorPrefix P (Bs (.inr i)) (hBs (.inr i)) ℱ
      (hBsa (.inr i)) (hBsi (.inr i)) (fun r => Real.sqrt (2*a r)) (fun r => deriv a r-b r)
      (E.lower j) (E.upper j) (fun ω => W ω (initial i)) (scalarInteriorHorizon j))
    (G : ∀ j (i : Fin (n+1)), RandomInitialInteriorPrefix Q (Cs (.inr i)) (hCs (.inr i)) 𝒢
      (hCsa (.inr i)) (hCsi (.inr i)) (fun r => Real.sqrt (2*a r)) (fun r => deriv a r-b r)
      (E.lower j) (E.upper j) (fun ω => W' ω (initial i)) (scalarInteriorHorizon j))
    (S : ∀ j, CompactCoordinatePrefixFamily P
      (fun i => Bs (.inl i)) (fun i => hBs (.inl i)) ℱ (fun i => hBsa (.inl i))
      (fun i => hBsi (.inl i)) (fun r => Real.sqrt (2*a r)) b (outer.lower j) (outer.upper j)
      (scalarInteriorHorizon j) (RandomInitialTwoLevelCompactStage.lower F w outer j)
      (RandomInitialTwoLevelCompactStage.upper F w outer j) (fun i _ => (x i).val))
    (S' : ∀ j, CompactCoordinatePrefixFamily Q
      (fun i => Cs (.inl i)) (fun i => hCs (.inl i)) 𝒢 (fun i => hCsa (.inl i))
      (fun i => hCsi (.inl i)) (fun r => Real.sqrt (2*a r)) b (outer.lower j) (outer.upper j)
      (scalarInteriorHorizon j) (RandomInitialTwoLevelCompactStage.lower G w outer j)
      (RandomInitialTwoLevelCompactStage.upper G w outer j) (fun i _ => (x i).val))
    (hPad : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j)
    (hYIn : ∀ j, Icc (E.lower j) (E.upper j) ⊆ Ioo (inner.lower j) (inner.upper j))
    (hy : ∀ ω, StrictMono (fun i => W ω (initial i)))
    (hy' : ∀ ω, StrictMono (fun i => W' ω (initial i)))
    (hY₀ : ∀ j ω i, W ω (initial i) ∈ Ioo (E.lower j) (E.upper j))
    (hY₀' : ∀ j ω i, W' ω (initial i) ∈ Ioo (E.lower j) (E.upper j))
    (L Ly : ℝ≥0) (hb : LipschitzOnWith L b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hLaw : IdentDistrib W W' P Q) (j : ℕ) :
    IdentDistrib (fun ω => (W ω,fun t => if t < clock F w x outer inner S j ω
      then Sum.inr (rawX F w x outer S j t ω,raw F j t ω)
      else (Sum.inl () : Unit ⊕ ((ι → ℝ) × (Fin (n+1) → ℝ)))))
      (fun ω => (W' ω,fun t => if t < clock G w x outer inner S' j ω
        then Sum.inr (rawX G w x outer S' j t ω,raw G j t ω) else Sum.inl ())) P Q := by
  have hAl : outer.lower j < E.lower j := (hPad j).1.trans
    (hYIn j ⟨le_rfl,((E.lower_initial j).trans (E.upper_initial j)).le⟩).1
  have hUC : E.upper j < outer.upper j :=
    (hYIn j ⟨((E.lower_initial j).trans (E.upper_initial j)).le,le_rfl⟩).2.trans (hPad j).2
  have hnoiseOuter : ∀ s ∈ Icc (outer.lower j) (outer.upper j),
      ∀ r ∈ Icc (outer.lower j) (outer.upper j), s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r| :=
    fun s hs r hr => hnoise s (outer.inside j hs) r (outer.inside j hr)
  have ha := R.diffusion.continuousOn.mono (outer.inside j)
  have hY := suppliedLowerChart_joint_identDistrib
    (fun i => hBs (.inr i)) (fun i => hBsa (.inr i)) (fun i => hBsi (.inr i))
    (fun i => hCs (.inr i)) (fun i => hCsa (.inr i)) (fun i => hCsi (.inr i))
    (fun i => driver (.inr i)) initial W W' (fun i => hW (.inr i)) (fun i => hW' (.inr i))
    hnull hnull' E F G j hAl hUC Ly (hyb.mono (outer.inside j)) ha hρ K hnoiseOuter
    (fun i ω => hY₀ j ω i) (fun i ω => hY₀' j ω i) hLaw
  have hUpper := rankedCappedUpper_joint_identDistrib_on_Icc
    (fun i => hBs (.inl i)) (fun i => hBsa (.inl i)) (fun i => hBsi (.inl i))
    (fun i => hCs (.inl i)) (fun i => hCsa (.inl i)) (fun i => hCsi (.inl i))
    (fun i => driver (.inl i)) W W' (fun i => hW (.inl i)) (fun i => hW' (.inl i))
    (stageClock F j) (stageClock G j) (walls F j) (walls G j) hnull hnull'
    ((outer.lower_initial j).trans (outer.upper_initial j)).le
    L (hb.mono (outer.inside j)) ((continuousOn_const.mul ha).sqrt) hρ K hnoiseOuter
    w (S j) (S' j)
    (fun i => (rankedStageWalls_adapted F w (outer := outer) j i).1)
    (fun i => (rankedStageWalls_adapted F w (outer := outer) j i).2)
    (fun i => (rankedStageWalls_adapted G w (outer := outer) j i).1)
    (fun i => (rankedStageWalls_adapted G w (outer := outer) j i).2)
    (fun i ω t _ => lower_lt_upper F w outer inner hPad hYIn hy hY₀ j ω t i)
    (fun i ω t _ => lower_lt_upper G w outer inner hPad hYIn hy' hY₀' j ω t i)
    (fun i ω t _ => rankedStageWalls_bounded F w j hy (hY₀ j) (hYIn j) (hPad j) ω t i)
    (fun i ω t _ => rankedStageWalls_bounded G w j hy' (hY₀' j) (hYIn j) (hPad j) ω t i)
    (fun i => Eventually.of_forall fun ω => by
      have h := rankedStageInputFromLower_eq_actual F outer w x j i ω
      rwa [lowerStageReadout_eq_actual F j ω] at h)
    (fun i => Eventually.of_forall fun ω => by
      have h := rankedStageInputFromLower_eq_actual G outer w x j i ω
      rwa [lowerStageReadout_eq_actual G j ω] at h)
    hY
  have hKilled := compactKilledPair_joint_identDistrib_of_cappedLaw W W'
    (stageSensor F j) (stageSensor G j) (scalarInteriorHorizon j) (inner.lower j) (inner.upper j)
    (rawX F w x outer S j) (rawX G w x outer S' j) (walls F j) (walls G j)
    (Eventually.of_forall (S j).continuous) (Eventually.of_forall (S' j).continuous) hUpper
  apply (IdentDistrib.of_ae_eq hKilled.aemeasurable_fst ?_).symm.trans
    (hKilled.trans (IdentDistrib.of_ae_eq hKilled.aemeasurable_snd ?_))
  · apply Eventually.of_forall
    intro ω
    refine Prod.ext rfl (funext fun t => ?_)
    change (if t < clock F w x outer inner S j ω then
      Sum.inr (rawX F w x outer S j t ω,walls F j t ω) else Sum.inl ()) = _
    by_cases ht : t < clock F w x outer inner S j ω
    · have ht' := ht.le.trans (RandomInitialTwoLevelCompactStage.clock_le_wall F w x outer inner S j ω)
      simp only [ite_eq_left ht,walls_eq_raw F j ω ht']
    · simp only [ite_eq_right ht]
  · apply Eventually.of_forall
    intro ω
    refine Prod.ext rfl (funext fun t => ?_)
    change (if t < clock G w x outer inner S' j ω then
      Sum.inr (rawX G w x outer S' j t ω,walls G j t ω) else Sum.inl ()) = _
    by_cases ht : t < clock G w x outer inner S' j ω
    · have ht' := ht.le.trans (RandomInitialTwoLevelCompactStage.clock_le_wall G w x outer inner S' j ω)
      simp only [ite_eq_left ht,walls_eq_raw G j ω ht']
    · simp only [ite_eq_right ht]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
