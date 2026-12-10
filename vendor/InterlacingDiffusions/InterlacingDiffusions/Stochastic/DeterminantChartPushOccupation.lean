module

public import InterlacingDiffusions.Stochastic.DeterminantChartPushCost

/-! The two determinant occupation estimates on the actual lower
positions give a finite majorant for the common joint stopped cost. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace InterlacingDiffusions.Stochastic

open PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

local notation "Y" => (Fin (n+1) → ℝ)
local notation "Pair" => ((ι → ℝ) × Y)
local notation "PPath" => C(PositiveTime,Pair)
local notation "Tail" => C(PositiveTime,ReflectedPathValues ι (Fin (n+1)))
local notation "read" => (⟨Prod.snd,continuous_snd⟩ : C(Pair,Y))

/-- The logarithmic correction on actual lower chart survival. -/
def lowerDeterminantLogOccupation (a : ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ)
    (l u : ℝ) (i : Fin (n+1)) (q : ℝ × PPath) : ℝ :=
  (puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (n+1)) q.1).indicator
    (fun p =>
      let y := (p (positiveTimeOfReal q.1)).2
      Real.sqrt (2*a (y i))*(deriv (fun r => evaluationDeterminant g (Function.update y i r)) (y i) /
        evaluationDeterminant g y)) q.2

/-- The physical adjacent inverse gap on actual lower chart survival. -/
def lowerAdjacentGapOccupation (l u : ℝ) (i : Fin n) (q : ℝ × PPath) : ℝ :=
  (puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (n+1)) q.1).indicator
    (fun p => ((p (positiveTimeOfReal q.1)).2 i.succ-(p (positiveTimeOfReal q.1)).2 i.castSucc)⁻¹) q.2

/-- A finite absolute-time majorant for the physical stopped chart
estimate. The integrability inputs may use two larger lower-only charts,
and the smaller clock is always the full upper-and-lower path clock. -/
theorem exists_physicalChartPushCost_occupationMajorant
    (a : ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ) (H : Y → ℝ) (hH : ContDiff ℝ 2 H)
    {l u lLog uLog lGap uGap : ℝ}
    (hLogSub : Ioo l u ⊆ Ioo lLog uLog) (hGapSub : Ioo l u ⊆ Ioo lGap uGap)
    (hEq : ∀ y : Y, (∀ i, y i ∈ Icc l u) → H =ᶠ[𝓝 y] evaluationDeterminant g)
    (D K α : ℝ≥0) (T : ℝ≥0)
    (P : Measure PPath) (N : Measure Tail) [IsProbabilityMeasure N]
    (hProject : N.map positiveTimeReflectedPositions = P)
    (F : Tail → C(ℝ≥0,Pair))
    (hAttach : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (hStrict : ∀ᵐ p ∂N, ∀ t : PositiveTime, StrictMono (p t).1.2)
    (hLog : ∀ i, Integrable (lowerDeterminantLogOccupation (ι := ι) a g lLog uLog i)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))
    (hGap : ∀ i, Integrable (lowerAdjacentGapOccupation (ι := ι) lGap uGap i)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P)) :
    let B := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
    ∃ G : ℝ × Tail → ℝ≥0∞, AEMeasurable G (B.prod N) ∧ (∫⁻ q, G q ∂B.prod N) < ∞ ∧
      ∀ᵐ q ∂B.prod N, q.1.toNNReal < continuousChartExit (jointIntervalChartSensor l u) T (F q.2) →
        ENNReal.ofReal ((α : ℝ)*physicalChartPushCost a l u H D K
          (q.2 (positiveTimeOfReal q.1)).1.2) ≤ G q := by
  intro B
  let Q := B.prod N
  let L (i : Fin (n+1)) (q : ℝ × Tail) := lowerDeterminantLogOccupation a g lLog uLog i
    (q.1,positiveTimeReflectedPositions q.2)
  let J (i : Fin n) (q : ℝ × Tail) := lowerAdjacentGapOccupation lGap uGap i
    (q.1,positiveTimeReflectedPositions q.2)
  have hL (i : Fin (n+1)) : Integrable (L i) Q :=
    integrable_timeCost_comp_positiveTimeReflectedPositions N B P hProject _ (hLog i)
  have hJ (i : Fin n) : Integrable (J i) Q :=
    integrable_timeCost_comp_positiveTimeReflectedPositions N B P hProject _ (hGap i)
  let A (q : ℝ × Tail) := (α : ℝ)*((D : ℝ) + (∑ i, |L i q|) + 3*(K : ℝ)*(∑ i, |J i q|))
  let G (q : ℝ × Tail) := ENNReal.ofReal (A q)
  have hA : Integrable A Q := by
    have hL' := integrable_finsetSum Finset.univ fun i _ => (hL i).abs
    have hJ' := integrable_finsetSum Finset.univ fun i _ => (hJ i).abs
    exact (((integrable_const (D : ℝ)).add hL').add (hJ'.const_mul (3*(K : ℝ)))).const_mul (α : ℝ)
  have hAPos : ∀ q, 0 ≤ A q := by intro q; dsimp [A]; positivity
  have hFinite : (∫⁻ q, G q ∂Q) < ∞ := lt_top_iff_ne_top.mpr
    ((lintegral_ofReal_ne_top_iff_integrable hA.aestronglyMeasurable (Eventually.of_forall hAPos)).mpr hA)
  refine ⟨G,hA.aemeasurable.ennreal_ofReal,hFinite,?_⟩
  have hTime : ∀ᵐ r : ℝ ∂B, r ∈ Ioc (0 : ℝ) (T : ℝ) := ae_restrict_mem measurableSet_Ioc
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := B) (ν := N)).ae hAttach,
    (Measure.quasiMeasurePreserving_snd (μ := B) (ν := N)).ae hStrict,
    (Measure.quasiMeasurePreserving_fst (μ := B) (ν := N)).ae hTime] with q hAt hS hP hGood
  let p := positiveTimeReflectedPositions q.2
  let s := positiveTimeOfReal q.1
  have hs : s.val = q.1.toNNReal := by rw [show s = _ from positiveTimeOfReal_of_pos hP.1]
  have hSame : p = puncture (F q.2) := by
    apply ContinuousMap.ext
    intro t
    exact (hAt t).symm
  have hStrict' (t : ℝ≥0) (ht : 0 < t) : StrictMono (F q.2 t).2 := by
    rw [hAt (⟨t,ht⟩ : PositiveTime)]
    exact hS ⟨t,ht⟩
  have hSmall := puncturedLowerChartSurvival_of_jointIntervalChartExit (F q.2) hStrict' s (by rwa [hs])
  have hOn : p ∈ puncturedChartSurvival read (interiorStrictChamber (Ioo l u) (n+1)) s :=
    hSame.symm ▸ hSmall
  have hL' : p ∈ puncturedChartSurvivalReal read (interiorStrictChamber (Ioo lLog uLog) (n+1)) q.1 :=
    ⟨hP.1,fun t ht => ⟨(hOn t ht).1,fun i => hLogSub ((hOn t ht).2 i)⟩⟩
  have hG' : p ∈ puncturedChartSurvivalReal read (interiorStrictChamber (Ioo lGap uGap) (n+1)) q.1 :=
    ⟨hP.1,fun t ht => ⟨(hOn t ht).1,fun i => hGapSub ((hOn t ht).2 i)⟩⟩
  let y := (q.2 s).1.2
  have hy (i : Fin (n+1)) : y i ∈ Icc l u :=
    Ioo_subset_Icc_self ((hOn s le_rfl).2 i)
  have hLogEq (i : Fin (n+1)) : compactChartLowerLogShift a l u H i y = L i q := by
    rw [compactChartLowerLogShift_eq_det hH g y (hEq y hy) i (hy i)]
    unfold L lowerDeterminantLogOccupation
    rw [indicator_of_mem hL']
    rfl
  have hGapEq (i : Fin n) : J i q = (y i.succ-y i.castSucc)⁻¹ := by
    unfold J lowerAdjacentGapOccupation
    rw [indicator_of_mem hG']
    rfl
  change ENNReal.ofReal ((α : ℝ)*physicalChartPushCost a l u H D K y) ≤ ENNReal.ofReal (A q)
  dsimp only [physicalChartPushCost,A]
  simp only [hLogEq,hGapEq]
  exact le_rfl

end InterlacingDiffusions.Stochastic
