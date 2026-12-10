module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLowerCommonClock
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibrePaste
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualTraces

/-! Compare only the selected time-zero branch of an unbounded initial
fibre. The original measure and Brownian increments are used on every
branch, including branches of zero mass. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.RandomInitialDualClock

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem positivePartUntil_continuous {ζ : WithTop ℝ≥0} {p : ℝ≥0 → ℝ}
    (hp : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ → ContinuousAt p t)
    (he : ∀ d : ℝ≥0, ζ = (d : WithTop ℝ≥0) → ∃ s < d, ∀ t ∈ Ioo s d, p t ≤ 0) :
    Continuous (fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < ζ then max 0 (p t) else 0) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : WithTop ℝ≥0) < ζ
  · have hc : ContinuousAt (fun r => max (0 : ℝ) (p r)) t := continuousAt_const.max (hp t ht)
    apply hc.congr_of_eventuallyEq
    have hOpen : IsOpen {r : ℝ≥0 | (r : WithTop ℝ≥0) < ζ} := isOpen_Iio.preimage WithTop.continuous_coe
    filter_upwards [hOpen.mem_nhds ht] with r hr
    exact ite_eq_left hr
  · obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp
      (ne_of_lt ((le_of_not_gt ht).trans_lt (WithTop.coe_lt_top t)))
    have hdt : d ≤ t := WithTop.coe_le_coe.mp (hd ▸ le_of_not_gt ht)
    obtain ⟨s,hs,hOut⟩ := he d hd.symm
    have hConst : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) t := continuousAt_const
    apply hConst.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (hs.trans_le hdt)] with r hr
    by_cases hd' : r < d
    · have hlive : (r : WithTop ℝ≥0) < ζ := hd ▸ WithTop.coe_lt_coe.mpr hd'
      exact (ite_eq_left hlive).trans (max_eq_left (hOut r ⟨hr,hd'⟩))
    · exact ite_eq_right (by simpa only [← hd,WithTop.coe_lt_coe] using hd')

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y : Ω → Fin (n+1) → ℝ}

section Stage

variable (F : ∀ j i, RandomInitialInteriorPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun x => Real.sqrt (2*a x)) b (E.lower j) (E.upper j) (fun ω => y ω i)
    (scalarInteriorHorizon j)) (j : ℕ)

set_option quotPrecheck false
local notation "σ" => (fun x => Real.sqrt (2*a x))
local notation "H" => scalarInteriorHorizon j
local notation "D" => Icc (E.lower j) (E.upper j)
local notation "R" => raw F j
local notation "qR" => stageSensor F j
local notation "τR" => stageClock F j

/-- Compare the actual lower chart on an initial event. The comparison
uses supplied paths and equations on the event and the exact reference
sensor and equations on its complement. -/
theorem predeathLowerStageClock_eq_reference_on_initialEvent
    (A : Set Ω) (hA : MeasurableSet[ℱ 0] A)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hYa : StronglyAdapted ℱ Y)
    (ζ : Ω → WithTop ℝ≥0) (hζ : IsStoppingTime ℱ ζ) (hζpos : ∀ᵐ ω ∂P, 0 < ζ ω)
    (hY₀ : ∀ᵐ ω ∂P, ω ∈ A → Y 0 ω = y ω) (hy : ∀ ω, StrictMono (y ω))
    (hYc : ∀ᵐ ω ∂P, ω ∈ A → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      ContinuousAt (fun s => Y s ω) t)
    (hStart : ∀ ω i, y ω i ∈ Ioo (E.lower j) (E.upper j))
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hEscape : ∀ᵐ ω ∂P, ω ∈ A → ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) → ∃ s < d,
      ∀ t ∈ Ioo s d, suppliedLowerStageSensor (E.lower j) (E.upper j) j y Y t ω ≤ 0)
    (hEq : ∀ r : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∀ ω, r ω ≤ H) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      ∃ U : ∀ i, UnreflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ b r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = Y t ω i)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ D, ∀ z ∈ D, x ≠ z → (σ x - σ z)^2 ≤ (K : ℝ)*ρ |x-z|)
    (hb : LipschitzOnWith L b D) :
    ∀ᵐ ω ∂P, ω ∈ A →
      (τR ω : WithTop ℝ≥0) < ζ ω ∧ ∀ t ≤ τR ω, Y t ω = R t ω := by
  classical
  let p := suppliedLowerStageSensor (E.lower j) (E.upper j) j y Y
  let s := predeathLowerStageSensor (E.lower j) (E.upper j) j y Y ζ
  let g (t : ℝ≥0) := A.piecewise (s t) (qR t)
  have hNonnegPart : Continuous (fun z : ℝ => max 0 z) := continuous_const.max continuous_id
  have hGap := RandomInitialWalls.gapSensor_adapted ℱ (RandomInitialWalls.gapParameter y j)
    (@RandomInitialWalls.measurable_gapParameter Ω (ℱ 0) n y (initial_measurable F) j) Y hYa
  have hPa : StronglyAdapted ℱ p := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((compactVectorSensor_continuous _ _).comp_stronglyMeasurable (hYa t)).prodMk (hGap t))
  have hGa : StronglyAdapted ℱ g := by
    intro t
    have hLive : MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < ζ ω} := by
      simpa only [Set.compl_ofPred,not_le] using (hζ t).compl
    have hSa : StronglyMeasurable[ℱ t] (s t) := StronglyMeasurable.ite hLive
      (hNonnegPart.comp_stronglyMeasurable (hPa t)) stronglyMeasurable_const
    exact hSa.piecewise (ℱ.mono bot_le _ hA) (stageSensor_adapted F j t)
  have hG₀ : g 0 =ᵐ[P] qR 0 := by
    filter_upwards [hY₀,hζpos] with ω h0 hpos
    by_cases ha : ω ∈ A
    · have hPE : p 0 ω = qR 0 ω := by
        have hRow : Y 0 ω = R 0 ω := (h0 ha).trans (raw_initial F j ω).symm
        change min (compactVectorSensor _ _ (Y 0 ω))
          (1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (Y 0 ω)) =
          min (compactVectorSensor _ _ (R 0 ω))
          (1 - adjacentGapControl (RandomInitialWalls.gapParameter y j ω) (R 0 ω))
        rw [hRow]
      simp only [g,piecewise_eq_of_mem A _ _ ha,s,predeathLowerStageSensor,WithTop.coe_zero,ite_eq_left hpos]
      change max 0 (p 0 ω) = qR 0 ω
      rw [hPE,max_eq_right (stageSensor_pos_initial F j ω (hy ω) (hStart ω)).le]
    · exact piecewise_eq_of_notMem A _ _ ha
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => g t ω) := by
    filter_upwards [hYc,hEscape] with ω hc he
    by_cases ha : ω ∈ A
    · simp only [g,piecewise_eq_of_mem A _ _ ha]
      apply positivePartUntil_continuous (p := fun t => p t ω)
      · intro t ht
        exact ((compactVectorSensor_continuous _ _).continuousAt.comp (hc ha t ht)).min
          (continuousAt_const.sub ((adjacentGapControl_continuous _).continuousAt.comp (hc ha t ht)))
      · exact he ha
    · simpa only [g,piecewise_eq_of_notMem A _ _ ha] using stageSensor_continuous F j ω
  obtain ⟨Q,hQa,_,hQq⟩ := exists_continuous_adapted_initial_repair ℱ hnull
    (qR 0) (stageSensor_adapted F j 0) g hGa hGc hG₀
  let q (t : ℝ≥0) (ω : Ω) := Q ω t
  let τ := boundedClosedExitTime q H
  have hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ q hQa (fun ω => (Q ω).continuous) H
  have hOn : ∀ᵐ ω ∂P, ω ∈ A → (τ ω : WithTop ℝ≥0) < ζ ω := by
    filter_upwards [hEscape,hQq] with ω he hqq ha
    by_cases htop : ζ ω = ⊤
    · rw [htop]
      exact WithTop.coe_lt_top _
    obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨r,hr,hOut⟩ := he ha d hd.symm
    obtain ⟨v,hrv,hvd⟩ := exists_between hr
    have hNonpos : q v ω ≤ 0 := by
      rw [show q v ω = g v ω from hqq v]
      simp only [g,piecewise_eq_of_mem A _ _ ha,s,predeathLowerStageSensor,← hd,
        WithTop.coe_lt_coe,ite_eq_left hvd,max_eq_left (hOut v ⟨hrv,hvd⟩),le_rfl]
    have ht : τ ω ≤ v := by
      by_contra! hbad
      exact (not_le_of_gt (boundedClosedExitTime_before q H ω v hbad)) hNonpos
    rw [← hd,WithTop.coe_lt_coe]
    exact ht.trans_lt hvd
  let r := A.piecewise τ (fun _ => 0)
  have hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) := by
    intro t
    have hSet : {ω | (r ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        (A ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) ∪ Aᶜ := by
      ext ω
      by_cases ha : ω ∈ A
      · simp [r,ha]
      · simp [r,ha]
        exact bot_le
    rw [hSet]
    exact ((ℱ.mono bot_le _ hA).inter (hτ t)).union (ℱ.mono bot_le _ hA).compl
  have hRBound (ω : Ω) : r ω ≤ H := by
    by_cases ha : ω ∈ A
    · simpa only [r,piecewise_eq_of_mem A _ _ ha] using boundedClosedExitTime_le q H ω
    · simp [r,ha]
  have hRAlive : ∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω := by
    filter_upwards [hζpos,hOn] with ω hp h
    by_cases ha : ω ∈ A
    · simpa only [r,piecewise_eq_of_mem A _ _ ha] using h ha
    · simpa only [r,piecewise_eq_of_notMem A _ _ ha,WithTop.coe_zero] using hp
  obtain ⟨U,hU⟩ := hEq r hr hRBound hRAlive
  let idx (ω : Ω) : ℕ := if ω ∈ A then 0 else 1
  have hIdx : Measurable[ℱ 0] idx := Measurable.ite hA measurable_const measurable_const
  let clocks : ℕ → Ω → ℝ≥0 := fun k => Nat.casesOn k r (fun _ => τR)
  let S (i : Fin (n+1)) : ∀ k, UnreflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
      σ b (clocks k)
    | 0 => U i
    | _+1 => equations F j i
  have hOff : ∀ᵐ ω ∂P, ω ∉ A → (∀ t, q t ω = qR t ω) ∧ τ ω = τR ω := by
    filter_upwards [hQq] with ω he ha
    have heq (t : ℝ≥0) : q t ω = qR t ω := (he t).trans (piecewise_eq_of_notMem A _ _ ha)
    refine ⟨heq,?_⟩
    unfold τ stageClock boundedClosedExitTime
    simp only [heq]
  have hClk : ∀ᵐ ω ∂P, τ ω ≤ clocks (idx ω) ω := by
    filter_upwards [hOff] with ω ho
    by_cases ha : ω ∈ A
    · rw [show idx ω = 0 from ite_eq_left ha]
      change τ ω ≤ r ω
      rw [show r ω = τ ω from piecewise_eq_of_mem A _ _ ha]
    · rw [show idx ω = 1 from ite_eq_right ha]
      exact (ho ha).2.le
  let U' (i : Fin (n+1)) := (UnreflectedPrefixEquation.pasteInitialNat idx hIdx (S i)).scalarRestrict τ hClk
  have hLeft (i : Fin (n+1)) (ω : Ω) (ha : ω ∈ A) (t : ℝ≥0) :
      (U' i).path t ω = (U i).path t ω := by
    change (S i (idx ω)).path t ω = _
    rw [show idx ω = 0 from ite_eq_left ha]
  have hRight (i : Fin (n+1)) (ω : Ω) (ha : ω ∉ A) (t : ℝ≥0) :
      (U' i).path t ω = R t ω i := by
    change (S i (idx ω)).path t ω = _
    rw [show idx ω = 1 from ite_eq_right ha]
    exact congrFun (congrFun (equations_path F j i) t) ω
  have hU'₀ (i : Fin (n+1)) : (U' i).path 0 =ᵐ[P] (fun ω => y ω i) := by
    filter_upwards [hU,hY₀] with ω he h0
    by_cases ha : ω ∈ A
    · exact (hLeft i ω ha 0).trans ((he 0 bot_le i).trans (congrFun (h0 ha) i))
    · exact (hRight i ω ha 0).trans (congrFun (raw_initial F j ω) i)
  have hTest : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, q t ω ≤ 0 ↔
      suppliedLowerStageSensor (E.lower j) (E.upper j) j y (fun t ω i => (U' i).path t ω) t ω ≤ 0 := by
    filter_upwards [hOn,hOff,hQq,hU] with ω hl ho hq he t ht
    by_cases ha : ω ∈ A
    · have ht' : (t : WithTop ℝ≥0) < ζ ω := (WithTop.coe_le_coe.mpr ht).trans_lt (hl ha)
      have htr : t ≤ r ω := by simpa only [r,piecewise_eq_of_mem A _ _ ha] using ht
      have hRow : (fun i => (U' i).path t ω) = Y t ω :=
        funext fun i => (hLeft i ω ha t).trans (he t htr i)
      rw [show q t ω = g t ω from hq t]
      simp only [g,piecewise_eq_of_mem A _ _ ha,s,predeathLowerStageSensor,ite_eq_left ht',
        max_le_iff,le_rfl,true_and,suppliedLowerStageSensor,RandomInitialWalls.gapSensor,hRow]
    · have hRow : (fun i => (U' i).path t ω) = R t ω := funext fun i => hRight i ω ha t
      rw [(ho ha).1 t]
      simp only [stageSensor,physicalSensor,suppliedLowerStageSensor,RandomInitialWalls.gapSensor,hRow]
  have hCompare := suppliedLowerStageClock_eq_reference F j q hQa
    (Eventually.of_forall fun ω => (Q ω).continuous) U' hU'₀ hy hStart hTest hρ K L hnoise hb
  filter_upwards [hCompare,hOn,hU] with ω ⟨hc,he,_⟩ hl hu ha
  refine ⟨hc ▸ hl ha,?_⟩
  intro t ht
  have hre : r ω = τR ω := (piecewise_eq_of_mem A _ _ ha).trans hc
  have htr : t ≤ r ω := ht.trans_eq hre.symm
  exact funext fun i => (hu t htr i).symm.trans ((hLeft i ω ha t).symm.trans (he t ht i))

end Stage

/-- The actual lower coordinates of a supplied killed system agree with
the constructed lower row on any selected time-zero chart event. The
comparison preserves the full lifetime without conditioning the measure. -/
theorem predeathLowerLifetime_eq_reference_of_equations_on_initialEvent
    (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i)
      a b E (fun ω => y ω i))
    (A : Set Ω) (hA : MeasurableSet[ℱ 0] A)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (hYa : StronglyAdapted ℱ Y)
    (ζ : Ω → WithTop ℝ≥0) (hζ : IsStoppingTime ℱ ζ) (hζpos : ∀ᵐ ω ∂P, 0 < ζ ω)
    (hY₀ : ∀ᵐ ω ∂P, ω ∈ A → Y 0 ω = y ω) (hy : ∀ ω, StrictMono (y ω))
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hLive : ∀ᵐ ω ∂P, ω ∈ A → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      (∀ i, Y t ω i ∈ I) ∧ StrictMono (Y t ω) ∧ ContinuousAt (fun s => Y s ω) t)
    (hDeath : ∀ᵐ ω ∂P, ω ∈ A → ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) →
      ((∃ (i : Fin (n+1)) (e : EReal), ((∀ r ∈ I, e < (r : EReal)) ∨ (∀ r ∈ I, (r : EReal) < e)) ∧
          Tendsto (fun t => (Y t ω i : EReal)) (𝓝[<] d) (𝓝 e)) ∨
        ∃ i : Fin n, Tendsto (fun t => Y t ω i.succ - Y t ω i.castSucc) (𝓝[<] d) (𝓝 0)))
    (hEq : ∀ (T : ℝ≥0) (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
      (∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < ζ ω) →
      ∃ U : ∀ i, UnreflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
          (fun x => Real.sqrt (2*a x)) b r,
        ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = Y t ω i)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ I, ∀ z ∈ I, x ≠ z →
      (Real.sqrt (2*a x) - Real.sqrt (2*a z))^2 ≤ (K : ℝ)*ρ |x-z|)
    (hb : LipschitzOnWith L b I) :
    (∀ j, ∀ᵐ ω ∂P, ω ∈ A → (stageClock (prefixes G) j ω : WithTop ℝ≥0) < ζ ω ∧
      ∀ t ≤ stageClock (prefixes G) j ω, Y t ω = raw (prefixes G) j t ω) ∧
    (∀ᵐ ω ∂P, ω ∈ A → ζ ω = lifetime G ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Y t ω = path G t ω) := by
  classical
  have hStages (m : ℕ) : ∀ᵐ ω ∂P, ω ∈ A →
      (stageClock (prefixes G) m ω : WithTop ℝ≥0) < ζ ω ∧
      ∀ t ≤ stageClock (prefixes G) m ω, Y t ω = raw (prefixes G) m t ω := by
    have hlm : E.lower m ≤ E.upper m := ((E.lower_initial m).trans (E.upper_initial m)).le
    have hLowerMem : E.lower m ∈ I := E.inside m ⟨le_rfl,hlm⟩
    have hUpperMem : E.upper m ∈ I := E.inside m ⟨hlm,le_rfl⟩
    have hEscape : ∀ᵐ ω ∂P, ω ∈ A → ∀ d : ℝ≥0, ζ ω = (d : WithTop ℝ≥0) → ∃ s < d,
        ∀ t ∈ Ioo s d, suppliedLowerStageSensor (E.lower m) (E.upper m) m y Y t ω ≤ 0 := by
      filter_upwards [hζpos,hDeath] with ω hpos h ha d hd
      have hdpos : 0 < d := by simpa only [hd,← WithTop.coe_zero,WithTop.coe_lt_coe] using hpos
      apply suppliedLowerStageSensor_escape_of_endpoint_or_collision _ _ m y Y ω (hy ω) hdpos
      rcases h ha d hd with ⟨i,e,he,hLim⟩ | hg
      · exact Or.inl ⟨i,e,he.imp (fun h => h _ hLowerMem) (fun h => h _ hUpperMem),hLim⟩
      · exact Or.inr hg
    have hCont := hLive.mono fun _ h ha t ht => (h ha t ht).2.2
    exact predeathLowerStageClock_eq_reference_on_initialEvent (prefixes G) m A hA Y hYa ζ hζ hζpos
      hY₀ hy hCont (fun ω i => (G i).initial_mem m ω) hnull hEscape (hEq (scalarInteriorHorizon m))
      hρ K L (fun x hx z hz hxz => hnoise x (E.inside m hx) z (E.inside m hz) hxz) (hb.mono (E.inside m))
  let Y' (t : ℝ≥0) := A.piecewise (Y t) (path G t)
  let ζ' := A.piecewise ζ (lifetime G)
  have hLive' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ' ω →
      (∀ i, Y' t ω i ∈ I) ∧ StrictMono (Y' t ω) ∧ ContinuousAt (fun s => Y' s ω) t := by
    filter_upwards [hLive,path_live_properties G hy] with ω h hRef t ht
    by_cases ha : ω ∈ A
    · have ht' : (t : WithTop ℝ≥0) < ζ ω := by
        simpa only [ζ',piecewise_eq_of_mem A _ _ ha] using ht
      simpa only [Y',piecewise_eq_of_mem A _ _ ha] using h ha t ht'
    · have ht' : (t : WithTop ℝ≥0) < lifetime G ω := by
        simpa only [ζ',piecewise_eq_of_notMem A _ _ ha] using ht
      obtain ⟨hm,hI,hc⟩ := hRef t ht'
      simpa only [Y',piecewise_eq_of_notMem A _ _ ha] using And.intro hI (And.intro hm hc)
  have hStages' (m : ℕ) : ∀ᵐ ω ∂P,
      (stageClock (prefixes G) m ω : WithTop ℝ≥0) < ζ' ω ∧
      ∀ t ≤ stageClock (prefixes G) m ω, Y' t ω = raw (prefixes G) m t ω := by
    filter_upwards [hStages m,stageClock_strict_lt_lifetime G hy,path_eq_raw_on_common_prefix G]
      with ω h hx he
    by_cases ha : ω ∈ A
    · simpa only [Y',ζ',piecewise_eq_of_mem A _ _ ha] using h ha
    · simp only [Y',ζ',piecewise_eq_of_notMem A _ _ ha]
      exact ⟨hx m,fun t ht => he m t (ht.trans (stageClock_le_physical (prefixes G) m ω))⟩
  refine ⟨hStages,(predeathLowerLifetime_eq_reference G Y' ζ' hy hLive' hStages').mono ?_⟩
  intro ω h ha
  simpa only [Y',ζ',piecewise_eq_of_mem A _ _ ha] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
