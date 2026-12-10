module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallReflectedProductPaths
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallOneWallComparison

/-! The actual finite-window scalar paths, with their scalar survival
indicators, depend only on their own original Brownian drivers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem exists_measurable_first_survivingChart {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (G : ℕ → Set Ω)
    (hG : ∀ j, MeasurableSet (G j)) (A : ℕ → Ω → E) (hA : ∀ j, Measurable (A j)) (fallback : E) :
    ∃ F : Ω → E, Measurable F ∧
      ∀ ω, ((∃ j, ω ∈ G j) → ∃ j, ω ∈ G j ∧ F ω = A j ω) ∧
        ((¬ ∃ j, ω ∈ G j) → F ω = fallback) := by
  classical
  let F (ω : Ω) := if h : ∃ j, ω ∈ G j then A (Nat.find h) ω else fallback
  have hU : MeasurableSet (⋃ j, G j) := MeasurableSet.iUnion hG
  let D (j : ℕ) : Set Ω := G j ∩ ⋂ (k : ℕ) (_ : k < j), (G k)ᶜ
  have hD (j : ℕ) : MeasurableSet (D j) := (hG j).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hG k).compl)
  refine ⟨F,?_ ,fun ω => ⟨fun h => ⟨Nat.find h,Nat.find_spec h,dite_eq_left h⟩,
    fun h => dite_eq_right h⟩⟩
  intro V hV
  let C := if fallback ∈ V then (⋃ j, G j)ᶜ else ∅
  have hC : MeasurableSet C := by
    unfold C
    split
    · exact hU.compl
    · exact MeasurableSet.empty
  have hEq : F ⁻¹' V = C ∪ ⋃ j, D j ∩ A j ⁻¹' V := by
    ext ω
    by_cases h : ∃ j, ω ∈ G j
    · have hm (j : ℕ) : ω ∈ D j ↔ Nat.find h = j := by
        rw [Nat.find_eq_iff]
        simp only [D,mem_inter_iff,mem_iInter,mem_compl_iff]
      have hCfalse : ω ∉ C := by unfold C; split <;> simp [h]
      simp only [mem_preimage,mem_union,mem_iUnion,mem_inter_iff,F,dite_eq_left h,hCfalse,false_or,hm]
      exact ⟨fun hVω => ⟨Nat.find h,rfl,hVω⟩,fun ⟨j,hj,hVω⟩ => hj.symm ▸ hVω⟩
    · have hDfalse (j : ℕ) : ω ∉ D j := fun hm => h ⟨j,hm.1⟩
      have hGfalse (j : ℕ) : ω ∉ G j := fun hm => h ⟨j,hm⟩
      by_cases hf : fallback ∈ V <;> simp [F,C,hDfalse,hGfalse,hf]
  rw [hEq]
  exact hC.union (MeasurableSet.iUnion fun j => (hD j).inter (hA j hV))

section Scalar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "mB" => relativeCompletion P (MeasurableSpace.comap (fun ω t => B t ω) inferInstance)

include hNull R D hb hρ hNoise in
private theorem exists_chartCappedPath_brownianCompletion (x : ℝ) (j : ℕ) (T : ℝ≥0) :
    ∃ (G : Set Ω) (A : Ω → C(ℝ≥0,ℝ)), MeasurableSet[mB] G ∧ Measurable[mB] A ∧
      ∀ᵐ ω ∂P, (ω ∈ G ↔ T < oneWallLifetimeChartClock F.charts j x ω) ∧
        (ω ∈ G → ∀ t : ℝ≥0, A ω t = oneWallLifetimeChartPath F.charts j x (min t T) ω) := by
  classical
  let l := E.lower j
  let u := E.upper j
  let H := scalarInteriorHorizon j
  by_cases hx : x ∈ Icc l u
  · let C := F.charts j ⟨x,hx⟩
    let σ (z : ℝ) := Real.sqrt (2*a z)
    have hlu : l < u := E.lower_lt_upper j
    have hD : ScalarRegularEndpointLimits a b I (if isLower then l else u) :=
      (E.physical_wall j).symm ▸ D
    have hdom : Icc l u \ {if isLower then l else u} ⊆ I :=
      (E.physical_wall j).symm ▸ E.chart_subset j
    obtain ⟨Lσ,hσ⟩ := hD.exists_lipschitzOn_sqrt_two_compact R isLower hlu hdom
    have hb' := (hD.compact_coefficients R isLower hlu hdom L hb hρ hNoise).1
    let σe := retractCoefficient σ l u hlu.le
    let be := retractCoefficient b l u hlu.le
    obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
    obtain ⟨Cb,hbe,hbeq,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le L hb'
    let Z := (exists_fixedWallPicardPrefix (hB := hB) (hBa := hBa) (hind := hind)
      (fun N _ hN => hNull N hN) σe be Lσ L Cσ Cb hσe hbe hσb hbb l u hlu H
      (fun _ => x) stronglyMeasurable_const (fun _ => hx)).some
    let W (t : ℝ≥0) (ω : Ω) := Z.solution.path (min t H) ω
    let A (ω : Ω) : C(ℝ≥0,ℝ) := ⟨fun t => W (min t T) ω,
      ((Z.continuous_path ω).comp (continuous_id.min continuous_const)).comp
        (continuous_id.min continuous_const)⟩
    let κ := compactScalarOneWallExit isLower l u W H
    let G := {ω | T < κ ω}
    have hZ := fixedWallPicardPrefix_measurable_brownian_completion Z hbe.continuous hlu
    have hW (t : ℝ≥0) : Measurable[mB] (W t) := (measurable_pi_apply t).comp hZ
    have hA : Measurable[mB] A := by
      let : MeasurableSpace Ω := mB
      exact ContinuousMap.measurable_iff_eval.mpr fun t => hW (min t T)
    have hWc (ω : Ω) : Continuous (fun t => W t ω) :=
      (Z.continuous_path ω).comp (continuous_id.min continuous_const)
    let ℱB : Filtration ℝ≥0 mB := ⊤
    have hWa : StronglyAdapted ℱB W := fun t => (hW t).stronglyMeasurable
    have hκ : Measurable[mB] κ := stopping_time_nnreal_measurable
      (compactScalarOneWallExit_isStoppingTime hWa hWc isLower l u H)
    have hG : MeasurableSet[mB] G := measurableSet_lt measurable_const hκ
    have hCmp := compactScalarOneWall_agrees_fixedWallPicardPrefix C Z (fun _ => hx)
      hlu.le Lσ L hσ hb' hσeq hbeq
    have hClock (ω : Ω) : compactScalarOneWallExit isLower l u Z.solution.path H ω = κ ω := by
      apply boundedClosedExitTime_eq_of_prefix
      · exact halfLineSensor_continuous _ _ _ ω (Z.continuous_path ω)
      · exact halfLineSensor_continuous _ _ _ ω (hWc ω)
      · intro s hs
        have hsH := hs.trans (halfLineExitClock_le _ _ _ H ω)
        simp only [halfLineSensor,W,min_eq_left hsH]
    refine ⟨G,A,hG,hA,?_⟩
    filter_upwards [hCmp] with ω h
    have hx' : x ∈ Icc (E.lower j) (E.upper j) := hx
    have hCClock : oneWallLifetimeChartClock F.charts j x ω =
        compactScalarOneWallExit isLower l u (fun t ω => C.path ω t) H ω := by
      simp only [oneWallLifetimeChartClock,dite_eq_left hx',scalarOneWallClock]
      rfl
    have hEq : oneWallLifetimeChartClock F.charts j x ω = κ ω := by
      exact hCClock.trans (h.1.trans (hClock ω))
    refine ⟨by change T < κ ω ↔ _; rw [hEq],?_⟩
    intro hG t
    change T < κ ω at hG
    have ht : min t T ≤ oneWallLifetimeChartClock F.charts j x ω :=
      (min_le_right t T).trans (hG.le.trans_eq hEq.symm)
    have hCap : min t T ≤ H := ht.trans (oneWallLifetimeChartClock_le_horizon F.charts j x ω)
    change Z.solution.path (min (min t T) H) ω = _
    rw [min_eq_left hCap]
    simp only [oneWallLifetimeChartPath,dite_eq_left hx']
    exact (h.2 (min t T) (hCClock ▸ ht)).symm
  · have hempty : MeasurableSet[mB] (∅ : Set Ω) := @MeasurableSet.empty _ mB
    have hconst : Measurable[mB] (fun _ : Ω => ContinuousMap.const ℝ≥0 x) := by
      let : MeasurableSpace Ω := mB
      exact measurable_const
    refine ⟨∅,fun _ => ContinuousMap.const _ x,hempty,hconst,?_⟩
    exact Eventually.of_forall fun ω => ⟨by simp [oneWallLifetimeChartClock,hx,l,u],
      fun h => False.elim h⟩

include hNull R D hb hρ hNoise in
/-- A Borel record of the actual scalar path capped at `T`, with its
literal lifetime indicator, is measurable relative to its own completed
Brownian path sigma algebra. -/
theorem exists_oneWallKilledCappedPath_brownianCompletion
    (x : ↑(insert wall I : Set ℝ)) (T : ℝ≥0) :
    ∃ A : Ω → Bool × C(ℝ≥0,ℝ), Measurable[mB] A ∧
      ∀ᵐ ω ∂P, ((A ω).1 = true ↔ (T : WithTop ℝ≥0) < (F.actual x).lifetime ω) ∧
        ((A ω).1 = true → ∀ t : ℝ≥0, (A ω).2 t = (F.actual x).path (min t T) ω) := by
  have hChart (j : ℕ) := exists_chartCappedPath_brownianCompletion F hNull R D L hb hρ hNoise x.val j T
  choose G A hG hA hApprox using hChart
  let fallback : Bool × C(ℝ≥0,ℝ) := (false,ContinuousMap.const _ x.val)
  have hSelect : ∃ Z : Ω → Bool × C(ℝ≥0,ℝ), Measurable[mB] Z ∧
      ∀ ω, ((∃ j, ω ∈ G j) → ∃ j, ω ∈ G j ∧ Z ω = (true,A j ω)) ∧
        ((¬ ∃ j, ω ∈ G j) → Z ω = fallback) := by
    let : MeasurableSpace Ω := mB
    exact exists_measurable_first_survivingChart G hG (fun j ω => (true,A j ω))
      (fun j => measurable_const.prodMk (hA j)) fallback
  obtain ⟨Z,hZ,hRead⟩ := hSelect
  refine ⟨Z,hZ,?_⟩
  have hRec := oneWallLifetimeChart_recovers_source F.charts R D L hb hρ hNoise (F.actual x)
  filter_upwards [hRec,ae_all_iff.mpr hApprox] with ω hr ha
  have hAlive : ((T : WithTop ℝ≥0) < (F.actual x).lifetime ω) ↔ ∃ j, ω ∈ G j := by
    rw [← hr.1, lt_iSup_iff]
    exact exists_congr fun j => WithTop.coe_lt_coe.trans (ha j).1.symm
  by_cases h : ∃ j, ω ∈ G j
  · obtain ⟨j,hj,hZj⟩ := (hRead ω).1 h
    refine ⟨Iff.intro (fun _ => hAlive.mpr h) (fun _ => by rw [hZj]),fun _ t => ?_⟩
    rw [hZj,(ha j).2 hj t]
    exact hr.2 j (min t T) ((min_le_right t T).trans ((ha j).1.mp hj).le)
  · rw [(hRead ω).2 h]
    exact ⟨iff_of_false (by simp [fallback]) (mt hAlive.mp h),fun hi => by simp [fallback] at hi⟩

end Scalar

section Product

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}

/-- The first original scalar survivor record is independent of all the
remaining records together, including their individual lifetime events. -/
theorem exists_oneWallKilledCappedPaths_first_tail_indep
    (V : ∀ i, OneWallLifetimeKernelFamily a b E (hB i) ℱ (hBa i) (hind i))
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (x : Fin (n+1) → ↑(insert wall I : Set ℝ)) (T : ℝ≥0) :
    ∃ A : Fin (n+1) → Ω → Bool × C(ℝ≥0,ℝ), (∀ i, Measurable (A i)) ∧
      IndepFun (A 0) (fun ω (j : Fin n) => A j.succ ω) P ∧
      ∀ᵐ ω ∂P, ∀ i,
        ((A i ω).1 = true ↔ (T : WithTop ℝ≥0) < ((V i).actual (x i)).lifetime ω) ∧
        ((A i ω).1 = true → ∀ t : ℝ≥0, (A i ω).2 t = ((V i).actual (x i)).path (min t T) ω) := by
  let mB (i : Fin (n+1)) := MeasurableSpace.comap (fun ω t => B i t ω)
    (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))
  have hScalar (i : Fin (n+1)) := exists_oneWallKilledCappedPath_brownianCompletion
    (V i) hNull R D L hb hρ hNoise (x i) T
  choose A hRel hRead using hScalar
  have hA (i : Fin (n+1)) : Measurable (A i) :=
    (hRel i).mono (relativeCompletion_le P (mB i)) le_rfl
  let d (ω : Ω) (j : Fin n) (t : ℝ≥0) := B j.succ t ω
  let mD := MeasurableSpace.comap d (inferInstance : MeasurableSpace (Fin n → ℝ≥0 → ℝ))
  let left : Set (Fin (n+1)) := {0}
  let tail : Set (Fin (n+1)) := {i | i ≠ 0}
  have hDisj : Disjoint left tail := Set.disjoint_left.mpr (by simp [left,tail])
  have hDriver (i : Fin (n+1)) : Measurable[mΩ] (fun ω t => B i t ω) := by
    let : MeasurableSpace Ω := mΩ
    exact Measurable.of_eval fun t => ((hBa i t).mono (ℱ.le t)).measurable
  have hIndependent : Indep (mB 0) mD P := by
    have hGroup := iIndepFun.indepFun_set left tail hDisj hPaths hDriver
    let e₀ (p : left → ℝ≥0 → ℝ) := p ⟨0,by simp [left]⟩
    let eD (p : tail → ℝ≥0 → ℝ) (j : Fin n) := p ⟨j.succ,Fin.succ_ne_zero j⟩
    have he₀ : Measurable e₀ := measurable_pi_apply _
    have heD : Measurable eD := Measurable.of_eval fun _ => measurable_pi_apply _
    exact hGroup.comp he₀ heD
  have hLe (j : Fin n) : mB j.succ ≤ mD := by
    have hd : Measurable[mD] d := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply j).comp hd).comap_le
  have hTail : Measurable[relativeCompletion P mD] (fun ω (j : Fin n) => A j.succ ω) := by
    let : MeasurableSpace Ω := relativeCompletion P mD
    exact Measurable.of_eval fun j => (hRel j.succ).mono
      (relativeCompletion_mono P (hLe j)) le_rfl
  have hInd : IndepFun (A 0) (fun ω (j : Fin n) => A j.succ ω) P :=
    indep_of_indep_of_le (indep_relativeCompletion P hIndependent) (hRel 0).comap_le hTail.comap_le
  exact ⟨A,hA,hInd,ae_all_iff.mpr hRead⟩

end Product

end InterlacingDiffusions.Stochastic.ScalarStartLaw
