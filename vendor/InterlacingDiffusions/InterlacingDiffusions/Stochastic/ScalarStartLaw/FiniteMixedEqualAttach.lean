module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentFullPath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualRestartNoise
public import InterlacingDiffusions.Stochastic.FiniteMixedEqualEdgeInitialPush
public import InterlacingDiffusions.Stochastic.PositiveTimeNetPushFinite
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedPositionRecovery
public import InterlacingDiffusions.Stochastic.TwoRegularRandomInitialFiniteContactReflectedAttachment
public import InterlacingDiffusions.Stochastic.InitialContactDriverLowerIndependence

/-! Attaching the finite mixed equal-size law with a random initial lower
coordinate, and checking finiteness at the two outer upper coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Reflection (initialContactTime initialContactTime_pos
  initialContactTime_antitone initialContactTime_tendsto)

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw PositiveTimePathLaw ContinuousPathHorizon

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}
local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "Inc" => Row × Row × Row
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+2))
local notation "Tail" => C(PositiveTime,V)
local notation "Path" => C(ℝ≥0,V)
local notation "Position" => C(ℝ≥0,Pair)
local notation "wall" => InterlacingWallIndices.equal (n+2)
local notation "δ" => initialContactTime
local notation "cut" j => (⟨δ j, initialContactTime_pos j⟩ : PositiveTime)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+2)
local notation "Live" => EqualInitialLive (Ioo l u) (n+2)
local notation "Driver" => (fun p : Path => canonicalReflectedDriverVector.comp p)
local notation "Lower" => (fun p : Path => canonicalReflectedLowerRow.comp p)
local notation "Rcut" j => (restrictCentered (E := Pair) (G := Inc) (cut j))

local instance finiteMixedPushContinuousSub (m : ℕ) :
    ContinuousSub ((Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) where
  continuous_sub := by
    let R := Fin m → ℝ
    let F := R × R × R
    change Continuous (fun p : F × F =>
      (fun i => p.1.1 i-p.2.1 i,fun i => p.1.2.1 i-p.2.2.1 i,fun i => p.1.2.2 i-p.2.2.2 i))
    have h₁ : Continuous fun p : F × F => fun i => p.1.1 i-p.2.1 i :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst.fst).sub
        ((continuous_apply i).comp continuous_snd.fst)
    have h₂ : Continuous fun p : F × F => fun i => p.1.2.1 i-p.2.2.1 i :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst.snd.fst).sub
        ((continuous_apply i).comp continuous_snd.snd.fst)
    have h₃ : Continuous fun p : F × F => fun i => p.1.2.2 i-p.2.2.2 i :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst.snd.snd).sub
        ((continuous_apply i).comp continuous_snd.snd.snd)
    exact h₁.prodMk (h₂.prodMk h₃)

/-- Every positive centered restart has the two individual contact
equations on its literal mixture law. -/
theorem finiteMixedEqual_sder_of_full_restarts
    (E : ScalarTwoRegularExtension a b l u) {N : Measure Tail} [IsProbabilityMeasure N]
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (K : Kernel Xi Path) [IsMarkovKernel K]
    (hK : ∀ x, FiniteMixedEqualCanonicalContinuation (K x) a b l u)
    (hTails : ∀ t : PositiveTime, N.map (restrictCentered t) = K ∘ₘ ν t.val)
    (t : PositiveTime) :
    let S := N.map (restrictCentered (E := Pair) (G := Inc) t)
    letI : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictCentered (E := Pair) (G := Inc) t).aemeasurable).2 inferInstance
    HasCanonicalTwoRegularReflectedSDER S a b l u wall := by
  let : IsProbabilityMeasure (ν t.val) := hν _ t.property
  simpa only [hTails] using (FiniteMixedEqualCanonicalContinuation.mixture E (ν t.val) K hK).sder

theorem finiteMixedEqual_edge_pushes_bddBelow
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) {x₀ : ℝ} (hx₀ : x₀ < u)
    (N : Measure Tail) [IsProbabilityMeasure N] (X : Tail → Pair)
    (hShape : ∀ᵐ p ∂N, (X p).1 = (fun _ => x₀) ∧ (X p).2 0 < x₀)
    (hLimit : ∀ᵐ p ∂N, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (X p)))
    (hRest : ∀ j,
      let Q := N.map (Rcut j)
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) (cut j)).aemeasurable).2 inferInstance
      HasCanonicalTwoRegularReflectedSDER Q a b l u wall) :
    ∀ i : Fin (n+2), i = 0 ∨ i = Fin.last (n+1) →
      ∀ᵐ p ∂N,
        BddBelow (range (fun j => (p (cut j)).2.1 i)) ∧
        BddBelow (range (fun j => (p (cut j)).2.2.1 i)) := by
  obtain ⟨hConstL,hConstU⟩ :=
    ae_finiteMixedEqual_edge_initial_push_eventually_constant hx₀ N X hShape hLimit hRest
  intro i hi
  obtain ⟨C,hC,hAntiL,hAntiU,hNet⟩ := finiteMixedEqual_initial_push_antitone_and_net_moment E hlu N hRest i
  let L (j : ℕ) (p : Tail) := (p (cut j)).2.1 i
  let U (j : ℕ) (p : Tail) := (p (cut j)).2.2.1 i
  have hFmL (j : ℕ) : Measurable (L j) :=
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval (cut j)).snd.fst
  have hFmU (j : ℕ) : Measurable (U j) :=
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval (cut j)).snd.snd.fst
  have hFin := ae_bddBelow_both_of_opposite_constant_tail_of_net_moment
    N L U hFmL hFmU hAntiL hAntiU C hC hNet
  have hBelow (f : ℕ → ℝ) (hf : Antitone f) (h : ∃ j, ∀ k ≥ j, f k = f j) :
      BddBelow (range f) := by
    obtain ⟨j,hj⟩ := h
    refine ⟨f j,?_⟩
    rintro _ ⟨k,rfl⟩
    by_cases hk : j ≤ k
    · exact (hj k hk).ge
    · exact hf (le_of_not_ge hk)
  rcases hi with rfl | rfl
  · filter_upwards [hFin,hAntiL,hConstL] with p hp ha hc
    exact ⟨hBelow _ ha hc,hp.2 hc⟩
  · filter_upwards [hFin,hAntiU,hConstU] with p hp ha hc
    exact ⟨hp.1 hc,hBelow _ ha hc⟩

/-- An original restarted finite mixed canonical record with finite
individual pushes extends to time zero, preserving the full joint
positions, separate regulators, original Brownian vector, and exact
centered restart laws at all positive times. -/
theorem exists_finiteMixedEqualFullLaw_of_finite_pushes
    (E : ScalarTwoRegularExtension a b l u) (zRef : Live) (xRef : Xi)
    (Λ : Kernel Xi Live) (M : MarkovTransitionFamily Live)
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (Q : Measure Position) (N : Measure Tail) [IsProbabilityMeasure N]
    (K : Kernel Xi Path) [IsMarkovKernel K]
    (hRows : ∀ x, FiniteMixedEqualRestartRow a b zRef x Λ M (K x))
    (hAnchor : ∀ᵐ p ∂N, (p (cut 0)).2 = 0)
    (hTails : ∀ t : PositiveTime, N.map (restrictCentered t) = K ∘ₘ ν t.val)
    (A : Tail → Position) (hA : Measurable A) (hAQ : N.map A = Q)
    (hAeq : ∀ᵐ p ∂N, ∀ t : PositiveTime, A p t.val = (p t).1)
    (hInit : ∀ᵐ p ∂Q, ∀ i, (p 0).1 i ∈ Icc l u)
    (hFiniteL : ∀ i, ∀ᵐ p ∂N, BddBelow (range (fun j => (p (cut j)).2.1 i)))
    (hFiniteU : ∀ i, ∀ᵐ p ∂N, BddBelow (range (fun j => (p (cut j)).2.2.1 i))) :
    ∃ (P : Measure Path) (hP : IsProbabilityMeasure P),
      letI := hP
      HasCanonicalTwoRegularReflectedSDER P a b l u wall ∧
      (∀ᵐ p ∂P, (p 0).2 = 0) ∧
      iIndepFun (fun i (p : Path) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration s) P) ∧
      IndepFun Driver Lower P ∧
      P.map canonicalReflectedPositions = Q ∧
      (∀ t : PositiveTime, P.map (shiftCentered t.val) = K ∘ₘ ν t.val) := by
  have hLimit : ∀ᵐ p ∂N, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (A p 0)) := by
    filter_upwards [hAeq] with p hp
    have h := ((A p).continuous.continuousAt (x := 0)).tendsto.comp
      (tendsto_comap : Tendsto (fun t : PositiveTime => t.val) zeroGerm (𝓝 (0 : ℝ≥0)))
    exact h.congr (fun t => hp t)
  have hInit' : ∀ᵐ p ∂N, ∀ i, (A p 0).1 i ∈ Icc l u :=
    ae_of_ae_map hA.aemeasurable (hAQ.symm ▸ hInit)
  obtain ⟨W,hW,hWZero,hBrown,hWInd,hDriverRows,hStationary,hMixture⟩ :=
    exists_finiteMixedEqualRestart_mixtureNoise zRef Λ M K xRef hRows
  have hNoise (j : ℕ) : (N.map (Rcut j)).map Driver = W.map (elapsedAdditive (δ j)) := by
    rw [hTails,hStationary]
    exact (hMixture _ (hν _ (initialContactTime_pos j))).1
  obtain ⟨F,hF,hSDER,hInitF,hDriver,hFR⟩ :=
    exists_canonicalTwoRegularReflectedSDER_of_random_initial_finite_restart_pushes E wall N
      (fun p => A p 0) ((ContinuousMap.measurable_eval 0).comp hA) hInit' hLimit
      δ initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto hAnchor
      W hWZero hBrown hNoise
      (fun j => finiteMixedEqual_sder_of_full_restarts E ν hν K
        (fun x => (hRows x).continuation) hTails (cut j))
      hFiniteL hFiniteU
  let P := N.map F
  let hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure P := hP
  have hZero : ∀ᵐ p ∂P, (p 0).2 = 0 :=
    (ae_map_iff hF.aemeasurable (measurableSet_eq_fun
      (ContinuousMap.measurable_eval 0).snd measurable_const)).2
      (hInitF.mono fun _ hp => congrArg Prod.snd hp.1)
  have hRest (j : ℕ) : P.map (shiftCentered (δ j)) = K ∘ₘ ν (δ j) :=
    (hFR j).trans (hTails (cut j))
  have hVec := canonicalReflectedDriverVector_indep_of_random_initial_centered_restarts P hZero δ
    initialContactTime_tendsto (by
      intro j s t hst
      rw [hRest j]
      exact (hMixture _ (hν _ (initialContactTime_pos j))).2.1 s t hst)
  have hLower := canonicalReflectedDriver_indep_lowerPath_of_centered_restarts P
    (hZero.mono fun _ hp => congrArg (fun z : Inc => z.2.2) hp) δ initialContactTime_tendsto (by
      intro j
      rw [hRest j]
      exact (hMixture _ (hν _ (initialContactTime_pos j))).2.2)
  have hBm : Measurable (Driver : Path → C(ℝ≥0,Row)) := canonicalReflectedDriverVector.continuous_postcomp.measurable
  have hInd : iIndepFun (fun i => brownianVectorCoordinate i ∘ Driver) P := by
    let G (p : C(ℝ≥0,Row)) (i : Fin (n+2)) := brownianVectorCoordinate i p
    have hG : Measurable G := Measurable.of_eval measurable_brownianVectorCoordinate
    have hEach (i : Fin (n+2)) := (measurable_brownianVectorCoordinate i).comp hBm
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hEach i).aemeasurable)).mpr
    have hProd := hWInd.map_fun_eq_pi_map (fun i => (measurable_brownianVectorCoordinate i).aemeasurable)
    change P.map (G ∘ Driver) = _
    rw [← Measure.map_map hG hBm,hDriver]
    refine hProd.trans ?_
    congr 1
    funext i
    rw [← hDriver,Measure.map_map (measurable_brownianVectorCoordinate i) hBm]
  have hPView : P.map canonicalReflectedPositions = Q := by
    rw [show P = N.map F from rfl,Measure.map_map measurable_canonicalReflectedPositions hF,← hAQ]
    apply Measure.map_congr
    filter_upwards [hInitF,hAeq] with p hp ha
    apply ContinuousMap.ext
    intro t
    by_cases ht : t = 0
    · subst t
      exact congrArg Prod.fst hp.1
    · have htp : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht
      let v : PositiveTime := ⟨t,htp⟩
      exact (hp.2 v).trans (ha v).symm
  refine ⟨P,hP,hSDER,hZero,hInd,hVec,hLower,hPView,?_⟩
  intro t
  obtain ⟨j,hj⟩ := exists_restart_lt δ initialContactTime_tendsto t
  let g := shiftCentered (E := Pair) (G := Inc) (t.val-δ j)
  have hg : Measurable g := measurable_shiftCentered _
  have hS : g ∘ shiftCentered (δ j) = shiftCentered t.val := by
    funext p
    apply ContinuousMap.ext
    intro r
    have hEq : δ j+(t.val-δ j) = t.val := add_tsub_cancel_of_le hj.le
    simp only [g,Function.comp_apply,shiftCentered,recenter_apply,PositiveTimePathLaw.shift_apply,add_zero,
      sub_sub_sub_cancel_right,← add_assoc,hEq]
  have hR : g ∘ (Rcut j) = restrictCentered t :=
    funext fun p => (restrictCentered_eq_shiftCentered_of_le p hj.le).symm
  rw [← hS,← Measure.map_map hg (measurable_shiftCentered _),hFR j,
    Measure.map_map hg (measurable_restrictCentered _),hR,hTails]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
