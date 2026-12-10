module

public import InterlacingDiffusions.Stochastic.CoincidenceMiddlePushShells
public import InterlacingDiffusions.Stochastic.FiniteMixedChartOccupationBudget
public import InterlacingDiffusions.Stochastic.FiniteMixedCoincidenceChartFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualFullHistoryRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualJointRestartOwnCurvature
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualAttach
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualOwnCurvatureFibreBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualSuppliedUpperInverseGap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualUpperHistoryGibbs

/-! Each true mixed moving-wall curvature cost is integrable through the
coincidence after normalized Gibbs conditioning. Summing across actual
restart shells bounds the initial accumulation of each individual push. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw
open FiniteMixedEqualRawPrefixData (ownCurvatureCost measurable_ownCurvatureCost)
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "I" => Ioo l u
local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "Live" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} I I
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Kdual" => Y.actualFiniteMixedUpperInteriorKernel (m := n+2)
  Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n+1) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n+1) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n+1)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "η" => fellerDoobEigenvalue

local notation "PositionTail" => C(PositiveTime,Pair)
local notation "Values" => ReflectedPathValues (Fin (n+2)) (Fin (n+2))
local notation "FullTail" => C(PositiveTime,Values)
local notation "FullPath" => C(ℝ≥0,Values)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := Fin (n+2)) (κ := Fin (n+2))


local notation "PositionPath" => C(ℝ≥0,Pair)
local notation "wall" => InterlacingWallIndices.equal (n+2)
local notation "strict" => finiteMixedEqualStrictStates l u (n+2)
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume I
local notation "δ" => initialContactTime
private theorem mixedInitialContactTime_strictAnti : StrictAnti initialContactTime := by
  intro i j hij
  unfold initialContactTime
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)

include F in
/-- The actual finite mixed entrance has finite initial regulators at
every moving contact indexed by a tail lower coordinate. -/
theorem finiteMixedEqual_tail_movingPushes_finite
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ z', h z' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarP t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (xRef : Xi) (zRef : Live)
    (ν : ℝ≥0 → Measure Xi) (hνExact : ν = confluentDoobDeterminantMeasure ref density g rate x₀)
    (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (joint : Measure PositionTail) [IsProbabilityMeasure joint] (N : Measure FullTail) [IsProbabilityMeasure N]
    (hView : N.map positiveTimeReflectedPositions = joint)
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun t => Λ h ∘ₘ ν t) M)
    (hRead : ∀ t : PositiveTime, (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (K : Kernel Xi FullPath) [IsMarkovKernel K]
    (hRows : ∀ x, FiniteMixedEqualRestartRow a b zRef x (Λ h) M (K x))
    (hTails : ∀ t : PositiveTime, N.map (restrictCentered t) = K ∘ₘ ν t.val)
    (Ppos : FullTail → PositionPath) (hPpos : Measurable Ppos)
    (hPosEq : ∀ᵐ p ∂N, ∀ t : PositiveTime, Ppos p t.val = (p t).1)
    (hStrict : ∀ᵐ p ∂N, ∀ t : PositiveTime, StrictMono (p t).1.1)
    (hStart : ∀ᵐ p ∂N, ∃ z ∈ Ioo l x₀,
      Ppos p 0 = ((fun _ => x₀),Fin.cases z (fun _ => x₀))) :
    ∀ (j : Fin (n+1)) (lower : Bool), ∀ᵐ p ∂N,
      BddBelow (range (fun k => physicalPushValue lower (if lower then j.succ else j.castSucc)
        (p ⟨δ k,initialContactTime_pos k⟩))) := by
  let Z := finiteMixedEqualPositiveTimeJointObservation zRef
  obtain ⟨Q,hQ,hStrictRows,hZ,hZRead,hZStrict,hConditional⟩ :=
    F.exists_actualFiniteMixedEqual_fullHistoryRestartKernel
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      rate h hh hPos hEigen hH xRef zRef ν hν joint N hView M hM hFDD hRead K hRows hTails
  let := hQ
  obtain ⟨r',s',hxChart,hChartSeg,C,Kφ,hLip,hInv⟩ :=
    F.finiteMixedEqualDoob_supplied_joint_upper_local_inverseGap_occupation (n := n+1)
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      hDual rate h hh hPos hEigen hH hx₀ g hg hW hJet hDet xRef zRef joint M hM
      (hνExact ▸ hFDD) hRead
  have hg' : ∀ j, ContDiffAt ℝ (n+1 : ℕ) (g j) x₀ := by
    simpa only [show n+2-1 = n+1 by omega] using hg
  obtain ⟨C',hC',d,hd,hCost⟩ :=
    exists_actualFiniteMixedEqualNormalizedLink_uniform_ownCurvatureCost A R hx₀ h hh hPos hH g hDet hg' hW
  let e := min (d/2) (min ((x₀-r')/2) ((s'-x₀)/2))
  have he : 0 < e := lt_min (by linarith) (lt_min (by linarith [hxChart.1]) (by linarith [hxChart.2]))
  have heD : e ≤ d/2 := min_le_left _ _
  have heL : e ≤ (x₀-r')/2 := (min_le_right _ _).trans (min_le_left _ _)
  have heU : e ≤ (s'-x₀)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let r := x₀-e
  let s := x₀+e
  have hxSmall : x₀ ∈ Ioo r s := ⟨by dsimp [r]; linarith,by dsimp [s]; linarith⟩
  have hNest : Icc r s ⊆ Ioo r' s' := by
    intro x hx
    have hxl : r ≤ x := hx.1
    have hxu : x ≤ s := hx.2
    dsimp [r] at hxl
    dsimp [s] at hxu
    exact ⟨by linarith [hxChart.1],by linarith [hxChart.2]⟩
  have hSmallI : Icc r s ⊆ I := hNest.trans (Ioo_subset_Icc_self.trans hChartSeg)
  have hNear (x : Xi) (hx : x.val ∈ interiorStrictChamber (Ioo r s) (n+2)) :
      ∀ i, |x.val i-x₀| ≤ d := by
    intro i
    obtain ⟨hl,hu⟩ := hx.2 i
    change x₀-e < x.val i at hl
    change x.val i < x₀+e at hu
    rw [abs_le]
    exact ⟨by linarith,by linarith⟩
  let sensor := finiteMixedCoincidenceChartSensor (m := n+2) l u r s
  let upper := finiteMixedUpperChartSensor (m := n+2) r s
  have hUpper : ∀ᵐ p ∂N, 0 < upper (Ppos p 0) := by
    filter_upwards [hStart] with p hp
    obtain ⟨z,_,hz⟩ := hp
    rw [hz]
    exact (finiteMixedUpperChartSensor_pos_iff _ _ _).mpr fun _ => hxSmall
  have hInitial : ∀ᵐ p ∂N, ∃ c, 0 < sensor c (Ppos p 0) := by
    filter_upwards [hStart] with p hp
    obtain ⟨z,hz,hp⟩ := hp
    rw [hp]
    exact finiteMixedCoincidenceChart_initial_shape (n := n) hxSmall hSmallI hz
  let T : ℝ≥0 := 1/2
  have hT : 0 < T := by norm_num [T]
  intro j lower
  let i := if lower then j.succ else j.castSucc
  let cost := ownCurvatureCost A lower i j.succ
  have hMeas : ∀ k, Measurable (cost k) := measurable_ownCurvatureCost A lower i j.succ
  have hGap : Integrable (fun q : ℝ × PositionTail =>
      finiteMixedUpperChartInverseGap r' s' j.castSucc j.succ q.1 q.2)
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod joint) :=
    (hInv (T : ℝ) (by norm_num [T]) (by norm_num [T]) j.castSucc j.succ (by
      change j.val < j.val+1
      omega)).1
  let readUpper : C(Pair,Row) := ⟨Prod.fst,continuous_fst⟩
  have hSection (k : ℕ) (t : PositiveTime) :
      (∫⁻ p in puncturedChartSurvival readUpper (interiorStrictChamber (Ioo r s) (n+2)) t,
        cost k (p t) ∂joint) ≤
      ∫⁻ p in puncturedChartSurvival readUpper (interiorStrictChamber (Ioo r' s') (n+2)) t,
        C' * ENNReal.ofReal (((p t).1 j.succ-(p t).1 j.castSucc)⁻¹) ∂joint := by
    have hGibbs := F.finiteMixedEqual_supplied_upper_chart_setLIntegral
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      rate h hh hPos hEigen hH ν hν xRef zRef joint M hM hFDD hRead t
      (interiorStrictChamber (Ioo r s) (n+2))
      (isOpen_interiorStrictChamber isOpen_Ioo _) (cost k ∘ Subtype.val)
      ((hMeas k).comp measurable_subtype_coe)
    exact lintegral_finiteMixed_upper_chart_cost_le_of_fibre (Λ h) xRef zRef joint t (hRead t)
      r s r' s' (Ioo_subset_Icc_self.trans hNest) (Ioo_subset_Icc_self.trans hSmallI)
      (cost k) hGibbs j.castSucc j.succ C' (fun x hx => hCost x (hNear x hx) j lower k)
  obtain ⟨G,B,hG,hMajor,hB,hMean⟩ := exists_finiteMixed_stopped_chart_cost_majorants N joint hView
    Ppos hPpos hPosEq hStrict r s r' s' hUpper T j.castSucc j.succ C' hC' cost hMeas hGap hSection
  obtain ⟨_,_,hAntiL,hAntiU,_⟩ := finiteMixedEqual_initial_push_antitone_and_net_moment A hlu N
    (fun k => finiteMixedEqual_sder_of_full_restarts A ν hν K (fun x => (hRows x).continuation)
      hTails ⟨δ k,initialContactTime_pos k⟩) i
  have hAnti : ∀ᵐ p ∂N, Antitone (fun k => physicalPushValue lower i (p ⟨δ k,initialContactTime_pos k⟩)) := by
    cases lower
    · exact hAntiU
    · exact hAntiL
  exact ae_bddBelow_initialPush_of_chart_shell_occupation N Ppos hPpos hPosEq Z hZ Subtype.val
    measurable_subtype_coe hZRead strict (measurableSet_finiteMixedEqualStrictStates l u _) hZStrict
    Q hConditional δ initialContactTime_pos mixedInitialContactTime_strictAnti initialContactTime_tendsto
    T hT upper sensor (finiteMixedCoincidenceChartSensor_pos_upper l u r s) hInitial lower i
    hAnti cost hMeas
    (fun c z hz hs t _ => F.tendstoInMeasure_finiteMixedEqualJointRestart_ownCurvature
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      rate h hh hPos hEigen zRef M hM z hz (Q z) (hStrictRows z hz) (sensor c) t lower i j.succ
      (by
        cases lower
        · exact InterlacingWallIndices.equal_upper_of_succ (by rfl)
        · exact InterlacingWallIndices.equal_lower j.succ)
      hs.le (fun v hv => finiteMixedCoincidenceChart_compact_subset hxSmall hSmallI c
        ((finiteMixedCoincidenceChartSensor_nonneg_bounds l u r s c v hv).1 i)))
    G hG hMajor B hB hMean

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
