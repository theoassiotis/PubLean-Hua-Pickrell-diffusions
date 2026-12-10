module

public import InterlacingDiffusions.Analysis.LocalDeterminantPushChart
public import InterlacingDiffusions.Stochastic.DeterminantChartPushOccupation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularConfluentLowerLogDrift
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularFellerLowerChartGenerator

/-! Common physical chart for the two-level determinant coincidence
estimate, with the actual pointwise killed eigen-equation and a finite
absolute-time running-cost majorant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Sset" => interlacingLiveSet (unequalInitialWeak (n+1)) I I
local notation "S" => UnequalInitialLive I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Tail" => C(PositiveTime,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "Lk" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phi" => scalarLampertiPrimitive a c
local notation "d" => (fun q => deriv a q-b q)

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "HN" => kernelNormalizer Lk hPair
local notation "eta" => fellerDoobEigenvalue rate
local notation "Link" => @normalizedLink (↥Xi) S _ _ Lk
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair

/-- On one fixed chart, all upper and lower coefficients are the actual
ones, the local C² representative satisfies the actual killed
eigen-equation, and the accumulated physical cost has finite mean. -/
theorem exists_nonregularConfluent_lowerDeterminantPushChart
    (hn : 2 ≤ n+1)
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K₀ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun z => deriv a z-b z) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K₀ : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂yKilled t y = eta t * h y)
    (hNorm : ∀ x : Xi, 0 < HN x ∧ HN x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hgC2 : ∀ j, ContDiffAt ℝ 2 (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ)
      (fun z => actualLifetimeRegularDensity G₀ R.dual hNull hc
        (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t z y) x₀)
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (hEnt : IsKernelEntranceLaw
      (fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (eta t) HN) ν)
    (z₀ : S) (Q : Measure C(ℝ≥0,Pair)) [IsProbabilityMeasure Q]
    (hInit : ∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀)))
    (hPhys : ∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Sset)
    (M : MarkovTransitionFamily S)
    (hMK : ∀ s t, M.kernel s t =
      actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper (t-s) (eta (t-s)) h)
    (hLaw : HasEntranceFiniteDimensionalLaws (Q.map puncture)
      (observe (observationIn z₀ id) z₀) (fun t => Link ∘ₘ ν t) M)
    (N : Measure Tail) [IsProbabilityMeasure N]
    (hProject : N.map positiveTimeReflectedPositions = Q.map puncture)
    (F : Tail → C(ℝ≥0,Pair))
    (hAttach : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (T : ℝ≥0) (hT : 0 < T) (hT₁ : T < 1) :
    ∃ (L l u U : ℝ) (H : (Fin (n+1) → ℝ) → ℝ) (Dx Dy Kg m : ℝ≥0),
      L < l ∧ l < x₀ ∧ x₀ < u ∧ u < U ∧ Icc L U ⊆ I ∧ ContDiff ℝ 2 H ∧
      (∀ y : Y, (∀ i, y.val i ∈ Ioo L U) → (h y).toReal = H y.val) ∧
      (∀ y : Y, (∀ i, y.val i ∈ Icc l u) →
        (∑ i, (a (y.val i)*vectorSecondPartial H i i y.val + d (y.val i)*vectorPartial H i y.val)) =
          rate*H y.val) ∧
      (∀ z ∈ Icc l u, |scalarDiffusionGenerator a b phi z| ≤ (Dx : ℝ)) ∧
      (∀ z ∈ Icc l u, |scalarDiffusionGenerator a d phi z| ≤ (Dy : ℝ)) ∧
      (∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x < y → (phi y-phi x)⁻¹ ≤ (Kg : ℝ)*(y-x)⁻¹) ∧
      0 < m ∧ (∀ z ∈ Icc l u, (m : ℝ) ≤ scalarLampertiSlope a z) ∧
      let B := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
      ∃ G : ℝ × Tail → ℝ≥0∞, AEMeasurable G (B.prod N) ∧ (∫⁻ q, G q ∂B.prod N) < ∞ ∧
        ∀ᵐ q ∂B.prod N, q.1.toNNReal < continuousChartExit (jointIntervalChartSensor l u) T (F q.2) →
          ENNReal.ofReal ((↑(m⁻¹) : ℝ)*physicalChartPushCost a l u H (Dx+2*Dy) Kg
            (q.2 (positiveTimeOfReal q.1)).1.2) ≤ G q := by
  obtain ⟨lLog,uLog,hxLog,_,hLog⟩ := nonregularUnequal_lower_logDerivative_timeIntegral_integrable
    F₀ G₀ R hNull hc hk rate h hn hv hLower hUpper hb hyb hh hPos hEigen hNorm hx₀ g hg hW hDet hJet
    ν hν hEnt z₀ Q hInit hPhys M hMK hLaw
  obtain ⟨lGap,uGap,hxGap,_,_,_,_,hGap⟩ := nonregularUnequal_lower_inverseGap_timeIntegral_bound
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper hb hyb hh hPos hEigen hNorm hx₀ g hg hW hDet hJet
    ν hν hEnt z₀ Q hInit hPhys M hMK hLaw
  let V := I ∩ (Ioo lLog uLog ∩ Ioo lGap uGap)
  have hV : IsOpen V := R.isOpen.inter (isOpen_Ioo.inter isOpen_Ioo)
  obtain ⟨L,l,u,U,hLl,hlx,hxu,huU,hOuter,H,hH,hJets⟩ :=
    exists_evaluationDeterminant_C2_nestedChart g hgC2 hV ⟨hx₀,hxLog,hxGap⟩
  have hlu := hlx.le.trans hxu.le
  have hBig : Icc L U ⊆ I := hOuter.trans inter_subset_left
  have hClosed : Icc l u ⊆ I := (Icc_subset_Icc hLl.le huU.le).trans hBig
  let O : Set (Fin (n+1) → ℝ) := ⋂ i, (fun y => y i) ⁻¹' Ioo L U
  have hO : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have hRep (y : Y) (hy : ∀ i, y.val i ∈ Ioo L U) : (h y).toReal = H y.val := by
    have hp : 0 < evaluationDeterminant g y.val := ENNReal.ofReal_pos.mp ((hDet y).symm ▸ (hPos y).1)
    rw [← hDet y,ENNReal.toReal_ofReal hp.le,
      (hJets y.val (fun i => Ioo_subset_Icc_self (hy i))).self_of_nhds]
  let l' := (L+l)/2
  let u' := (u+U)/2
  have hLl' : L < l' := by dsimp [l']; linarith
  have hl'l : l' < l := by dsimp [l']; linarith
  have huu' : u < u' := by dsimp [u']; linarith
  have hu'U : u' < U := by dsimp [u']; linarith
  have hl'u' := hl'l.le.trans (hlu.trans huu'.le)
  have hGen (y : Y) (hy : ∀ i, y.val i ∈ Icc l u) :
      (∑ i, (a (y.val i)*vectorSecondPartial H i i y.val + d (y.val i)*vectorPartial H i y.val)) =
        rate*H y.val := by
    apply actualFellerLowerChartGenerator_eq_eigen_of_killed_eigenrelation F₀ G₀ R hNull hc hk
      hv hLower hUpper Lb Ly K₀ hb hyb hρ hNoise rate h hh hPos hEigen z₀ H hH O hO
      (fun y h => hRep y (fun i => mem_iInter.mp h i)) hl'u'
      ((Icc_subset_Icc hLl'.le hu'U.le).trans hBig) ?_ y
      (fun i => ⟨hl'l.trans_le (hy i).1,(hy i).2.trans_lt huu'⟩)
    intro w hw
    apply mem_iInter.mpr
    intro i
    exact ⟨hLl'.trans_le (hw i).1,(hw i).2.trans_lt hu'U⟩
  obtain ⟨Dx,hDx⟩ := R.exists_lamperti_generator_bound hc hClosed
  obtain ⟨Dy,hDy⟩ := R.dual.exists_lamperti_generator_bound hc hClosed
  obtain ⟨K,hKpos,hK⟩ := exists_lampertiInverseGap_le_mul_physicalInverseGap R hc hlu hClosed
  obtain ⟨m,hmpos,hm⟩ := R.exists_lampertiSlope_lower_bound hlu hClosed
  let Kg : ℝ≥0 := ⟨K,hKpos.le⟩
  let m' : ℝ≥0 := ⟨m,hmpos.le⟩
  refine ⟨L,l,u,U,H,Dx,Dy,Kg,m',hLl,hlx,hxu,huU,hBig,hH,hRep,hGen,hDx,hDy,hK,hmpos,hm,?_⟩
  have hSmall : Ioo l u ⊆ V := Ioo_subset_Icc_self.trans
    ((Icc_subset_Icc hLl.le huU.le).trans hOuter)
  have hS : ∀ᵐ p ∂N, ∀ t : PositiveTime, StrictMono (p t).1.2 := by
    rw [← hProject] at hPhys
    have h := ae_of_ae_map measurable_positiveTimeReflectedPositions.aemeasurable hPhys
    exact h.mono fun _ h t => (h t).2.1
  have htr : 0 < (T : ℝ) := by exact_mod_cast hT
  have ht₁ : (T : ℝ) < 1 := by exact_mod_cast hT₁
  exact exists_physicalChartPushCost_occupationMajorant (ι := Fin (n+2)) (n := n) a g H hH
    (fun z hz => (hSmall hz).2.1) (fun z hz => (hSmall hz).2.2)
    (fun y hy => hJets y (fun i => Icc_subset_Icc hLl.le huU.le (hy i)))
    (Dx+2*Dy) Kg m'⁻¹ T (Q.map puncture) N hProject F hAttach hS
    (fun i => (hLog T htr ht₁ i).1.congr (ae_of_all _ fun q => by rfl))
    (fun i => (hGap T htr ht₁ i.castSucc i.succ i.castSucc_lt_succ).1.congr
      (ae_of_all _ fun q => by rfl))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
