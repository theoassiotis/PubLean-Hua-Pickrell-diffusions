module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConservativeSpectralEndpointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedL2
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundCDF
import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDynkin

/-! The finite-speed endpoint flux for the actual compact two-wall
reflecting diffusion. The joint start-and-time kernel uses the existing
positive-time continuous CDF and the exact time-zero point mass. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))

local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb
local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "μ" => scalarSpeedMeasure a b I mid 1

/-- At zero the ambient kernel is the point mass at the projected start. -/
theorem ambientReflectedTimeKernel_zero (x : ℝ) :
    κ 0 x = Measure.dirac (projIcc l u hlu.le x).val := by
  rw [ambientReflectedTimeKernel,Kernel.coe_mk,F.reflectedTimeLaw_zero hlu,
    Measure.map_dirac' measurable_subtype_coe]

set_option maxHeartbeats 1000000 in
/-- The genuine ambient reflected laws form one Borel kernel in start
and time, including time zero. -/
def ambientReflectedStartKernel : Kernel (ℝ × ℝ≥0) ℝ := by
  let K (q : ℝ × ℝ≥0) := κ q.2 q.1
  let (q : ℝ × ℝ≥0) : IsProbabilityMeasure (K q) :=
    (F.ambientReflectedTimeKernel_markov hlu hNull L hb q.2).isProbabilityMeasure q.1
  refine ⟨K, ?_⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic
  rintro _ ⟨y,rfl⟩
  let U : Set (ℝ × ℝ≥0) := {q | 0 < q.2}
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_snd
  let e (q : U) : Ioi (0 : ℝ≥0) × Icc l u × ℝ :=
    (⟨q.val.2,q.property⟩,projIcc l u hlu.le q.val.1,y)
  have he : Continuous e :=
    (continuous_subtype_val.snd.subtype_mk _).prodMk
      ((continuous_projIcc.comp continuous_subtype_val.fst).prodMk continuous_const)
  let p (q : U) := ENNReal.ofReal (F.reflectedRealCDF q.val.2
    (projIcc l u hlu.le q.val.1) y)
  have hp : Measurable p := ENNReal.measurable_ofReal.comp
    ((F.continuous_reflectedRealCDF_joint hlu hNull L hb).comp he).measurable
  let z (q : ↑Uᶜ) := (Measure.dirac (projIcc l u hlu.le q.val.1).val) (Iic y)
  have hz : Measurable z := (Measure.measurable_coe measurableSet_Iic).comp
    (Measure.measurable_dirac.comp
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_subtype_val.fst)).measurable)
  convert hp.dite hz hU using 1
  funext q
  by_cases hq : q ∈ U
  · rw [dite_eq_left hq]
    change κ q.2 q.1 (Iic y) = ENNReal.ofReal (F.reflectedRealCDF q.2
      (projIcc l u hlu.le q.1) y)
    rw [show F.reflectedRealCDF q.2 (projIcc l u hlu.le q.1) y = (κ q.2 q.1).real (Iic y)
      from F.reflectedRealCDF_eq_timeLaw hlu q.2 (projIcc l u hlu.le q.1) y,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [dite_eq_right hq]
    have ht : q.2 = 0 := le_antisymm (le_of_not_gt hq) bot_le
    change κ q.2 q.1 (Iic y) = Measure.dirac (projIcc l u hlu.le q.1).val (Iic y)
    rw [ht,ambientReflectedTimeKernel_zero F hlu hNull L hb]

local notation "K" => F.ambientReflectedStartKernel hlu hNull L hb

/-- The joint kernel is the original compact reflected law at each
positive or zero elapsed time. -/
theorem ambientReflectedStartKernel_apply (x : ℝ) (t : ℝ≥0) :
    K (x,t) = κ t x := rfl

set_option maxHeartbeats 1150000 in
/-- The finite-speed endpoint flux formulas for the actual compact
reflected eigenfunction, at the midpoint speed normalization. -/
theorem scaleFlux_tails_of_two_regular_reflecting
    (R : ScalarDiffusionRegularOn a b I)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (hφC : ContDiffOn ℝ 2 φ I)
    (hφL2 : MemLp φ 2 μ) (rate : ℝ)
    (hEigen : EqOn (scalarDiffusionGenerator a b φ) (fun x => -rate * φ x) I)
    (hEig : ∀ t : ℝ≥0, ∀ x ∈ I, (∫ y, φ y ∂κ t x) =
      Real.exp (-rate*(t:ℝ)) * φ x) :
    ∀ y ∈ I, scalarScaleFlux a b mid 1 φ y = rate * ∫ x in Ioi y, φ x ∂μ ∧
      scalarScaleFlux a b mid 1 φ y = -rate * ∫ x in Iic y, φ x ∂μ := by
  have hmid : mid ∈ I := ⟨by linarith,by linarith⟩
  let : IsFiniteMeasure μ := twoRegular_speed_measure_isFinite hlu E
  have hMass (q : ℝ × ℝ≥0) : K q univ = 1 := by
    let : IsMarkovKernel (κ q.2) :=
      F.ambientReflectedTimeKernel_markov hlu hNull L hb q.2
    change κ q.2 q.1 univ = 1
    exact measure_univ
  have hMap (x : Icc l u) (t : ℝ≥0) : K (x.val,t) = P.map ((F.reflected x).path t) := by
    change (F.reflectedTimeLaw hlu t (projIcc l u hlu.le x.val)).map Subtype.val = _
    rw [projIcc_of_mem hlu.le x.property,F.map_reflectedTimeLaw_coe hlu]
  refine scaleFlux_tails_of_conservative_transition_eigenfunction R hmid (by positivity)
    (measure_lt_top μ univ) K (fun q => (hMass q).le)
    (Eventually.of_forall fun x => hMass (x,1)) ?_ ?_ φ hφM hφC hφL2 rate hEigen ?_
  · intro t
    exact F.ambientReflectedTimeKernel_speed_swap hlu hNull L hb t
  · intro p q hpq hI
    let f := scalarSmoothStep p q
    have hf := scalarSmoothStep_contDiff p q
    obtain ⟨_,_,_,_,_,g,_,hGC,_,C,_,hG,_,hGen⟩ :=
      R.exists_global_bounded_generator_test p q hpq.le hI f hf
        (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).1)
        (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).2)
    have hjet (x : ℝ) (hx : x ∉ Icc p q) :
        deriv f x = 0 ∧ deriv (deriv f) x = 0 := by
      obtain ⟨h1,h2⟩ := scalarSmoothStep_jets_zero_off_segment hpq hx
      exact ⟨h1,by simpa only [f,show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,
        iteratedDeriv_one,iteratedDeriv_zero] using h2⟩
    have hL : deriv f l = 0 := (hjet l (fun h => lt_irrefl l (hI h).1)).1
    have hU : deriv f u = 0 := (hjet u (fun h => lt_irrefl u (hI h).2)).1
    have hTestGen : EqOn g (scalarDiffusionGenerator E.diffusion E.drift f) (Icc l u) := by
      intro x hx
      rw [hGen x]
      by_cases hx' : x ∈ Icc p q
      · rw [scalarDiffusionGenerator,scalarDiffusionGenerator,E.diffusion_eq hx,E.drift_eq hx]
      · simp only [scalarDiffusionGenerator,(hjet x hx').1,(hjet x hx').2,mul_zero,add_zero]
    filter_upwards [ae_mem_scalarSpeedMeasure R mid 1] with x hx
    let w : Icc l u := ⟨x,Ioo_subset_Icc_self hx⟩
    change (∫ y, f y ∂K (w.val,1)) - f x =
      ∫ s in Ioc (0 : ℝ) 1, ∫ y, scalarDiffusionGenerator a b f y ∂K (w.val,s.toNNReal)
    simp_rw [hMap w]
    simpa only [NNReal.coe_one,hGen] using F.reflected_timeLaw_forward_dynkin hlu
      (fun N _ hN => hNull N hN) w f g hf hL hU hGC.measurable C hG hTestGen 1
  · intro t
    filter_upwards [ae_mem_scalarSpeedMeasure R mid 1] with x hx
    exact hEig t x hx

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
