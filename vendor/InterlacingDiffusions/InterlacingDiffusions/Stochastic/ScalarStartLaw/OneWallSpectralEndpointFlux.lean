module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConservativeSpectralEndpointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedPairMeasure
import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConservativeDynkin
import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival

/-! Endpoint scale flux for the actual conservative diffusion with one
regular reflecting endpoint and one inaccessible endpoint. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)

include hNull R D hc hk L hb hρ hnoise in
set_option maxHeartbeats 1200000 in
/-- The actual one-wall law supplies the bounded-test pairing. Its
inaccessible end and its genuine Neumann test at the reflecting end
give both signed speed-tail formulas. -/
theorem scaleFlux_tails_of_inaccessible_opposite_endpoint
    {v : ℝ} (hv : v ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤)
    (hSpeedFinite : scalarSpeedMeasure a b I c k univ < ⊤)
    (φ : ℝ → ℝ) (hφM : Measurable φ) (hφC : ContDiffOn ℝ 2 φ I)
    (hφL2 : MemLp φ 2 (scalarSpeedMeasure a b I c k))
    (rate : ℝ) (hEigen : EqOn (scalarDiffusionGenerator a b φ) (fun x => -rate * φ x) I)
    (hEig : ∀ t : ℝ≥0, ∀ x : I, (∫ y, φ y ∂F.law ⟨x.val,Or.inr x.property⟩ t) =
      Real.exp (-rate*(t:ℝ)) * φ x.val) :
    ∀ y ∈ I, scalarScaleFlux a b c k φ y =
      rate * ∫ x in Ioi y, φ x ∂scalarSpeedMeasure a b I c k ∧
      scalarScaleFlux a b c k φ y =
        -rate * ∫ x in Iic y, φ x ∂scalarSpeedMeasure a b I c k := by
  let K := F.realStartKernel hNull R D L hb hρ hnoise
  let μ := scalarSpeedMeasure a b I c k
  have hAlive (x : ↑(insert wall I : Set ℝ)) :
      ∀ᵐ sample ∂P, (F.actual x).lifetime sample = ⊤ :=
    (F.actual x).lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top R D hc hk hv hSigma
  have hMap (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) :
      K (x.val,t) = P.map ((F.actual x).path t) := by
    change F.realStartKernel hNull R D L hb hρ hnoise (x.val,t) = _
    rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x.val,t) x.property,law,
      Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [hAlive x] with sample h
    change (t : WithTop ℝ≥0) < (F.actual x).lifetime sample
    rw [h]
    exact WithTop.coe_lt_top t
  have hMass : ∀ᵐ x ∂μ, K (x,1) univ = 1 := by
    filter_upwards [ae_mem_scalarSpeedMeasure R c k] with x hx
    let w : ↑(insert wall I : Set ℝ) := ⟨x,Or.inr hx⟩
    have hm : Measurable ((F.actual w).path 1) :=
      (((F.actual w).path_adapted 1).mono (ℱ.le 1)).measurable
    change K (w.val,1) univ = _
    rw [hMap,Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]
  refine scaleFlux_tails_of_conservative_transition_eigenfunction R hc hk hSpeedFinite K
    (F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise) hMass ?_ ?_ φ hφM hφC hφL2 rate hEigen ?_
  · intro t
    exact F.speedPairMeasure_swap hNull R D L hb hρ hnoise hc hk t
  · intro p q hpq hI
    let f := scalarSmoothStep p q
    have hf := scalarSmoothStep_contDiff p q
    filter_upwards [ae_mem_scalarSpeedMeasure R c k] with x hx
    let w : ↑(insert wall I : Set ℝ) := ⟨x,Or.inr hx⟩
    change (∫ y, f y ∂K (w.val,1)) - f x =
      ∫ s in Ioc (0 : ℝ) 1, ∫ y, scalarDiffusionGenerator a b f y ∂K (w.val,s.toNNReal)
    simp_rw [hMap w]
    exact (F.actual w).map_path_dynkin_of_conservative R D (hAlive w) hpq.le hI f hf
      (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).1)
      (fun y hy => (scalarSmoothStep_jets_zero_off_segment hpq hy).2) 1
  · intro t
    filter_upwards [ae_mem_scalarSpeedMeasure R c k] with x hx
    change (∫ y, φ y ∂F.realStartKernel hNull R D L hb hρ hnoise (x,t)) = _
    rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,t)
      (Or.inr hx : x ∈ insert wall I)]
    exact hEig t ⟨x,hx⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
