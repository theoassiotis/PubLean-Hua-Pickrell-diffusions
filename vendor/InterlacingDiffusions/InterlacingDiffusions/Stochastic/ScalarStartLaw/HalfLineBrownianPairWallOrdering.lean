module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedUpperPaths
import Mathlib.Tactic

/-! The physical reflecting-Brownian carrier and its collision-killed
Doob law give strict upper order simultaneously at all times. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "X" => halfLineBrownianCanonicalKilled
local notation "Y" => halfLineBrownianCanonicalFamilies.primal
local notation "G" => halfLineBrownianCanonicalFamilies.dual
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1) R (fun _ => 1)


local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hHb" => (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal :
  Measurable halfLineBrownianH)

open ContinuousPathHorizon

open OneWallLifetimeKernelFamily

local notation "Xraw" => Fin 2 → ℝ
local notation "Xw" => HalfLineBrownianPairWallState
local notation "Kw" => halfLineBrownianPairWallKilledKernel
local notation "Ka" => (Y).actualOneWallUpperAmbientKernel (m := 2) G R D hNull hc₁ hk₁
  0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v

/-- The continuous physical upper Doob path is strictly ordered simultaneously
at every time, including starts at the regular reflecting wall. -/
theorem ae_strictMono_of_halfLineBrownianPairWallKernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Xw) (Z : ℝ≥0 → Ω → Xw) (hZ : ∀ t, StronglyMeasurable (Z t))
    (hMark : HasNaturalMarkovProperty P Z hZ halfLineBrownianPairWallTransitions)
    (hInit : P.map (Z 0)=Measure.dirac x)
    (raw : ℝ≥0 → Ω → Xraw) (hRaw : ∀ t, Measurable (raw t))
    (hObs : ∀ t, raw t =ᵐ[P] fun ω => (Z t ω).val)
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t => raw t ω)) :
    ∀ᵐ ω ∂P, ∀ t, StrictMono (raw t ω) := by
  classical
  let P' := constructedBrownianDriverMeasure (Fin 2)
  let Ω' := ConstructedBrownianDriverSpace (Fin 2)
  let 𝒢 := constructedBrownianDriverFiltration (Fin 2)
  let B' := constructedBrownianDriver (Fin 2)
  let _ : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability _
  obtain ⟨hB',hBa',hind',_,_,hNull'⟩ := constructedBrownianDrivers_contract (Fin 2)
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin 2)
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin 2)
  let V (i : Fin 2) := (exists_oneWallLifetimeKernelFamily_of_bcPlus
    (E := halfLineBrownianCanonicalFamilies.reflecting) (hB := hB' i) (hBa := hBa' i) (hind := hind' i)
    hNull' R D 0 halfLineBrownian_lipschitz scalarLinearYWModulus hN
    (by simp : (0 : ℝ) ∈ closure (Ioi 0)) (fun _ hz => hz)).some
  let z (j : Fin 2) : ↑(insert 0 (Ioi (0 : ℝ))) := ⟨x.val j,x.property.2 j⟩
  let U := oneWallUpperVectorPath V z
  let τ := oneWallUpperJointClock V z
  let alive := oneWallUpperSurvival V z
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0)<τ ω} :=
    𝒢.le t _ ((oneWallUpperJointClock_isStoppingTime V z).measurableSet_gt t)
  have hEv (t : ℝ≥0) : {ω | (t : WithTop ℝ≥0)<τ ω}=ᵐ[P'] alive t :=
    (ae_lt_oneWallUpperJointClock_iff V z R D 0 halfLineBrownian_lipschitz scalarLinearYWModulus hN t).mono
      fun ω hω => propext hω
  have hXa (t : ℝ≥0) : Measurable[𝒢 t] (U t) := by
    let : MeasurableSpace Ω' := 𝒢 t
    exact Measurable.of_eval fun j => (((V j).actual (z j)).path_adapted t).measurable
  have hXm (t : ℝ≥0) : Measurable (U t) := (hXa t).mono (𝒢.le t) le_rfl
  have hXw : MeasurableSet (Xw : Set Xraw) := measurableSet_oneWallUpperState isOpen_Ioi.measurableSet
  have hXa' (t : ℝ≥0) : Measurable[𝒢 t] (liveCarrierPath x U t) :=
    @liveCarrierPath_measurable_at Ω' Xraw (𝒢 t) _ Xw hXw x U t (hXa t)
  have hX0 (ω : Ω') : U 0 ω=x.val := funext fun j => ((V j).actual (z j)).path_initial ω
  have hInitAlive : ∀ᵐ ω ∂P', 0<τ ω := by
    filter_upwards [hEv 0] with ω hω
    rw [← WithTop.coe_zero]
    apply (Iff.of_eq hω).mpr
    refine ⟨?_,fun j => ?_⟩
    · rintro ⟨t,ht,htc⟩
      have he : t=0 := le_antisymm ht bot_le
      change ¬Function.Injective (U t ω) at htc
      rw [he,hX0] at htc
      exact htc x.property.1.injective
    · simpa only [WithTop.coe_zero] using ((V j).actual (z j)).lifetime_pos ω
  have hLive (T : ℝ≥0) : ∀ᵐ ω ∂P', (T : WithTop ℝ≥0)<τ ω →
      Continuous (fun t => U (min t T) ω) ∧ ∀ t≤T, U t ω∈strictChamber 2 := by
    filter_upwards [hEv T,ae_oneWallUpperSurvival_continuous_strict V R D 0
      halfLineBrownian_lipschitz scalarLinearYWModulus hN x T] with ω he hω hT
    obtain ⟨huc,hstate⟩ := hω (he ▸ hT)
    exact ⟨huc,fun t ht => (hstate t ht).1⟩
  have hAt (t : ℝ≥0) : ∀ᵐ ω ∂P', (t : WithTop ℝ≥0)<τ ω → U t ω∈Xw := by
    filter_upwards [hEv t,ae_oneWallUpperSurvival_continuous_strict V R D 0
      halfLineBrownian_lipschitz scalarLinearYWModulus hN x t] with ω he hω ht
    exact ((hω (he ▸ ht)).2 t le_rfl)
  have hK₀ : Kw 0=Kernel.id := (Y).actualOneWallUpperKernel_zero (m := 2) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v
  have hKAdd : ∀ s t, Kw (s+t)=Kw t ∘ₖ Kw s := (Y).actualOneWallUpperKernel_add (n := 1) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v q huv (Or.inl halfLineBrownian_upperSigma)
  have hMObs (t : ℝ≥0) : Measurable (liveCarrierPath x U t) := (hXa' t).mono (𝒢.le t) le_rfl
  have hCaught (E : Set Ω') (t : ℝ≥0) :
      (nnrealKilledCarrierMeasure (P'.restrict E) x U τ t).map Subtype.val =
        Measure.map (U t) (P'.restrict (E ∩ alive t)) := by
    rw [nnrealKilledCarrierMeasure,Measure.map_map measurable_subtype_coe (hMObs t),Real.toNNReal_coe]
    have hEvents : E ∩ {ω | (t : WithTop ℝ≥0)<τ ω}=ᵐ[P'] E ∩ alive t :=
      (hEv t).mono fun ω he => propext (and_congr_right' (Iff.of_eq he))
    rw [Measure.restrict_restrict (hτ t),inter_comm,Measure.restrict_congr_set hEvents]
    apply Measure.map_congr
    have hObsEq : ∀ᵐ ω ∂P'.restrict (E ∩ alive t), (t : WithTop ℝ≥0)<τ ω ∧ U t ω∈Xw := by
      rw [← Measure.restrict_congr_set hEvents,inter_comm,← Measure.restrict_restrict (hτ t)]
      filter_upwards [ae_restrict_mem (hτ t),ae_restrict_of_ae (ae_restrict_of_ae (hAt t))]
        with ω ht ho using ⟨ht,ho ht⟩
    exact hObsEq.mono fun ω hω => by
      simpa only [Function.comp_apply,Real.toNNReal_coe] using
        liveCarrierPath_coe_of_mem x U t ω (by simpa only [Real.toNNReal_coe] using hω.2)
  have hStep (s t : ℝ≥0) (hst : s<t) (E : Set Ω') (hE : MeasurableSet[𝒢 s] E) :
      nnrealKilledCarrierMeasure (P'.restrict E) x U τ t =
        (nnrealKilledCarrierMeasure (P'.restrict E) x U τ s).bind (Kw (t-s)) := by
    let J := (Xw : Set Xraw).piecewise (Ka (t-s)) (fun _ => 0)
    have hJ : Measurable J := (Ka (t-s)).measurable.piecewise hXw measurable_const
    apply (MeasurableEmbedding.subtype_coe hXw).map_injective
    rw [hCaught E t,Measure.map_comp _ _ measurable_subtype_coe]
    have hRestart := oneWallUpperCollisionKilledLaw_eq_bind V R D 0 halfLineBrownian_lipschitz scalarLinearYWModulus hN Y G
      hNull hc₁ hk₁ q q v huv (Or.inl halfLineBrownian_upperSigma) hNull' hPaths hVector x s (tsub_pos_of_lt hst) E hE
    change Measure.map (U (s+(t-s))) (P'.restrict (E ∩ alive (s+(t-s)))) =
      (Measure.map (U s) (P'.restrict (E ∩ alive s))).bind J at hRestart
    rw [add_tsub_cancel_of_le hst.le,← hCaught E s,
      Measure.bind_map measurable_subtype_coe.aemeasurable hJ.aemeasurable] at hRestart
    rw [hRestart]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun y => by
      rw [Kernel.map_apply _ measurable_subtype_coe]
      change J y.val=Measure.map (Subtype.val : Xw → Xraw) (Kw (t-s) y)
      unfold halfLineBrownianPairWallKilledKernel
      rw [(Y).map_actualOneWallUpperKernel_eq_ambient G R D hNull hc₁ hk₁
        0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v q huv
        (Or.inl halfLineBrownian_upperSigma) (tsub_pos_of_lt hst) y]
      exact piecewise_eq_of_mem _ _ _ y.property
  have hRefInit := nnrealKilledCarrierMeasure_zero_eq_dirac P' x U τ (ae_of_all _ hX0) hInitAlive
  have hHM : Measurable halfLineBrownianPairWallNormalizer :=
    measurable_kernelNormalizer halfLineBrownianPairWallFibreKernel ((hHb).comp measurable_liveYProjection)
  exact ae_openState_of_killedDoob_comparison (isOpen_strictChamber 2) P P' x Z hZ
    halfLineBrownianPairWallTransitions hMark hInit raw hRaw hObs hCont U hXm τ 𝒢 hτ hXa' hAt hLive
    Kw hK₀ hKAdd halfLineBrownianPairWallNormalizer hHM halfLineBrownianPairWall_normalizer_pos_finite
    (fun _ => 1) rfl (fun _ => by simp) (fun _ _ => by simp)
    (fun t y => by simpa using halfLineBrownianPairWall_normalizer_eigen t y)
    (fun _ _ => rfl) hStep hRefInit

end InterlacingDiffusions.Stochastic.ScalarStartLaw
