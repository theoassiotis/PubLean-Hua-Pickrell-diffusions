module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedUpperPaths
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov

/-! Autonomous one-wall paths provide a strict reference for any
Karlin–McGregor representation of their genuine killed rows. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {I : Set ℝ}
open OneWallLifetimeKernelFamily

local notation "X" => Fin (n+1) → ℝ
local notation "Xi" => interiorStrictChamber I (n+1)

/-- The independent collision-killed upper path, with an interior kernel
observation at each fixed surviving time. -/
structure OneWallUpperKilledCarrierReference {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P' : Measure Ω) (ℱ' : Filtration ℝ≥0 mΩ) (wall : ℝ) (x : Xi)
    (Ki : ℝ≥0 → Kernel Xi Xi) (U : ℝ≥0 → Ω → X) (τ : Ω → WithTop ℝ≥0) : Prop where
  path_measurable : ∀ t, Measurable (U t)
  survival_measurable : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω}
  observation_adapted : ∀ t : ℝ≥0, Measurable[ℱ' t] (liveCarrierPath x U t)
  fixedTime_interior : ∀ t : ℝ≥0, ∀ᵐ ω ∂P', (t : WithTop ℝ≥0) < τ ω → U t ω ∈ Xi
  continuous_physical : ∀ T : ℝ≥0, ∀ᵐ ω ∂P', (T : WithTop ℝ≥0) < τ ω →
    Continuous (fun t => U (min t T) ω) ∧ ∀ t ≤ T, U t ω ∈ interiorStrictChamber (insert wall I) (n+1)
  rows : ∀ t : ℝ≥0, nnrealKilledCarrierMeasure P' x U τ t = Ki t x
  transitions : ∀ s t : ℝ≥0, s < t → ∀ B, MeasurableSet[ℱ' s] B →
    nnrealKilledCarrierMeasure (P'.restrict B) x U τ t =
      (nnrealKilledCarrierMeasure (P'.restrict B) x U τ s).bind (Ki (t-s))

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ℱ' : Filtration ℝ≥0 mΩ'} {B' : Fin (n+1) → ℝ≥0 → Ω' → ℝ}
  {hB' : ∀ i, IsBrownianReal (B' i) P'} {hBa' : ∀ i, StronglyAdapted ℱ' (B' i)}
  {hind' : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (ℱ' s) P'}
  {a b : ℝ → ℝ} {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (V : ∀ i, OneWallLifetimeKernelFamily a b W (hB' i) ℱ' (hBa' i) (hind' i))
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (hNull' : ∀ N : Set Ω', P' N = 0 → MeasurableSet[ℱ' 0] N)
  (hPaths : iIndepFun (fun i ω t => B' i t ω) P')
  (hVector : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω i => B' i t ω-B' i s ω) inferInstance) (ℱ' s) P')

local notation "Xw" => interiorStrictChamber (insert wall I) (n+1)

include R D hb hρ hNoise hNull' hPaths hVector in
theorem oneWallUpperKilledCarrierReference_of_rows
    (Ki : ℝ≥0 → Kernel Xi Xi) (Ka : ℝ≥0 → Kernel X X) (hKi₀ : Ki 0 = Kernel.id)
    (hMap : ∀ t > 0, ∀ x : Xi, Measure.map Subtype.val (Ki t x) = Ka t x.val)
    (hRow : ∀ t > 0, ∀ x : Xw, Ka t x.val =
      oneWallUpperCollisionKilledLaw V (fun i => ⟨x.val i,x.property.2 i⟩) t)
    (x : Xi) :
    let xw := regularInteriorUpperInclusion (wall := wall) x
    let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨xw.val i,xw.property.2 i⟩
    OneWallUpperKilledCarrierReference P' ℱ' wall x Ki
      (oneWallUpperVectorPath V z) (oneWallUpperJointClock V z) := by
  classical
  let i : Xi → Xw := regularInteriorUpperInclusion (wall := wall)
  let xw := i x
  let z (j : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨xw.val j,xw.property.2 j⟩
  let U := oneWallUpperVectorPath V z
  let τ := oneWallUpperJointClock V z
  let alive := oneWallUpperSurvival V z
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ'.le t _ ((oneWallUpperJointClock_isStoppingTime V z).measurableSet_gt t)
  have hEv (t : ℝ≥0) : {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[P'] alive t :=
    (ae_lt_oneWallUpperJointClock_iff V z R D L hb hρ hNoise t).mono fun ω hω => propext hω
  have hXa (t : ℝ≥0) : Measurable[ℱ' t] (U t) := by
    let : MeasurableSpace Ω' := ℱ' t
    exact Measurable.of_eval fun j => (((V j).actual (z j)).path_adapted t).measurable
  have hXm (t : ℝ≥0) : Measurable (U t) := (hXa t).mono (ℱ'.le t) le_rfl
  have hXi : MeasurableSet (Xi : Set X) := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hXw : MeasurableSet (Xw : Set X) := measurableSet_oneWallUpperState R.isOpen.measurableSet
  have hXa' (t : ℝ≥0) : Measurable[ℱ' t] (liveCarrierPath x U t) :=
    @liveCarrierPath_measurable_at Ω' X (ℱ' t) _ Xi hXi x U t (hXa t)
  have hX0 (ω : Ω') : U 0 ω = x.val := funext fun j => ((V j).actual (z j)).path_initial ω
  have hInitAlive : ∀ᵐ ω ∂P', 0 < τ ω := by
    filter_upwards [hEv 0] with ω hω
    rw [← WithTop.coe_zero]
    apply (Iff.of_eq hω).mpr
    refine ⟨?_,fun j => ?_⟩
    · rintro ⟨t,ht,htc⟩
      have he : t = 0 := le_antisymm ht bot_le
      change ¬Function.Injective (U t ω) at htc
      rw [he,hX0] at htc
      exact htc x.property.1.injective
    · simpa only [WithTop.coe_zero] using ((V j).actual (z j)).lifetime_pos ω
  have hLive (T : ℝ≥0) : ∀ᵐ ω ∂P', (T : WithTop ℝ≥0) < τ ω →
      Continuous (fun t => U (min t T) ω) ∧ ∀ t ≤ T, U t ω ∈ interiorStrictChamber (insert wall I) (n+1) := by
    filter_upwards [hEv T,ae_oneWallUpperSurvival_continuous_strict V R D L hb hρ hNoise xw T]
      with ω he hω hT
    exact hω (he ▸ hT)
  have hAt (t : ℝ≥0) : ∀ᵐ ω ∂P', (t : WithTop ℝ≥0) < τ ω → U t ω ∈ Xi := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact ae_of_all _ fun ω _ => hX0 ω ▸ x.property
    · apply (ae_restrict_iff' (hτ t)).mp
      apply (ae_map_iff (hXm t).aemeasurable hXi).mp
      rw [Measure.restrict_congr_set (hEv t)]
      change ∀ᵐ y ∂oneWallUpperCollisionKilledLaw V z t, y ∈ (Xi : Set X)
      rw [← hRow t ht xw]
      have hSame : Ka t xw.val = Measure.map Subtype.val (Ki t x) := (hMap t ht x).symm
      rw [hSame]
      exact (ae_map_iff (measurable_subtype_coe (p := fun y => y ∈ Xi)).aemeasurable hXi).2
        (ae_of_all _ fun y => y.property)
  have hMObs (t : ℝ≥0) : Measurable (liveCarrierPath x U t) :=
    (hXa' t).mono (ℱ'.le t) le_rfl
  have hCaught (A : Set Ω') (t : ℝ≥0) :
      (nnrealKilledCarrierMeasure (P'.restrict A) x U τ t).map Subtype.val =
        Measure.map (U t) (P'.restrict (A ∩ alive t)) := by
    rw [nnrealKilledCarrierMeasure,Measure.map_map measurable_subtype_coe (hMObs t),
      Real.toNNReal_coe]
    have hEvents : A ∩ {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[P'] A ∩ alive t :=
      (hEv t).mono fun ω he => propext (and_congr_right' (Iff.of_eq he))
    rw [Measure.restrict_restrict (hτ t),inter_comm,Measure.restrict_congr_set hEvents]
    apply Measure.map_congr
    have hObsEq : ∀ᵐ ω ∂P'.restrict (A ∩ alive t), (t : WithTop ℝ≥0) < τ ω ∧ U t ω ∈ Xi := by
      rw [← Measure.restrict_congr_set hEvents,inter_comm,← Measure.restrict_restrict (hτ t)]
      filter_upwards [ae_restrict_mem (hτ t),ae_restrict_of_ae (ae_restrict_of_ae (hAt t))]
        with ω ht ho using ⟨ht,ho ht⟩
    exact hObsEq.mono fun ω hω => by
      simpa only [Function.comp_apply,Real.toNNReal_coe] using
        liveCarrierPath_coe_of_mem x U t ω (by simpa only [Real.toNNReal_coe] using hω.2)
  have hStep (s t : ℝ≥0) (hst : s < t) (A : Set Ω') (hA : MeasurableSet[ℱ' s] A) :
      nnrealKilledCarrierMeasure (P'.restrict A) x U τ t =
        (nnrealKilledCarrierMeasure (P'.restrict A) x U τ s).bind (Ki (t-s)) := by
    let J := (Xw : Set X).piecewise (Ka (t-s)) (fun _ => 0)
    have hJ : Measurable J := (Ka (t-s)).measurable.piecewise hXw measurable_const
    apply (MeasurableEmbedding.subtype_coe hXi).map_injective
    rw [hCaught A t,Measure.map_comp _ _ measurable_subtype_coe]
    have hRestart := oneWallUpperCollisionKilledLaw_eq_bind_of_rows V R D L hb hρ hNoise
      hNull' hPaths hVector xw s (t-s) A hA J hJ (fun _ => piecewise_eq_of_notMem _ _ _) (fun y => by
        exact (piecewise_eq_of_mem _ _ _ y.property).trans (hRow (t-s) (tsub_pos_of_lt hst) y))
    change Measure.map (U (s+(t-s))) (P'.restrict (A ∩ alive (s+(t-s)))) =
      (Measure.map (U s) (P'.restrict (A ∩ alive s))).bind J at hRestart
    rw [add_tsub_cancel_of_le hst.le,← hCaught A s,
      Measure.bind_map measurable_subtype_coe.aemeasurable hJ.aemeasurable] at hRestart
    rw [hRestart]
    apply Measure.bind_congr_right
    exact ae_of_all _ fun y => by
      rw [Kernel.map_apply _ measurable_subtype_coe]
      change J y.val = Measure.map (Subtype.val : Xi → X) (Ki (t-s) y)
      rw [hMap (t-s) (tsub_pos_of_lt hst) y]
      exact piecewise_eq_of_mem _ _ _ (i y).property
  have hRefInit := nnrealKilledCarrierMeasure_zero_eq_dirac P' x U τ (ae_of_all _ hX0) hInitAlive
  have hRows (t : ℝ≥0) : nnrealKilledCarrierMeasure P' x U τ t = Ki t x := by
    rcases eq_zero_or_pos t with rfl | ht
    · simpa only [NNReal.coe_zero,hKi₀,Kernel.id_apply] using hRefInit
    apply (MeasurableEmbedding.subtype_coe hXi).map_injective
    have h := hCaught univ t
    rw [Measure.restrict_univ,univ_inter] at h
    rw [h,hMap t ht]
    exact (hRow t ht xw).symm
  exact ⟨hXm,hτ,hXa',hAt,hLive,hRows,hStep⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
