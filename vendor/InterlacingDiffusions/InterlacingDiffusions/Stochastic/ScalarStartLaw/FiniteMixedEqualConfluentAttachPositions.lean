module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentPositivePositions
public import InterlacingDiffusions.Stochastic.EqualPositiveTimeCoincidence

/-! Attach the actual finite mixed equal-size joint position law when the
first lower coordinate has a right-hand limit. The attachment retains
all positive-time restart and entrance identities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_tendsto)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {n : ℕ} {l u : ℝ}

local notation "Row" => (Fin (n+1) → ℝ)
local notation "Pair" => Row × Row
local notation "Live" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} (Ioo l u) (Ioo l u)
local notation "Physical" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} (Icc l u) (Ico l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xphysical" => interiorStrictChamber (Ioc l u) (n+1)
local notation "Tail" => C(PositiveTime,Pair)
local notation "Path" => C(ℝ≥0,Pair)

/-- The first lower marginal of the typed joint entrance at positive
times. The source entrance uses the actual normalized fibre for β. -/
def finiteMixedEqualFirstLowerEntranceMarginal
    (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (t : PositiveTime) : ProbabilityMeasure ℝ :=
  ⟨(β t.val).map (fun z : Live => z.val.2 0),
    (Measure.isProbabilityMeasure_map_iff (((measurable_pi_apply 0).comp measurable_snd).comp
      measurable_subtype_coe).aemeasurable).2 (hβ t.val t.property)⟩

/-- The physical geometry of the strict restart rows holds simultaneously at every positive time. -/
theorem ae_finiteMixedEqual_positiveTime_geometry
    (κ : Kernel Xi Path) (ν : ℝ≥0 → Measure Xi) (joint : Measure Tail)
    (hRows : ∀ x, ∀ᵐ p ∂κ x, ∀ t, p t ∈ Physical ∧ (p t).1 ∈ Xphysical)
    (hRest : ∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val) :
    ∀ᵐ p ∂joint, ∀ t : PositiveTime, p t ∈ Physical ∧ (p t).1 ∈ Xphysical := by
  let S : Set Pair := Physical ∩ Prod.fst ⁻¹' Xphysical
  have h1 : IsLocallyClosed (Physical : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_equalInterlacing (n+1))
      isClosed_Icc.isLocallyClosed (isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed)
  have hClosed : IsClosed (scalarInteriorProduct (Iic u) (n+1)) := by
    simp only [scalarInteriorProduct,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Iic.preimage (continuous_apply i)
  have hEq : scalarInteriorProduct (Ioc l u) (n+1) =
      scalarInteriorProduct (Ioi l) (n+1) ∩ scalarInteriorProduct (Iic u) (n+1) := by
    ext z
    simp only [scalarInteriorProduct,mem_ofPred_eq,mem_inter_iff,mem_Ioc,mem_Ioi,mem_Iic,forall_and]
  have h2 : IsLocallyClosed (Xphysical : Set Row) := by
    unfold interiorStrictChamber
    rw [hEq]
    exact (isOpen_strictChamber (n+1)).isLocallyClosed.inter
      ((isOpen_scalarInteriorProduct isOpen_Ioi _).isLocallyClosed.inter hClosed.isLocallyClosed)
  have hS : IsLocallyClosed S := h1.inter (h2.preimage continuous_fst)
  have hMeas : MeasurableSet {p : Path | ∀ t : ℝ≥0, p t ∈ S} :=
    OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hS
  have hCut (j : ℕ) : ∀ᵐ p ∂joint, ∀ t : ℝ≥0,
      PositiveTimePathLaw.restrict ⟨initialContactTime j,initialContactTime_pos j⟩ p t ∈ S := by
    let s : PositiveTime := ⟨initialContactTime j,initialContactTime_pos j⟩
    have hMix : ∀ᵐ p ∂κ ∘ₘ ν s.val, ∀ t : ℝ≥0, p t ∈ S :=
      Measure.ae_comp_of_ae_ae hMeas (ae_of_all _ hRows)
    rw [← hRest s] at hMix
    exact ae_of_ae_map (measurable_restrict s).aemeasurable hMix
  filter_upwards [ae_all_iff.mpr hCut] with p hp t
  obtain ⟨j,hj⟩ := exists_restart_lt initialContactTime initialContactTime_tendsto t
  have he : PositiveTimePathLaw.restrict ⟨initialContactTime j,initialContactTime_pos j⟩ p
      (t.val-initialContactTime j) = p t :=
    congrArg p (Subtype.ext (add_tsub_cancel_of_le hj.le))
  exact he ▸ hp j (t.val-initialContactTime j)

/-- The original finite mixed equal-size entrance extends to the full
continuous joint position law as soon as the actual first lower
coordinate converges. The exact normalized positive-time first marginals
then converge weakly to its literal time-zero law. -/
theorem exists_finiteMixedEqualDoob_continuousJoint_of_firstLimit
    (x₀ : ℝ) (κ : Kernel Xi Path) (ν : ℝ≥0 → Measure Xi)
    (joint : Measure Tail) [IsProbabilityMeasure joint] (A : Measure C(ℝ≥0,Row))
    (hStart : ∀ᵐ p ∂A, p 0 = (fun _ => x₀))
    (hView : A.map puncture = joint.map (fun p =>
      (⟨Prod.fst,continuous_fst⟩ : C(Pair,Row)).comp p))
    (hRows : ∀ x, ∀ᵐ p ∂κ x, ∀ t, p t ∈ Physical ∧ (p t).1 ∈ Xphysical)
    (hRest : ∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val)
    (zRef : Live) (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (M : MarkovTransitionFamily Live)
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef) β M)
    (hRead : ∀ t : PositiveTime, (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (hFirst : ∀ᵐ p ∂joint, ∃ z : ℝ,
      Tendsto (fun t : PositiveTime => (p t).2 0) zeroGerm (𝓝 z)) :
    ∃ (Z : Tail → ℝ) (Q : Measure Path) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Z ∧ (∀ᵐ p ∂joint, Z p ∈ Icc l x₀) ∧
      (∀ᵐ p ∂joint, Tendsto (fun t : PositiveTime => (p t).2 0) zeroGerm (𝓝 (Z p))) ∧
      Q.map puncture = joint ∧
      (∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),Fin.cases ((p 0).2 0) (fun _ => x₀))) ∧
      (∀ᵐ p ∂Q, (p 0).2 0 ∈ Icc l x₀) ∧
      (∀ᵐ p ∂Q, ∀ t : PositiveTime, p t.val ∈ Physical ∧ (p t.val).1 ∈ Xphysical) ∧
      (∀ t : PositiveTime, Q.map (shift t.val) = κ ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws (Q.map puncture) (observe (observationIn zRef id) zRef) β M ∧
      Q.map (fun p : Path => (p 0).2 0) = joint.map Z ∧
      (∀ t : PositiveTime, Q.map (fun p : Path => (p t.val).2 0) =
        (finiteMixedEqualFirstLowerEntranceMarginal β hβ t).val) ∧
      Tendsto (finiteMixedEqualFirstLowerEntranceMarginal β hβ) zeroGerm
        (𝓝 ⟨Q.map (fun p : Path => (p 0).2 0), inferInstance⟩) := by
  have hGeom := ae_finiteMixedEqual_positiveTime_geometry κ ν joint hRows hRest
  have hUpper := ae_tendsto_equalUpper_at_coincidence_of_punctureLaw x₀ joint A hStart hView
  obtain ⟨Z,Q,hQ,hZm,hZmem,hZ,hViewQ,hShape,hMem,hMarg,hWeak⟩ :=
    exists_attach_equal_coincidence l x₀ joint (hGeom.mono fun _ hp t => (hp t).1.1)
      (hGeom.mono fun _ hp t => ((hp t).1.2.2.2 0).1) hUpper hFirst
  let := hQ
  have hGeoQ : ∀ᵐ p ∂Q, ∀ t : PositiveTime, p t.val ∈ Physical ∧ (p t.val).1 ∈ Xphysical :=
    ae_of_ae_map measurable_puncture.aemeasurable (hViewQ.symm ▸ hGeom)
  have hTails (t : PositiveTime) : Q.map (shift t.val) = κ ∘ₘ ν t.val := by
    rw [← hRest t,← hViewQ,Measure.map_map (measurable_restrict t) measurable_puncture]
    rfl
  have hLiveM : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  let O (t : PositiveTime) (p : Tail) := observationIn zRef id (p t)
  have hO (t : PositiveTime) : Measurable (O t) :=
    (measurable_observationIn hLiveM zRef measurable_id).comp (ContinuousMap.measurable_eval t)
  let f (z : Live) := z.val.2 0
  have hf : Measurable f :=
    ((measurable_pi_apply 0).comp measurable_snd).comp measurable_subtype_coe
  have hPair (t : PositiveTime) : joint.map (O t) = β t.val := by
    have he : O t = observe (observationIn zRef id) zRef t.val := by
      funext p
      exact (observe_pos (observationIn zRef (id : Pair → Pair)) zRef t p).symm
    rw [he]
    simpa only [add_zero] using (hFDD t.val t.property).initial
  have hFirstPos (t : PositiveTime) :
      joint.map (fun p : Tail => (p t).2 0) = (finiteMixedEqualFirstLowerEntranceMarginal β hβ t).val := by
    change _ = (β t.val).map f
    rw [← hPair t,Measure.map_map hf (hO t)]
    exact Measure.map_congr ((hRead t).mono fun p hp => (congrArg (fun q : Pair => q.2 0) hp).symm)
  refine ⟨Z,Q,hQ,hZm,hZmem,hZ,hViewQ,hShape,hMem,hGeoQ,hTails,hViewQ.symm ▸ hFDD,hMarg,?_,?_⟩
  · intro t
    have hm : Measurable (fun p : Tail => (p t).2 0) :=
      ((measurable_pi_apply 0).comp measurable_snd).comp (ContinuousMap.measurable_eval t)
    have he : Q.map (fun p : Path => (p t.val).2 0) = joint.map (fun p : Tail => (p t).2 0) := by
      rw [← hViewQ,Measure.map_map hm measurable_puncture]
      rfl
    exact he.trans (hFirstPos t)
  · exact hWeak.tendsto.congr fun t => Subtype.ext (hFirstPos t)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
