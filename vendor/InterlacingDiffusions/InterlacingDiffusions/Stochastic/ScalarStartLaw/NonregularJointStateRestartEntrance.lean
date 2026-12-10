module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularFullPathKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestartKernel

/-! Positive deterministic cuts of the actual nonregular unequal entrance. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_tendsto)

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
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xi) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair

variable {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
  (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
  (hEigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y = fellerDoobEigenvalue rate t * h y)
  (hNorm : ∀ x : interiorStrictChamber I (n+2),
    0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x ∧
    kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x < ∞)

local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen

local notation "UpperM" =>
  actualNonregularUpperDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper hh hEigen hNorm

/-- The actual nonregular joint family depends only on elapsed time. -/
theorem actualNonregularJointDoobTransitionFamily_shift (s : ℝ≥0) :
    entranceShiftTransitions M s = M :=
  entranceShiftTransitions_eq_of_elapsed_family M
    (fun d => actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper d (η d) h)
    (fun _ _ => rfl) s

local notation "Path" => C(ℝ≥0,V)
local notation "PPath" => C(PositiveTime,Pair)
local notation "NPath" => C(PositiveTime,V)

/-- The full positive-time path readout of the joint state. -/
def nonregularPositiveTimeJointObservation {I : Set ℝ} {n : ℕ}
    (z₀ : UnequalInitialLive I n)
    (t : ℝ≥0) (p : C(PositiveTime,ReflectedPathValues (Fin (n+1)) (Fin n))) : UnequalInitialLive I n :=
  observe (observationIn z₀ id) z₀ t (canonicalReflectedPair.comp p)

/-- Both the raw positive-time pair and its typed state can be read on
the same full path for all positive times. -/
theorem nonregularPositiveTimeJointObservation_ae_physical
    (hOpen : IsOpen I) (z₀ : S) (P : Measure PPath) (N : Measure NPath)
    (hProject : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hPPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Sset) :
    ∀ᵐ p ∂N, ∀ t : PositiveTime,
      (p t).1 ∈ Sset ∧ (nonregularPositiveTimeJointObservation z₀ t.val p).val = (p t).1 := by
  let view (p : NPath) : PPath := canonicalReflectedPair.comp p
  have hView : Measurable view := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedPair.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hS : IsLocallyClosed (Sset : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      hOpen.isLocallyClosed hOpen.isLocallyClosed
  let q (j : ℕ) : PositiveTime := ⟨initialContactTime j,initialContactTime_pos j⟩
  have hAll : MeasurableSet {p : PPath | ∀ t : PositiveTime, p t ∈ Sset} := by
    have he : {p : PPath | ∀ t : PositiveTime, p t ∈ Sset} = ⋂ j : ℕ,
        restrict (E := Pair) (q j) ⁻¹' {p | ∀ t : ℝ≥0, p t ∈ Sset} := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
      constructor
      · intro hp j t
        exact hp _
      · intro hp t
        obtain ⟨j,hj⟩ := exists_restart_lt initialContactTime initialContactTime_tendsto t
        have hq : (q j).val ≤ t.val := hj.le
        have heq : (q j).val + (t.val-(q j).val) = t.val := add_tsub_cancel_of_le hq
        have hpt : restrict (q j) p (t.val-(q j).val) = p t :=
          congrArg p (Subtype.ext heq)
        rw [← hpt]
        exact hp j _
    rw [he]
    exact MeasurableSet.iInter fun j => (measurable_restrict (q j))
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hS)
  rw [← hProject] at hPPhys
  have hViewPhys : ∀ᵐ p ∂N, ∀ t : PositiveTime, (p t).1 ∈ Sset :=
    (ae_map_iff hView.aemeasurable hAll).mp hPPhys
  filter_upwards [hViewPhys] with p hp t
  exact ⟨hp t,by
    unfold nonregularPositiveTimeJointObservation
    rw [observe_pos]
    exact observationIn_coe_of_mem z₀ id _ (hp t)⟩

include hNorm in
/-- The anchored full entrance supplies the conditional-restart inputs
at every positive deterministic cut. All physical readouts use the
actual continuous pair and the same centered individual pushes. -/
theorem nonregularPositiveTimeFull_restartInputs
    (z₀ : S) (μ : ℝ≥0 → Measure Xi) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (Q : Kernel Xi Path) [IsMarkovKernel Q]
    (P : Measure PPath) (N : Measure NPath) [IsProbabilityMeasure N]
    (hQSDER : ∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1)))
    (hTails : ∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
      Q ∘ₘ μ (initialContactTime j))
    (hProject : N.map (fun p : NPath => canonicalReflectedPair.comp p) = P)
    (hFDD : HasEntranceFiniteDimensionalLaws P (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ μ t) M)
    (hPPhys : ∀ᵐ p ∂P, ∀ t : PositiveTime, p t ∈ Sset)
    (s : PositiveTime) :
    let Z := nonregularPositiveTimeJointObservation z₀
    let F := restrictCentered (E := Pair) s
    let E := N.map F
    ∃ hE : IsProbabilityMeasure E,
      letI := hE
      (∀ t, StronglyMeasurable (Z t)) ∧
      (∀ t > 0, IsProbabilityMeasure (Λ ∘ₘ μ t)) ∧
      HasEntranceFiniteDimensionalLaws N Z (fun t => Λ ∘ₘ μ t) M ∧
      (∀ t p, Z (s.val+t) p = observationIn z₀ id ((F p t).1)) ∧
      (∀ᵐ p ∂N, ∀ t, (observationIn z₀ id ((F p t).1)).val = (F p t).1) ∧
      HasCanonicalReflectedSDER E a b I (InterlacingWallIndices.unequal (n+1)) ∧
      (∀ᵐ (p : Path) ∂E, ∀ t : ℝ≥0, (p t).1 ∈ Sset) ∧
      (∀ (t : ℝ≥0) (i : Fin (n+2)) (j : Fin (n+1)),
        ∀ᵐ (p : Path) ∂E, (p t).1.1 i ≠ (p t).1.2 j) ∧
      (∀ᵐ z ∂N.map (Z s.val), z ∈ nonregularUnequalStrictStates I (n+1)) := by
  intro Z F E'
  let view (p : NPath) : PPath := canonicalReflectedPair.comp p
  have hView : Measurable view := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedPair.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hS : IsLocallyClosed (Sset : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hSm : MeasurableSet (Sset : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let O := observe (observationIn z₀ id) z₀
  have hOM (t : ℝ≥0) : Measurable (O t) :=
    measurable_observe _ (measurable_observationIn hSm z₀ measurable_id) z₀ t
  have hZM (t : ℝ≥0) : Measurable (Z t) := (hOM t).comp hView
  have hNFDD : HasEntranceFiniteDimensionalLaws N Z (fun t => Λ ∘ₘ μ t) M := by
    intro e he
    let O' (p : PPath) (t : ℝ≥0) := O (e+t) p
    have hO' : Measurable O' := Measurable.of_eval fun t => hOM (e+t)
    have hI : IdentDistrib (O' ∘ view) O' N P :=
      ⟨(hO'.comp hView).aemeasurable,hO'.aemeasurable,by rw [← hProject,Measure.map_map hO' hView]⟩
    exact hasMarkovFiniteDimensionalLaws_of_identDistrib
      (fun t => hZM (e+t)) (fun t => hOM (e+t)) hI (hFDD e he)
  have hInt := actualFellerUnequalWeightedDoob_intertwining (n := n+1)
    F₀ G₀ R hNull hc hk hv hLower hUpper 0 rate h hh hPos (hEigen 0) hNorm
  let : IsMarkovKernel Λ := hInt.1
  have hMargProb (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (Λ ∘ₘ μ t) := by
    let : IsProbabilityMeasure (μ t) := hμ t ht
    infer_instance
  have hViewPhys : ∀ᵐ p ∂N, ∀ t : PositiveTime, (p t).1 ∈ Sset :=
    (nonregularPositiveTimeJointObservation_ae_physical R.isOpen z₀ P N hProject hPPhys).mono
      fun p hp t => (hp t).1
  have hRec (t : ℝ≥0) (p : NPath) : Z (s.val+t) p = observationIn z₀ id ((F p t).1) := by
    let st : PositiveTime := ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩
    change O st.val (view p) = _
    exact observe_pos (observationIn z₀ id) z₀ st (view p)
  have hGood (u : ℝ≥0) (hu : 0 < u) :
      ∀ᵐ p ∂N, Z u p ∈ nonregularUnequalStrictStates I (n+1) := by
    let e := u/2
    have he : 0 < e := by positivity
    have heu : e < u := by dsimp [e]; exact NNReal.half_lt_self hu.ne'
    have heq : e + (u-e) = u := add_tsub_cancel_of_le heu.le
    have hAt := hNFDD e he
    rw [actualNonregularJointDoobTransitionFamily_shift F₀ G₀ R hNull hc hk rate h
      hv hLower hUpper Lb K hb hρ hNoise hh hPos hEigen e] at hAt
    have hG := ae_strict_of_actualNonregularJointMarkovFiniteDimensionalLaws
      F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb K hb hρ hNoise hh hPos hEigen
      N (fun t => Z (e+t)) (fun t => hZM (e+t)) _ hAt (tsub_pos_iff_lt.mpr heu)
    simpa only [heq] using hG
  have hF : Measurable F := measurable_restrictCentered s
  have hFPhys : ∀ᵐ p ∂N, ∀ t : ℝ≥0, (F p t).1 ∈ Sset :=
    hViewPhys.mono fun p hp t => hp ⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩
  have hRead : ∀ᵐ p ∂N, ∀ t, (observationIn z₀ id ((F p t).1)).val = (F p t).1 :=
    hFPhys.mono fun p hp t => observationIn_coe_of_mem z₀ id _ (hp t)
  have hPhys : ∀ᵐ (p : Path) ∂E', ∀ t : ℝ≥0, (p t).1 ∈ Sset :=
    (ae_map_iff hF.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        (hS.preimage continuous_fst))).2 hFPhys
  have hNo (t : ℝ≥0) (i : Fin (n+2)) (j : Fin (n+1)) :
      ∀ᵐ (p : Path) ∂E', (p t).1.1 i ≠ (p t).1.2 j := by
    have he : MeasurableSet {p : Path | (p t).1.1 i ≠ (p t).1.2 j} :=
      (measurableSet_eq_fun
        (((measurable_pi_apply i).comp measurable_fst).comp
          (measurable_fst.comp (ContinuousMap.measurable_eval t)))
        (((measurable_pi_apply j).comp measurable_snd).comp
          (measurable_fst.comp (ContinuousMap.measurable_eval t)))).compl
    apply (ae_map_iff hF.aemeasurable he).2
    filter_upwards [hGood (s.val+t) (s.property.trans_le (show s.val ≤ s.val+t from le_self_add)),hRead] with p hp hR
    rw [hRec t p] at hp
    have hh := noContact_of_mem_nonregularUnequalStrictStates hp i j
    rw [hR t] at hh
    exact hh
  have hCut : ∀ᵐ z ∂N.map (Z s.val), z ∈ nonregularUnequalStrictStates I (n+1) :=
    (ae_map_iff (hZM s.val).aemeasurable
      (measurableSet_nonregularUnequalStrictStates I (n+1))).2 (hGood s.val s.property)
  have hE : IsProbabilityMeasure E' := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure E' := hE
  refine ⟨hE,fun t => (hZM t).stronglyMeasurable,hMargProb,hNFDD,hRec,hRead,?_,hPhys,hNo,hCut⟩
  obtain ⟨j,hj⟩ := exists_restart_lt initialContactTime initialContactTime_tendsto s
  let r := (⟨initialContactTime j,initialContactTime_pos j⟩ : PositiveTime)
  let v := s.val-r.val
  have hr : r.val ≤ s.val := hj.le
  have hadd : r.val+v = s.val := add_tsub_cancel_of_le hr
  let : IsProbabilityMeasure (μ r.val) := hμ r.val r.property
  have hR := hasCanonicalReflectedSDER_mixture R (InterlacingWallIndices.unequal (n+1)) (μ r.val) Q hQSDER
  have hShift := centeredRestart_hasCanonicalReflectedSDER R (InterlacingWallIndices.unequal (n+1))
    (Q ∘ₘ μ r.val) v hR
  have hEq : E' = (Q ∘ₘ μ r.val).map (shiftCentered v) := by
    change N.map F = _
    rw [← hTails j,Measure.map_map (measurable_shiftCentered v) (measurable_restrictCentered r)]
    apply congrArg (fun J => N.map J)
    funext p
    apply ContinuousMap.ext
    intro t
    have h0 : r.val+(v+t) = s.val+t := by rw [← add_assoc,hadd]
    have hp (t : ℝ≥0) (ht : r.val+(v+t) = s.val+t) :
        p (⟨r.val+(v+t),r.property.trans_le (show r.val ≤ r.val+(v+t) from le_self_add)⟩ : PositiveTime) =
          p (⟨s.val+t,s.property.trans_le (show s.val ≤ s.val+t from le_self_add)⟩ : PositiveTime) := congrArg p (Subtype.ext ht)
    have hp0 : p (⟨r.val+v,r.property.trans_le (show r.val ≤ r.val+v from le_self_add)⟩ : PositiveTime) = p s :=
      congrArg p (Subtype.ext hadd)
    simp only [Function.comp_apply,F,restrictCentered,shiftCentered,recenter_apply,shift_apply,PositiveTimePathLaw.restrict_apply,
      add_zero,sub_sub_sub_cancel_right, hp t h0,hp0]
  have hAny : ∀ hQ : IsProbabilityMeasure ((Q ∘ₘ μ r.val).map (shiftCentered v)),
      letI := hQ
      HasCanonicalReflectedSDER ((Q ∘ₘ μ r.val).map (shiftCentered v)) a b I
        (InterlacingWallIndices.unequal (n+1)) := fun _ => hShift
  rw [← hEq] at hAny
  exact hAny hE

end InterlacingDiffusions.Stochastic.ScalarStartLaw
