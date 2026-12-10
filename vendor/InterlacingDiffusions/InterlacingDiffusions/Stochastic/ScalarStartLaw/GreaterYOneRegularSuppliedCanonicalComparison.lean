module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FullyRankedOneWallDoobComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedDoobCanonicalPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedTransformedSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedDoobInputLaw
public import InterlacingDiffusions.Stochastic.RandomInitialGreaterYFibreCharts

/-! Comparison of the supplied transformed greater-Y system with the
canonical reflected pair. The lower input can touch the regular wall
between deterministic observations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 3000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

variable {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  (W : ScalarOneWallExhaustion I isLower wall)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {n : ℕ}

local notation "XA" => (Fin (n+1) → ℝ)
local notation "YA" => (Fin (n+2) → ℝ)
local notation "Yi" => interiorStrictChamber I (n+2)
local notation "Phys" => interlacingLiveSet {z : XA × YA | greaterYInterlaces z.1 z.2}
  (insert wall I) (insert wall I)
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "CPath" => C(ℝ≥0,V)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}

include W R D L hb hρ hNoise in
/-- Equality of the complete lower paths and upper Brownian inputs
identifies the full physical pair law with the canonical solution. -/
theorem suppliedOneWallGreaterY_pair_identDistrib_canonical
    (x : Xi) (fallback : StrictGreaterYInitialFibre x)
    (S : SuppliedOneWallTransformedSystem P B hB ℱ hBa hind a b (insert wall I) w isLower wall x.val)
    (ν : Measure CPath) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalOneWallReflectedSDER ν a b I w isLower wall)
    (hLive : ∀ᵐ f ∂ν, ∀ t, (f t).1 ∈ Phys)
    (hInit : ν.map (fun f : CPath => (f 0).1.1) = Measure.dirac x.val)
    (hInput : IdentDistrib
      (fun ω : Ω => ((fun t : ℝ≥0 => (S.lower t ω).val),
        fun (i : Fin (n+1)) (t : ℝ≥0) => B i t ω))
      (fun f : CPath => ((fun t : ℝ≥0 => (f t).1.2),
        fun (i : Fin (n+1)) (t : ℝ≥0) => canonicalReflectedDriver i (f t))) P ν) :
    IdentDistrib (fun ω t => S.observation t ω) (fun f : CPath => fun t => (f t).1) P ν := by
  have hXν₀ : ∀ᵐ f ∂ν, ∀ i : Fin (n+1), (f 0).1.1 i = x.val i := by
    have hm : Measurable (fun f : CPath => (f 0).1.1) :=
      measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
    have he : ∀ᵐ f ∂ν, (f 0).1.1 = x.val := by
      apply ae_of_ae_map (f := fun f : CPath => (f 0).1.1) (p := fun z => z = x.val) hm.aemeasurable
      rw [hInit]
      exact ae_eq_dirac (fun z : XA => z)
    exact he.mono fun _ hω i => congrFun hω i
  have hGeoν : ∀ᵐ f ∂ν, ∀ t,
      StrictMono (f t).1.2 ∧ (∀ k, (f t).1.2 k ∈ insert wall I) ∧
      (∀ i, (f t).1.1 i ∈ insert wall I) ∧
      (∀ i k, InterlacingWallIndices.lower w i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, InterlacingWallIndices.upper w i = some k → (f t).1.1 i ≤ (f t).1.2 k) :=
    hLive.mono fun _ hf t =>
      ⟨(hf t).2.1,(hf t).2.2.2,(hf t).2.2.1,
        InterlacingWallIndices.greaterY_weak_incidence_iff.mp (hf t).1⟩
  have hBm (i : Fin (n+1)) (t : ℝ≥0) : Measurable (B i t) := (((hBa i) t).mono (ℱ.le t)).measurable
  let Ξ := NullMeasurableSpace CPath ν
  let Pν := ν.completion
  let _ : IsProbabilityMeasure Pν := completion_probability ν
  let ℱν : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ξ) :=
    completedPrefixFiltration (canonicalFiltration (E := V)) ν
  let raw : Ξ → CPath := fun f => f
  let Bν (i : Fin (n+1)) (t : ℝ≥0) (f : Ξ) := canonicalReflectedDriver i (raw f t)
  let Y' (t : ℝ≥0) (f : Ξ) := (raw f t).1.2
  let X' (t : ℝ≥0) (f : Ξ) := (raw f t).1.1
  have hBraw (i : Fin (n+1)) : StronglyAdapted (canonicalFiltration (E := V))
      (fun t f => canonicalReflectedDriver i (f t)) :=
    canonicalFiltration_adapted (canonicalReflectedDriver (κ := Fin (n+2)) i)
  have hBνa (i : Fin (n+1)) : StronglyAdapted ℱν (Bν i) :=
    completedPrefixFiltration_adapted (hBraw i)
  have hBν (i : Fin (n+1)) : IsBrownianReal (Bν i) Pν :=
    completedPrefixDriver_isBrownian (hSDER.driver_isBrownian i) (hBraw i)
  have hindν (i : Fin (n+1)) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun f => Bν i t f - Bν i s f) inferInstance) (ℱν s) Pν :=
    completedPrefixDriver_increment_indep (hSDER.driver_increment_indep i) s t hst
  have hNullν (N : Set Ξ) (_ : MeasurableSet N) (hN : Pν N = 0) : MeasurableSet[ℱν 0] N :=
    completedPrefixFiltration_null_initial (ℱ := canonicalFiltration (E := V)) (P := ν) N hN
  let up : C(V,Fin (n+1) → ℝ) := ⟨fun e => e.1.1,continuous_fst.comp continuous_fst⟩
  have hXa : StronglyAdapted ℱν X' := fun t => by
    let : MeasurableSpace Ξ := ℱν t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((completedPrefixFiltration_adapted (P := ν)
      (canonicalFiltration_adapted (canonicalUpperPosition (κ := Fin (n+2)) i))) t).measurable
  have hYa : StronglyAdapted ℱν Y' := fun t => by
    let : MeasurableSpace Ξ := ℱν t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((completedPrefixFiltration_adapted (P := ν)
      (canonicalFiltration_adapted (canonicalLowerCoordinate (ι := Fin (n+1)) i))) t).measurable
  have hXc : ∀ᵐ f ∂Pν, Continuous (fun t => X' t f) :=
    Eventually.of_forall fun f => up.continuous.comp (raw f).continuous
  have hYc : ∀ᵐ f ∂Pν, Continuous (fun t => Y' t f) :=
    Eventually.of_forall fun f => canonicalReflectedLowerRow.continuous.comp (raw f).continuous
  have hS (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hPhys : MeasurableSet (insert wall I) := R.isOpen.measurableSet.insert wall
  have hUpperν (T : ℝ≥0) : Nonempty
      (SuppliedOneWallRankedReflectedPrefix Pν Bν hBν ℱν hBνa hindν
        (fun r => Real.sqrt (2*a r)) b w isLower wall X' Y' (fun _ => T)) :=
    ⟨(hSDER.toOneWallRankedPrefix hPhys (D.continuousOn_insertWall R).2 hS (fun _ => T)
      (hGeoν.mono fun _ hω t _ => (hω t).2.2.2)).complete⟩
  let Wread (ω : Ω) (j : Fin (n+1) × ℝ≥0) : ℝ := B j.1 j.2 ω
  let Wread' (f : Ξ) (j : Fin (n+1) × ℝ≥0) : ℝ := Bν j.1 j.2 f
  let unpack (p : (ℝ≥0 → YA) × (Fin (n+1) → ℝ≥0 → ℝ)) :=
    ((fun j : Fin (n+1) × ℝ≥0 => p.2 j.1 j.2),p.1)
  have hu : Measurable unpack := (Measurable.of_eval fun j : Fin (n+1) × ℝ≥0 =>
    (measurable_pi_apply j.2).comp ((measurable_pi_apply j.1).comp measurable_snd)).prodMk measurable_fst
  have hRead : Measurable (fun f : CPath =>
      ((fun p : Fin (n+1) × ℝ≥0 => canonicalReflectedDriver p.1 (f p.2)),fun t => (f t).1.2)) :=
    (Measurable.of_eval fun j : Fin (n+1) × ℝ≥0 => (canonicalReflectedDriver (κ := Fin (n+2)) j.1).continuous.measurable.comp
      (ContinuousMap.measurable_eval j.2)).prodMk (Measurable.of_eval fun t =>
        canonicalReflectedLowerRow.continuous.measurable.comp (ContinuousMap.measurable_eval t))
  have hInput' : IdentDistrib (fun ω => (Wread ω,fun t => (S.lower t ω).val))
      (fun f => (Wread' f,fun t => Y' t f)) P Pν :=
    (hInput.comp hu).trans (identDistrib_completeObservable ν hRead).symm
  let Ωc := NullMeasurableSpace Ω P
  let Pc := P.completion
  let _ : IsProbabilityMeasure Pc := completion_probability P
  let ℱc : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ωc) := completedPrefixFiltration ℱ P
  let Bc (i : Fin (n+1)) (t : ℝ≥0) (ω : Ωc) := B i t ω
  let Xc (t : ℝ≥0) (ω : Ωc) := S.upper t ω
  let Yc (t : ℝ≥0) (ω : Ωc) := (S.lower t ω).val
  have hBca (i : Fin (n+1)) : StronglyAdapted ℱc (Bc i) := completedPrefixFiltration_adapted (hBa i)
  have hBc (i : Fin (n+1)) : IsBrownianReal (Bc i) Pc := completedPrefixDriver_isBrownian (hB i) (hBa i)
  have hindc (i : Fin (n+1)) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => Bc i t ω - Bc i s ω) inferInstance) (ℱc s) Pc :=
    completedPrefixDriver_increment_indep (hind i) s t hst
  have hXca : StronglyAdapted ℱc Xc := fun t => by
    let : MeasurableSpace Ωc := ℱc t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((completedPrefixFiltration_adapted (P := P) (fun s =>
      (continuous_apply i).comp_stronglyMeasurable (S.upper_adapted s))) t).measurable
  have hYca : StronglyAdapted ℱc Yc := fun t => by
    let : MeasurableSpace Ωc := ℱc t
    apply Measurable.stronglyMeasurable
    apply Measurable.of_eval
    intro i
    exact ((completedPrefixFiltration_adapted (P := P) (fun s =>
      (continuous_apply i).comp_stronglyMeasurable (S.lower_real_adapted s))) t).measurable
  have hUpperc (T : ℝ≥0) : Nonempty
      (SuppliedOneWallRankedReflectedPrefix Pc Bc hBc ℱc hBca hindc
        (fun r => Real.sqrt (2*a r)) b w isLower wall Xc Yc (fun _ => T)) :=
    (S.upper_prefix T).map fun U => U.complete
  have hInputc : IdentDistrib
      (fun (ω : Ωc) => ((fun j : Fin (n+1) × ℝ≥0 => Bc j.1 j.2 ω),fun t => Yc t ω))
      (fun f : Ξ => (Wread' f,fun t => Y' t f)) Pc Pν := by
    have hm : Measurable (fun ω : Ω => (Wread ω,fun t => (S.lower t ω).val)) :=
      (Measurable.of_eval fun j : Fin (n+1) × ℝ≥0 => hBm j.1 j.2).prodMk
        (Measurable.of_eval fun t => ((S.lower_real_adapted t).mono (ℱ.le t)).measurable)
    exact (identDistrib_completeObservable P hm).trans hInput'
  have hID := (completion_toRaw_measurePreserving ν).quasiMeasurePreserving
  have hOriginal := (completion_toRaw_measurePreserving P).quasiMeasurePreserving
  have hPair := suppliedFullyRankedOneWall_pair_joint_identDistrib_of_ae_continuous W w
    (fun i => by simp) (fun i => by simp) R D L hb hρ hNoise
    x.val fallback.lowerState (fun i => mem_insert_of_mem _ (x.property.2 i))
    fallback.lower_mem_interval fallback.strictMono
    fallback.weak_incidence.1 fallback.weak_incidence.2
    hBc hBca hindc hBν hBνa hindν
    (fun N _ => completedPrefixFiltration_null_initial (ℱ := ℱ) (P := P) N) hNullν
    (fun i t => (i,t)) (fun ω j => Bc j.1 j.2 ω) Wread' (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    Yc Y' hYca hYa (hOriginal.ae S.lower_continuous) hYc hInputc
    Xc X' hXca hXa (hOriginal.ae S.upper_continuous) hXc
    (hOriginal.ae S.upper_initial) (hID.ae hXν₀)
    (hOriginal.ae (by simpa only [insert_idem] using S.actual_geometry)) (hID.ae hGeoν) hUpperc hUpperν
  have hPath : Measurable (fun (f : CPath) t => (f t).1) :=
    Measurable.of_eval fun t => measurable_fst.comp (ContinuousMap.measurable_eval t)
  exact (identDistrib_completeObservable P (Measurable.of_eval S.observation_measurable)).symm.trans
    ((hPair.comp measurable_snd).trans (identDistrib_completeObservable ν hPath))


include W R D L hb hρ hNoise in
/-- The full physical pair law is determined by the lower initial law and
lower Markov transitions observed at fixed times, together with the usual
independent upper drivers. The physical lower paths may visit the wall. -/
theorem suppliedOneWallGreaterY_pair_identDistrib_of_lowerMarkov
    (x : Xi) (fallback : StrictGreaterYInitialFibre x)
    (S : SuppliedOneWallTransformedSystem P B hB ℱ hBa hind a b (insert wall I) w isLower wall x.val)
    (ν : Measure CPath) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalOneWallReflectedSDER ν a b I w isLower wall)
    (hLive : ∀ᵐ f ∂ν, ∀ t, (f t).1 ∈ Phys)
    (hInit : ν.map (fun f : CPath => (f 0).1.1) = Measure.dirac x.val)
    (YS : ℝ≥0 → Ω → Yi) (hYS : ∀ t, StronglyMeasurable (YS t))
    (hLowerEqS : ∀ t, (fun ω => (YS t ω).val) =ᵐ[P] fun ω => (S.lower t ω).val)
    (Yν : ℝ≥0 → CPath → Yi) (hYν : ∀ t, StronglyMeasurable (Yν t))
    (hLowerEq : ∀ t, (fun f => (Yν t f).val) =ᵐ[ν] fun f => (f t).1.2)
    (hLowerInit : P.map (YS 0) = ν.map (Yν 0))
    (M Mν : MarkovTransitionFamily Yi)
    (hK : ∀ s t, s ≤ t → Mν.kernel s t = M.kernel s t)
    (hLower : HasNaturalMarkovProperty P YS hYS M)
    (hLowerν : HasNaturalMarkovProperty ν Yν hYν Mν)
    (hDriverν : iIndepFun (fun (i : Fin (n+1)) (f : CPath) =>
      (canonicalReflectedDriver i).comp f) ν)
    (hIndν : IndepFun (fun f => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) ν) :
    IdentDistrib (fun ω t => S.observation t ω) (fun f : CPath => fun t => (f t).1) P ν := by
  have hBm (i : Fin (n+1)) (t : ℝ≥0) : Measurable (B i t) := (((hBa i) t).mono (ℱ.le t)).measurable
  obtain ⟨F,hF,hPhysical⟩ := exists_measurable_lowerContinuousPath P (fun t ω => (S.lower t ω).val)
    (fun t => ((S.lower_real_adapted t).mono (ℱ.le t)).measurable) S.lower_continuous
  let G (f : CPath) := canonicalReflectedLowerRow.comp f
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.2 fun t =>
    canonicalReflectedLowerRow.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hL : IdentDistrib F G P ν :=
    lowerContinuousPath_identDistrib_of_common_markov hF hG Subtype.val measurable_subtype_coe
      (fun t => (hLowerEqS t).trans (hPhysical.mono fun _ h => (h t).symm))
      hLowerEq hLowerInit hK hLower hLowerν
  have hFB : IndepFun F (fun ω i t => B i t ω) P := by
    change Indep (MeasurableSpace.comap F inferInstance)
      (MeasurableSpace.comap (fun ω i t => B i t ω) inferInstance) P
    rw [ContinuousPathHorizon.comap_continuousMap_eq_comap_evaluations]
    exact S.lower_independent_of_drivers.congr (hPhysical.mono fun _ h => (funext h).symm) EventuallyEq.rfl
  have h := suppliedDoobInput_identDistrib_canonicalDriver_of_lowerLaw hL
    (fun i => (hB i).toIsPreBrownianReal) hBm S.drivers_independent hFB
    (fun i => (hSDER.driver_isBrownian i).toIsPreBrownianReal) hDriverν hIndν
  let evaluatePair (p : C(ℝ≥0, YA) × (Fin (n+1) → ℝ≥0 → ℝ)) := ((fun t => p.1 t),p.2)
  have hEval : Measurable evaluatePair :=
    (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_fst).prodMk measurable_snd
  have hPairEq : (fun ω => evaluatePair (F ω,fun i t => B i t ω)) =ᵐ[P]
      fun ω => ((fun t => (S.lower t ω).val),fun i t => B i t ω) :=
    hPhysical.mono fun _ hω => Prod.ext (funext hω) rfl
  have hE := h.comp hEval
  have hInput := (IdentDistrib.of_ae_eq hE.aemeasurable_fst hPairEq).symm.trans hE
  exact suppliedOneWallGreaterY_pair_identDistrib_canonical W R D L hb hρ hNoise
    x fallback S ν hSDER hLive hInit hInput

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
