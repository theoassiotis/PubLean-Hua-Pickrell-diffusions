module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedTransformedSystem
public import InterlacingDiffusions.Stochastic.RandomInitialEqualContinuousCoupling

/-! The equal-size transformed source theorem on an arbitrary supplied
Brownian basis. The supplied lower row is specified by its actual Doob
Markov law and the lower marginal of the normalized initial fibre link. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon SuppliedLiveLowerCharts

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
local notation "N" => n+1
local notation "Chamber" => interiorStrictChamber I N
local notation "Joint" => EqualInitialLive I N
local notation "Pair" => (Fin N → ℝ) × (Fin N → ℝ)
local notation "V" => ReflectedPathValues (Fin N) (Fin N)
local notation "CPath" => C(ℝ≥0,V)
local notation "w" => InterlacingWallIndices.equal N
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing N) speed
local notation "hpL" => physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing N) hfSpeed
local notation "pKilled" => actualEqualFellerBlockKernel (n := N) F₀ G₀ R hNull₀ hc hk
local notation "dualScale" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "yKilled" => actualFellerKMKernel (n := N) G₀ R.dual hNull₀ hc dualScale

variable (x : interiorStrictChamber I (n+1)) (rate : ℝ)
  (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : Joint → Chamber)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate
local notation "yDoob" => fun d : ℝ≥0 => actualFellerKMDoobKernel (n := N)
  G₀ R.dual hNull₀ hc dualScale d (η d) h

set_option maxHeartbeats 3000000 in
/-- Any supplied equal-size transformed system has the prescribed upper
Karlin–McGregor Doob law and the joint transformed block law in their
respective natural filtrations, with their actual initial laws and
simultaneous physical state identification. -/
theorem suppliedEqualDoob_markov_of_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y)
    (hH : ∀ x', 0 < H x' ∧ H x' < ∞)
    (A : SuppliedTransformedSystem P B hB ℱ hBa hind a b I w x.val)
    (M : MarkovTransitionFamily Chamber) (hYm : ∀ t, StronglyMeasurable (A.lower t))
    (hM : HasNaturalMarkovProperty P A.lower hYm M)
    (hMK : ∀ s t, s ≤ t → M.kernel s t = yDoob (t-s))
    (hInit : letI := hpL
      P.map (A.lower 0) = ((normalizedLink L hPair) ∘ₘ Measure.dirac x).map liveYProjection) :
    letI := hpL
    letI (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
      actualEqualFellerBlockKernel_isFinite F₀ G₀ R hNull₀ hc hk hv hLower hUpper d
    ∃ z₀ : Joint,
      let Xobs (t : ℝ≥0) (ω : Ω) := observationIn x Prod.fst (A.observation t ω)
      let Jobs (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (A.observation t ω)
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, A.upper t ω ∈ interiorStrictChamber I N ∧
        (Xobs t ω).val = A.upper t ω ∧ (Jobs t ω).val = A.observation t ω) ∧
      P.map (Xobs 0) = Measure.dirac x ∧
      P.map (Jobs 0) = normalizedLink L hPair ∘ₘ Measure.dirac x ∧
      (∃ (MX : MarkovTransitionFamily Chamber) (hX : ∀ t, StronglyMeasurable (Xobs t)),
        (∀ s t, MX.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk (t-s) (η (t-s)) H) ∧
        HasNaturalMarkovProperty P Xobs hX MX) ∧
      (∃ (MJ : MarkovTransitionFamily Joint) (hJ : ∀ t, StronglyMeasurable (Jobs t)),
        (∀ s t, MJ.kernel s t = hTransform (pKilled (t-s)) (η (t-s)) hPair) ∧
        HasNaturalMarkovProperty P Jobs hJ MJ) := by
  let _ := hpL
  let _ (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
    actualEqualFellerBlockKernel_isFinite F₀ G₀ R hNull₀ hc hk hv hLower hUpper d
  let ι := Fin N ⊕ Fin N
  let Pc := Measure.pi (fun _ : ι => P₀)
  let driver := finiteBrownianCopy (ι := ι) B₀
  have hB₀m (t : ℝ≥0) : Measurable (B₀ t) := ((hBa₀ t).mono (ℱ₀.le t)).measurable
  have hD (i : ι) : IsBrownianReal (driver i) Pc := finiteBrownianCopy_isBrownianReal P₀ B₀ hB₀ i
  have hDm (i : ι) (t : ℝ≥0) : Measurable (driver i t) := (hB₀m t).comp (measurable_pi_apply i)
  have hDi : iIndepFun (fun i ω t => driver i t ω) Pc := finiteBrownianCopy_iIndepFun_paths P₀ B₀ hB₀m
  obtain ⟨z₀,_,ν,_,hν,hSDER,_,hiD,hGD,_,_,_,_,hXPhys,hYJPhys,hXInit,_,hJInit,hJ,hX,hY⟩ :=
    actualFellerEqualContinuousCoupling_nonregular_BC F₀ G₀ R hNull₀ hc hk Pc driver hD hDm hDi
      x rate h hv hLower hUpper Lb Ly K hb hyb hρ hnoise hh hPosFin hEigen hH
  let _ := hν
  let Xν (t : ℝ≥0) (f : CPath) := observationIn x (fun z : V => z.1.1) (f t)
  let Yν (t : ℝ≥0) (f : CPath) := observationIn (liveYProjection z₀) (fun z : V => z.1.2) (f t)
  let Jν (t : ℝ≥0) (f : CPath) := observationIn z₀ (fun z : V => z.1) (f t)
  obtain ⟨MY,hMY,hKY,hMarkovY⟩ := hY
  obtain ⟨MX,hMX,hKX,hMarkovX⟩ := hX
  obtain ⟨MJ,hMJ,hKJ,hMarkovJ⟩ := hJ
  have hYνInit : ν.map (Yν 0) = ((normalizedLink L hPair) ∘ₘ Measure.dirac x).map liveYProjection := by
    have he : Yν 0 =ᵐ[ν] liveYProjection ∘ Jν 0 := by
      filter_upwards [hYJPhys] with f hf
      apply Subtype.ext
      exact (hf 0).1.trans (congrArg Prod.snd (hf 0).2).symm
    rw [Measure.map_congr he, ← Measure.map_map measurable_liveYProjection (hMJ 0).measurable, hJInit]
  have hXνZero : ∀ᵐ f ∂ν, ∀ i, (f 0).1.1 i = x.val i := by
    have hAtZero : ∀ᵐ f ∂ν, Xν 0 f = x := by
      have he : ∀ᵐ y ∂(ν.map (Xν 0)), y = x := by rw [hXInit]; exact ae_eq_dirac id
      exact (ae_map_iff (hMX 0).aemeasurable (measurableSet_singleton x)).mp he
    filter_upwards [hAtZero,hXPhys] with f hx hf i
    exact congrFun ((hf 0).symm.trans (congrArg Subtype.val hx)) i
  have hGeoν : ∀ᵐ f ∂ν, ∀ t,
      StrictMono (f t).1.2 ∧ (∀ k, (f t).1.2 k ∈ I) ∧ (∀ i, (f t).1.1 i ∈ I) ∧
        (∀ i k, (w).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
        (∀ i k, (w).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k) := by
    filter_upwards [hYJPhys] with f hf t
    have hLive : (f t).1 ∈ interlacingLiveSet (equalInitialWeak N) I I := (hf t).2 ▸ (Jν t f).property
    exact ⟨hLive.2.1,hLive.2.2.2,hLive.2.2.1,InterlacingWallIndices.equal_weak_incidence hLive.1⟩
  obtain ⟨ω,hω⟩ := (A.upper_initial.and A.actual_geometry).exists
  have h0 : A.upper 0 ω = x.val := funext hω.1
  have hGeo0 := hω.2 0
  have hCharts : Nonempty (Charts (I := I) (c := c) w x.val) :=
    exists_charts E₀ x.property.2 hGeo0.2.1 hGeo0.1
      (by simpa only [h0] using hGeo0.2.2.1) (by simpa only [h0] using hGeo0.2.2.2)
  obtain ⟨charts⟩ := hCharts
  let Aaug := A.nullAugmented
  have hPairLaw : IdentDistrib (fun ω t => A.observation t ω) (fun (f : CPath) t => (f t).1) P ν :=
    suppliedDoobPair_identDistrib_canonical hB
      (fun i => stronglyAdapted_nullAugmentedFiltration ℱ P (B i) (hBa i))
      (fun i _ _ hst => nullAugmented_increment_indep (hindD := hind) i hst)
      (fun event _ => nullAugmentedFiltration_null_initial ℱ P event) R charts Lb K hb hρ hnoise
      hSDER hXνZero hGeoν hiD hGD A.upper (fun t ω => (A.lower t ω).val)
      Aaug.upper_adapted Aaug.lower_real_adapted A.upper_continuous A.lower_continuous A.upper_initial
      A.actual_geometry Aaug.upper_prefix A.drivers_independent A.lower_independent_of_drivers
      Subtype.val measurable_subtype_coe (Eventually.of_forall fun _ _ => rfl)
      (fun t => hYJPhys.mono fun _ hf => (hf t).1) (hInit.trans hYνInit.symm)
      (fun s t hst => (hKY s t).trans (hMK s t hst).symm) hM hMarkovY
  let readX : Pair → Chamber := observationIn x Prod.fst
  let readJ : Pair → Joint := observationIn z₀ id
  have hMXread : Measurable readX :=
    measurable_observationIn (isOpen_interiorStrictChamber R.isOpen N).measurableSet x measurable_fst
  have hMJread : Measurable readJ := measurable_observationIn
    (interlacingLiveSet_measurableSet (isClosed_equalInterlacing N) R.isOpen.isLocallyClosed
      R.isOpen.isLocallyClosed) z₀ measurable_id
  have hPhysicalν (t : ℝ≥0) : Measurable (fun f : CPath => (f t).1) :=
    measurable_fst.comp (ContinuousMap.measurable_eval t)
  have hSuppliedX := suppliedPhysicalObservation_markov_and_initial_of_identDistrib hPairLaw
    readX hMXread A.observation_measurable hPhysicalν hMarkovX _ hXInit
  have hSuppliedJ := suppliedPhysicalObservation_markov_and_initial_of_identDistrib hPairLaw
    readJ hMJread A.observation_measurable hPhysicalν hMarkovJ _ hJInit
  have hStrict : ∀ᵐ ω ∂P, ∀ t, A.upper t ω ∈ interiorStrictChamber I N := by
    have hUpperLaw : IdentDistrib (fun ω t => A.upper t ω) (fun f : CPath => fun t => (f t).1.1) P ν :=
      hPairLaw.comp (u := fun z : ℝ≥0 → Pair => fun t => (z t).1)
        (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t))
    have hStrictν : ∀ᵐ f ∂ν, ∀ t, (f t).1.1 ∈ interiorStrictChamber I N :=
      hXPhys.mono fun f hf t => (hf t) ▸ (Xν t f).property
    exact ae_forall_mem_open_of_identDistrib
      (fun t => ((A.upper_adapted t).mono (ℱ.le t)).measurable)
      (fun t => measurable_fst.comp (hPhysicalν t)) A.upper_continuous
      (Eventually.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous) hUpperLaw
      (isOpen_interiorStrictChamber R.isOpen N) hStrictν
  refine ⟨z₀,?_,hSuppliedX.2,hSuppliedJ.2,
    ⟨MX,fun t => (hMXread.comp (A.observation_measurable t)).stronglyMeasurable,hKX,hSuppliedX.1⟩,
    ⟨MJ,fun t => (hMJread.comp (A.observation_measurable t)).stronglyMeasurable,hKJ,hSuppliedJ.1⟩⟩
  filter_upwards [hStrict,A.actual_geometry] with ω hs hGeo t
  have hJLive : A.observation t ω ∈ interlacingLiveSet (equalInitialWeak N) I I :=
    ⟨InterlacingWallIndices.equalInterlaces_of_incidence _ _ (hGeo t).2.2.1 (hGeo t).2.2.2,
      (hGeo t).1,(hs t).2,(hGeo t).2.1⟩
  exact ⟨hs t,observationIn_coe_of_mem x _ _ (hs t),observationIn_coe_of_mem z₀ _ _ hJLive⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
