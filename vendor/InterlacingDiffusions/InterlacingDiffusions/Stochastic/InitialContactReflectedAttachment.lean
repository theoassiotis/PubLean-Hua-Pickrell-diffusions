module

public import InterlacingDiffusions.Stochastic.InitialContactCanonicalSDER
public import InterlacingDiffusions.Stochastic.PositiveTimeReflectedRecord

/-! From the actual canonical positive-time records to the original
reflected equation at zero under finite individual push accumulation. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1400

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LT κ]

local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Row" => (ι → ℝ)
local notation "Inc" => Row × Row × Row
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)

private def withDriver : C(V,((Pair × Row × Row) × Row)) :=
  ⟨fun p => ((p.1,p.2.1,p.2.2.1),p.2.2.2),
    (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)).prodMk
      continuous_snd.snd.snd⟩

omit [LT κ] in
private theorem measured_driver_coordinate (μ : Measure C(ℝ≥0,Row))
    (hBrown : ∀ i : ι, IsBrownianReal (fun (t : ℝ≥0) (p : C(ℝ≥0,Row)) => p t i) μ)
    (P : Measure Path) (hLaw : P.map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ)
    (i : ι) : IsBrownianReal (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) P := by
  let T (p : Path) : C(ℝ≥0,Row) := canonicalReflectedDriverVector.comp p
  have hTm : Measurable T := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedDriverVector.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  let hId : IdentDistrib T (id : C(ℝ≥0,Row) → C(ℝ≥0,Row)) P μ :=
    ⟨hTm.aemeasurable,measurable_id.aemeasurable,hLaw.trans Measure.map_id.symm⟩
  refine ⟨⟨fun A => ?_⟩,Eventually.of_forall fun p => (canonicalReflectedDriver i).continuous.comp p.continuous⟩
  let M (p : C(ℝ≥0,Row)) (t : A) := p t.val i
  have hM : Measurable M := Measurable.of_eval fun t =>
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t.val)
  exact ((hId.comp hM).symm.hasLaw ((hBrown i).hasLaw A))

omit [LT κ] in
/-- With uniform integrable bounds for the two individual pushes on
positive restart prefixes, the full trajectory attaches at the common
start. Its solution law uses the original physical coefficients, both
canonical Stieltjes regulators, and the original vector driver law. -/
theorem exists_canonicalContactSDER_of_bounded_restart_pushes
    {a b : ℝ → ℝ} {I : Set ℝ} (hIm : MeasurableSet I)
    (haCont : ContinuousOn a I) (hbCont : ContinuousOn b I)
    (lower upper : ι → C(Pair,ℝ)) (ν : Measure Tail) [IsProbabilityMeasure ν]
    (x₀ : Pair) (hx₀ : ∀ i, x₀.1 i ∈ I)
    (hPosLimit : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 x₀))
    (δ : ℕ → ℝ≥0) (hAnti : Antitone δ) (hPos : ∀ n, 0 < δ n) (hLim : Tendsto δ atTop (𝓝 0))
    (hAnchor : ∀ᵐ p ∂ν, (p ⟨δ 0,hPos 0⟩).2 = 0)
    (μ : Measure C(ℝ≥0,Row)) (hZero : ∀ᵐ p ∂μ, p 0 = 0)
    (hBrown : ∀ i : ι, IsBrownianReal (fun (t : ℝ≥0) (p : C(ℝ≥0,Row)) => p t i) μ)
    (hNoise : ∀ n,
      (ν.map (restrictCentered ⟨δ n,hPos n⟩)).map
        (fun p : Path => canonicalReflectedDriverVector.comp p) = μ.map (elapsedAdditive (δ n)))
    (hRest : ∀ n,
      let Q := ν.map (restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩)
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
      HasCanonicalContactSDER Q a b I
        (fun i => (lower i).comp canonicalReflectedPair)
        (fun i => (upper i).comp canonicalReflectedPair))
    (terminalL terminalU : ι → Tail → ℝ)
    (hTerminalL : ∀ i, Measurable (terminalL i)) (hTerminalU : ∀ i, Measurable (terminalU i))
    (K : ι → ℝ≥0∞) (hK : ∀ i, K i < ∞)
    (hBoundL : ∀ i n,
      (∫⁻ p, ENNReal.ofReal (terminalL i p - (p ⟨δ n,hPos n⟩).2.1 i) ∂ν) ≤ K i)
    (hBoundU : ∀ i n,
      (∫⁻ p, ENNReal.ofReal (terminalU i p - (p ⟨δ n,hPos n⟩).2.2.1 i) ∂ν) ≤ K i) :
    ∃ (F : Tail → Path) (hF : Measurable F),
      let P := ν.map F
      letI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
      HasCanonicalContactSDER P a b I
        (fun i => (lower i).comp canonicalReflectedPair)
        (fun i => (upper i).comp canonicalReflectedPair) ∧
      (∀ᵐ p ∂ν, F p 0 = (x₀,0) ∧ ∀ t : PositiveTime, (F p t.val).1 = (p t).1) ∧
      P.map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ ∧
      ∀ n, P.map (shiftCentered (δ n)) = ν.map (restrictCentered ⟨δ n,hPos n⟩) := by
  let readDriver (p : Tail) : C(PositiveTime,((Pair × Row × Row) × Row)) := withDriver.comp p
  have hRead : Measurable readDriver := ContinuousMap.measurable_iff_eval.mpr fun t =>
    withDriver.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  let N := ν.map readDriver
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  have hD₀ : ∀ᵐ p ∂N, (p ⟨δ 0,hPos 0⟩).2 = 0 := by
    apply (ae_map_iff hRead.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _).snd measurable_const)).2
    exact hAnchor.mono fun p hp => congrArg (fun z : Inc => z.2.2) hp
  have hTail (n : ℕ) : (N.map (restrictCentered ⟨δ n,hPos n⟩)).map additiveRecord =
      μ.map (elapsedAdditive (δ n)) := by
    let s : PositiveTime := ⟨δ n,hPos n⟩
    have hRestM := measurable_restrictCentered (E := Pair) (G := Inc) s
    have hNoiseM : Measurable (fun p : Path => canonicalReflectedDriverVector.comp p) :=
      ContinuousMap.measurable_iff_eval.mpr fun t =>
        canonicalReflectedDriverVector.continuous.measurable.comp (ContinuousMap.measurable_eval t)
    rw [Measure.map_map measurable_additiveRecord (measurable_restrictCentered s),
      Measure.map_map (measurable_additiveRecord.comp (measurable_restrictCentered s)) hRead,← hNoise n,
      Measure.map_map hNoiseM hRestM]
    congr 1
  obtain ⟨D,hDm,hDmLaw,hDZero,hDrec⟩ := exists_attach_additiveRecord_of_centered_tails δ hAnti hLim hPos
    N μ hZero hD₀ hTail
  let B : Tail → C(ℝ≥0,Row) := D ∘ readDriver
  have hBm : Measurable B := hDm.comp hRead
  have hBLaw : ν.map B = μ := by rw [← hDmLaw,Measure.map_map hDm hRead]
  have hB : ∀ᵐ p ∂ν, B p 0 = 0 ∧ ∀ t : PositiveTime, (p t).2.2.2 = B p t.val - B p (δ 0) :=
    (ae_of_ae_map hRead.aemeasurable hDrec).mono fun p hp => ⟨hDZero _,hp⟩
  have hP (n : ℕ) (i : ι) : ∀ᵐ (p : Tail) ∂ν,
      Monotone (fun t => (restrictCentered ⟨δ n,hPos n⟩ p t).2.1 i) ∧
      Monotone (fun t => (restrictCentered ⟨δ n,hPos n⟩ p t).2.2.1 i) := by
    obtain ⟨_,_,_,_,_,_,hL,hU⟩ := hRest n i
    exact (ae_of_ae_map (measurable_restrictCentered ⟨δ n,hPos n⟩).aemeasurable hL).and
      (ae_of_ae_map (measurable_restrictCentered ⟨δ n,hPos n⟩).aemeasurable hU) |>.mono
      fun _ hp => ⟨hp.1.1,hp.2.1⟩
  have hMono : ∀ᵐ p ∂ν, ∀ i, Monotone (fun t : PositiveTime => (p t).2.1 i) ∧
      Monotone (fun t : PositiveTime => (p t).2.2.1 i) := by
    filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hP n)] with p hp i
    have hPair (s t : PositiveTime) (hst : s ≤ t) :
        (p s).2.1 i ≤ (p t).2.1 i ∧ (p s).2.2.1 i ≤ (p t).2.2.1 i := by
      obtain ⟨n,hn⟩ := (hLim.eventually (Iio_mem_nhds s.property)).exists
      let d : PositiveTime := ⟨δ n,hPos n⟩
      have hTime (r : PositiveTime) (hr : δ n ≤ r.val) :
          (⟨δ n+(r.val-δ n),(hPos n).trans_le le_self_add⟩ : PositiveTime) = r :=
        Subtype.ext (add_tsub_cancel_of_le hr)
      have hst' : s.val ≤ t.val := hst
      have hLe : s.val-δ n ≤ t.val-δ n := tsub_le_tsub_right hst' _
      have hL := (hp n i).1 hLe
      have hU := (hp n i).2 hLe
      change (restrictCentered d p (s.val-δ n)).2.1 i ≤ (restrictCentered d p (t.val-δ n)).2.1 i at hL
      change (restrictCentered d p (s.val-δ n)).2.2.1 i ≤ (restrictCentered d p (t.val-δ n)).2.2.1 i at hU
      simp only [restrictCentered,recenter_apply,restrict_apply,add_zero,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,
        d,hTime s hn.le,hTime t (hn.le.trans hst')] at hL hU
      exact ⟨by linarith,by linarith⟩
    exact ⟨fun _ _ h => (hPair _ _ h).1,fun _ _ h => (hPair _ _ h).2⟩
  obtain ⟨F,hF,hAttach,hFRest,hFDriver⟩ := exists_attach_reflected_record_of_bounded_pushes ν x₀ hPosLimit
    δ hAnti hPos hLim terminalL terminalU hTerminalL hTerminalU hMono K hK hBoundL hBoundU B hBm hB
  let P := ν.map F
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hInit : ∀ᵐ p ∂ν, F p 0 = (x₀,0) := hAttach.mono fun p hp => Prod.ext hp.1 hp.2.1
  have hInitSet : IsClosed {p : Path | p 0 = (x₀,0)} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  have hIniP : ∀ᵐ p ∂P, p 0 = (x₀,0) :=
    (ae_map_iff hF.aemeasurable hInitSet.measurableSet).2 hInit
  have hDriverLaw : P.map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ := by
    have hMeas : Measurable (fun p : Path => canonicalReflectedDriverVector.comp p) :=
      ContinuousMap.measurable_iff_eval.mpr fun t =>
        canonicalReflectedDriverVector.continuous.measurable.comp (ContinuousMap.measurable_eval t)
    rw [Measure.map_map hMeas hF,← hBLaw]
    apply Measure.map_congr
    exact Eventually.of_forall fun p => ContinuousMap.ext fun t => hFDriver p t
  have hRP (n : ℕ) :
      let Q := P.map (shiftCentered (δ n))
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_shiftCentered (E := Pair) (G := Inc) (δ n)).aemeasurable).2 inferInstance
      HasCanonicalContactSDER Q a b I
        (fun i => (lower i).comp canonicalReflectedPair)
        (fun i => (upper i).comp canonicalReflectedPair) := by
    simp only [P,hFRest]
    exact hRest n
  refine ⟨F,hF,hasCanonicalContactSDER_of_centered_restarts hIm haCont hbCont
    lower upper P x₀ hx₀ hIniP δ hAnti hLim
    (fun i => measured_driver_coordinate μ hBrown P hDriverLaw i) hRP,?_,hDriverLaw,hFRest⟩
  exact hAttach.mono fun p hp => ⟨Prod.ext hp.1 hp.2.1,hp.2.2.2.1⟩

/-- Attach the full original moving-wall SDER at the common start. -/
theorem exists_canonicalReflectedSDER_of_bounded_restart_pushes
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) (ν : Measure Tail) [IsProbabilityMeasure ν]
    (x₀ : Pair) (hx₀ : ∀ i, x₀.1 i ∈ I)
    (hPosLimit : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 x₀))
    (δ : ℕ → ℝ≥0) (hAnti : Antitone δ) (hPos : ∀ n, 0 < δ n) (hLim : Tendsto δ atTop (𝓝 0))
    (hAnchor : ∀ᵐ p ∂ν, (p ⟨δ 0,hPos 0⟩).2 = 0)
    (μ : Measure C(ℝ≥0,Row)) (hZero : ∀ᵐ p ∂μ, p 0 = 0)
    (hBrown : ∀ i : ι, IsBrownianReal (fun (t : ℝ≥0) (p : C(ℝ≥0,Row)) => p t i) μ)
    (hNoise : ∀ n,
      (ν.map (restrictCentered ⟨δ n,hPos n⟩)).map
        (fun p : Path => canonicalReflectedDriverVector.comp p) = μ.map (elapsedAdditive (δ n)))
    (hRest : ∀ n,
      let Q := ν.map (restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩)
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
      HasCanonicalReflectedSDER Q a b I w)
    (terminalL terminalU : ι → Tail → ℝ)
    (hTerminalL : ∀ i, Measurable (terminalL i)) (hTerminalU : ∀ i, Measurable (terminalU i))
    (K : ι → ℝ≥0∞) (hK : ∀ i, K i < ∞)
    (hBoundL : ∀ i n,
      (∫⁻ p, ENNReal.ofReal (terminalL i p - (p ⟨δ n,hPos n⟩).2.1 i) ∂ν) ≤ K i)
    (hBoundU : ∀ i n,
      (∫⁻ p, ENNReal.ofReal (terminalU i p - (p ⟨δ n,hPos n⟩).2.2.1 i) ∂ν) ≤ K i) :
    ∃ (F : Tail → Path) (hF : Measurable F),
      let P := ν.map F
      letI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
      HasCanonicalReflectedSDER P a b I w ∧
      (∀ᵐ p ∂ν, F p 0 = (x₀,0) ∧ ∀ t : PositiveTime, (F p t.val).1 = (p t).1) ∧
      P.map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ ∧
      ∀ n, P.map (shiftCentered (δ n)) = ν.map (restrictCentered ⟨δ n,hPos n⟩) := by
  let lower (i : ι) := interlacingContactGap (w.lower i) i
  let upper (i : ι) := interlacingContactGap (w.upper i) i
  have hRest' (n : ℕ) :
      let Q := ν.map (restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩)
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
      HasCanonicalContactSDER Q a b I
        (fun i => (lower i).comp canonicalReflectedPair)
        (fun i => (upper i).comp canonicalReflectedPair) := by
    let T := restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩
    let : IsProbabilityMeasure (ν.map T) := (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
    exact (hasCanonicalContactSDER_interlacing_iff w (ν.map T)).mpr (hRest n)
  obtain ⟨F,hF,hContact,hInit,hDriver,hTail⟩ := exists_canonicalContactSDER_of_bounded_restart_pushes
    R.isOpen.measurableSet R.diffusion.continuousOn R.drift lower upper ν
    x₀ hx₀ hPosLimit δ hAnti hPos hLim hAnchor μ hZero hBrown hNoise hRest'
    terminalL terminalU hTerminalL hTerminalU K hK hBoundL hBoundU
  let P := ν.map F
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  exact ⟨F,hF,(hasCanonicalContactSDER_interlacing_iff w P).mp hContact,hInit,hDriver,hTail⟩

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
