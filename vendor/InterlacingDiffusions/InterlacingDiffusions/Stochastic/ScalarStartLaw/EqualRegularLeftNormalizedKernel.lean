module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftWeightedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftLowerProjectionStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperSemigroup
public import InterlacingDiffusions.Kernel.OneWallRegularNormalizedCarrier
public import InterlacingDiffusions.Kernel.IndependentTilt
public import InterlacingDiffusions.Kernel.LiveYProjection
public import InterlacingDiffusions.Kernel.ProjectedDoob

/-! The actual lower projection and normalized intertwining on interior
observation carriers of the absorbing-left equal-size SDER. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "P₀" => (fun (t x z : ℝ) => p t.toNNReal x z)
local notation "D₀" => (fun (t x z : ℝ) => pd t.toNNReal u v x z)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "rank" => (fun i j : Fin (n+1) => if i.val < j.val then (1 : ℝ) else 0)
local notation "M" => closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat

local notation "V" => (Fin (n+1) → ℝ)
local notation "Pair" => V × V
local notation "q" => absorbingLeftEqualBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

local notation "weakₙ" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weakₙ I I
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "hw" => isClosed_equalInterlacing (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "ν" => terminalInterlacingVolume weakₙ I

local notation "Q" => actualAbsorbingLeftEqualInteriorKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "K" => actualFellerKMKernel (n := n+1) X R hNull hc hk
local notation "Λ₀" => physicalWeightedFibreKernel R.isOpen hw speed
local notation "Π" => liveYProjectionKernel weakₙ I I
local notation "hkd" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "Kw" => Y.actualOneWallUpperKernel (m := n+1) G R' D' hNull hc hkd L hbd hρ hNoise u v
local notation "Ky" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)

include D hd q₀ huv hEnd in
/-- The interior block kernel in the same sum coordinates as the checked
source SDER law. -/
theorem map_sum_actualAbsorbingLeftEqualInteriorKernel_pos
    {t : ℝ≥0} (ht : 0 < t) (z : Live) :
    Measure.map (fun w : Live => Sum.elim w.val.1 w.val.2) (Q t z) =
      (volume.restrict (rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I)).withDensity
        (fun w => ENNReal.ofReal (q (t:ℝ) (Sum.elim z.val.1 z.val.2) w)) := by
  let r := equalFlowRankEquiv (n+1)
  let O := rankedInteriorTerminal r I
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm
  have he (z : Pair) : e z = Sum.elim z.1 z.2 := rfl
  have hMeas := e.measurable
  have hPres : MeasurePreserving e (volume : Measure Pair) volume := by
    change MeasurePreserving e ((volume : Measure V).prod (volume : Measure V)) volume
    simpa only [volume_pi] using
      (measurePreserving_sumPiEquivProdPi (fun _ : ι => (volume : Measure ℝ))).symm
  have hν : (volume : Measure Pair).restrict (e ⁻¹' O) = ν :=
    volume_restrict_strictRanked_eq_terminalInterlacing r I weakₙ
      mem_weakChamber_iff_rankedTerminalEqual (fun _ hz => monotone_equalInterlaces_Y hz)
  have hRef : Measure.map e ν = volume.restrict O := by
    rw [← hν,← e.restrict_map,hPres.map_eq]
  let dS (w : ι → ℝ) := ENNReal.ofReal (q (t:ℝ) (Sum.elim z.val.1 z.val.2) w)
  have hO : IsOpen O := isOpen_rankedInteriorTerminal r R.isOpen
  have hz (i : ι) : Sum.elim z.val.1 z.val.2 i ∈ insert wall I := by
    cases i with
    | inl i => exact mem_insert_of_mem _ (z.property.2.2.1 i)
    | inr i => exact mem_insert_of_mem _ (z.property.2.2.2 i)
  have hCont : ContinuousOn (fun w => q (t:ℝ) (Sum.elim z.val.1 z.val.2) w) O :=
    (absorbingLeftEqualBlockDensity_continuousOn_terminal X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (NNReal.coe_pos.mpr ht) (Sum.elim z.val.1 z.val.2) hz).mono
      (fun w hw' => mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates r hw'))
  have hm : Measurable (O.indicator dS) := by
    classical
    have h := hCont.measurable_piecewise (show Continuous (fun _ : ι → ℝ => (0:ℝ)) from continuous_const).continuousOn hO.measurableSet
    convert ENNReal.measurable_ofReal.comp h using 1
    funext w
    by_cases hw' : w ∈ O <;> simp [hw',dS]
  have hop : ∀ᵐ w ∂ν, e w ∈ O := by
    rw [← hν]
    exact ae_restrict_mem (hMeas hO.measurableSet)
  have hD : (fun w => ENNReal.ofReal (pairedAbsorbingLeftDensity
      X Y G R R' D' hNull hc hk L hbd hρ hNoise u v t z.val w)) =ᵐ[ν]
      (O.indicator dS ∘ e) := by
    filter_upwards [hop] with w hw'
    rw [Function.comp_apply,indicator_of_mem hw',he]
    rfl
  change Measure.map (e ∘ (Subtype.val : Live → Pair)) (Q t z) = _
  rw [← Measure.map_map hMeas measurable_subtype_coe,
    map_actualAbsorbingLeftEqualInteriorKernel_pos X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht z,
    withDensity_congr_ae hD,map_withDensity_observable _ _ _ hMeas hm,hRef]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hO.measurableSet] with w hw'
  exact indicator_of_mem hw' dS

include D hd q₀ huv in
set_option maxHeartbeats 3000000 in
/-- The exact lower projection on the interior carrier, with the lower
one-wall endpoint reflecting up to collision or genuine absorption. -/
theorem actualAbsorbingLeftEqualInteriorKernel_project_y
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) (t : ℝ≥0) :
    Π ∘ₖ Q t = Ky t ∘ₖ Π := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [actualAbsorbingLeftEqualInteriorKernel_zero,
      OneWallLifetimeKernelFamily.actualOneWallUpperKernel_zero,
      regularInteriorUpperKernel,kernelOnEmbeddedCarrier_id,Kernel.comp_id,Kernel.id_comp]
  apply liveYProjectionKernel_comp_eq_of_ambient_map R.isOpen
  intro z
  let x := z.val.1
  let y := z.val.2
  let P' := constructedBrownianDriverMeasure ι
  let ℱ' := constructedBrownianDriverFiltration ι
  let B' := constructedBrownianDriver ι
  let : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability ι
  let : P'.IsComplete := constructedBrownianDriverMeasure_complete ι
  obtain ⟨hB',hBa',hind',hCross,hJoint,hNull'⟩ := constructedBrownianDrivers_contract ι
  have hPaths := constructedBrownianDrivers_iIndepFun_paths ι
  have hPathsY := hPaths.precomp Sum.inr_injective
  have hSum : Sum.elim (fun i => B' (.inl i)) (fun j => B' (.inr j)) = B' := by
    funext i
    cases i <;> rfl
  have hInd (i j : Fin (n+1)) :
      IndepFun (fun ω t => B' (.inl i) t ω) (fun ω t => B' (.inr j) t ω) P' :=
    hPaths.indepFun (show (Sum.inl i : ι) ≠ Sum.inr j from Sum.inl_ne_inr)
  have hVec (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω i => B' (.inr i) t ω-B' (.inr i) s ω) inferInstance) (ℱ' s) P' := by
    let dB (ω : ConstructedBrownianDriverSpace ι) (i : ι) := B' i t ω-B' i s ω
    let pr (a : ι → ℝ) (i : Fin (n+1)) := a (.inr i)
    have hpr : Measurable pr := Measurable.of_eval fun i => measurable_pi_apply (Sum.inr i : ι)
    let mInc := MeasurableSpace.comap dB inferInstance
    have hdB : Measurable[mInc] dB := Measurable.of_comap_le le_rfl
    exact indep_of_indep_of_le_left
      (constructedBrownianDrivers_vector_increment_indep ι s t hst) (hpr.comp hdB).comap_le
  have hx := z.property.2.2.1
  have hy := z.property.2.2.2
  have hyRank := z.property.2.1
  obtain ⟨C,A,hLaw⟩ := exists_absorbingLeft_equal_sder_with_sourceBlock
    (P := P') (ℱ' := ℱ') (YB := fun i => B' (.inr i)) (hYB := fun i => hB' (.inr i))
    (hYBa := fun i => hBa' (.inr i)) (hindY := fun i => hind' (.inr i))
    (XB := fun i => B' (.inl i)) (hXB := fun i => hB' (.inl i))
    (hXBa := fun i => hBa' (.inl i)) (hindX := fun i => hind' (.inl i))
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb
    (fun N _ hn => hNull' N hn) hPathsY
    (by simpa only [hSum] using hCross) (by simpa only [hSum] using hJoint)
    hInd (fun i => mem_insert_of_mem wall (hx i)) (fun i => mem_insert_of_mem wall (hy i)) hyRank z.property.1
  have hBlock := map_sum_actualAbsorbingLeftEqualInteriorKernel_pos X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv (Or.inl hSigma) ht z
  rw [← (hLaw t ht).2] at hBlock
  have hLower := A.map_killedLaw_lower_eq_actualOneWallKernel (C := C)
    Y G R R' D' hd L hbd hρ hNoise hNull' hNull hPathsY hVec hc hk q₀ u v huv hSigma
    (fun i => mem_insert_of_mem wall (hy i)) hyRank ht
  let h (w : ι → ℝ) (i : Fin (n+1)) := w (.inr i)
  have hm : Measurable h := Measurable.of_eval fun i => measurable_pi_apply (Sum.inr i : ι)
  have hSumM : Measurable (fun w : Live => Sum.elim w.val.1 w.val.2) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm.measurable.comp measurable_subtype_coe
  rw [← hBlock,Measure.map_map hm hSumM] at hLower
  let y₀ := liveYProjection z
  let y₁ := regularInteriorUpperInclusion (wall := wall) y₀
  have hN : scalarFellerUpperN a d I c (1/(a c*k)) q₀ = ⊤ := by
    rw [(R'.fellerTests_eq_of_eqOn_drift hd hc q₀.property).2.2.2,
      R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property,hSigma]
  have hRow := Y.map_actualOneWallUpperKernel_pos G R' D' hNull hc hkd
    L hbd hρ hNoise u v q₀ huv (Or.inr hN) ht y₁
  have hSupp := ae_regularInteriorUpperInclusion_of_density R.isOpen (Kw t) y₁ _ hRow
  have hMap := map_kernelOnEmbeddedCarrier (measurableEmbedding_regularInteriorUpperInclusion
    (wall := wall) R.isOpen) (Kw t) y₀ hSupp
  have hEq := congrArg (Measure.map (Subtype.val : interiorStrictChamber (insert wall I) (n+1) → V)) hMap
  rw [Measure.map_map measurable_subtype_coe
    (measurableEmbedding_regularInteriorUpperInclusion (wall := wall) R.isOpen).measurable] at hEq
  exact hLower.trans hEq.symm


/-- The actual positive-finite upper normalizer used for the absorbing-left
equal convention, defined by the source speed-weighted fibre integral. -/
def actualAbsorbingLeftEqualNormalizer (h : Upper → ℝ≥0∞) : Upper → ℝ≥0∞ :=
  kernelNormalizer Λ₀ (h ∘ liveYProjection)

local notation "H" => actualAbsorbingLeftEqualNormalizer (n := n) (c := c) (k := k) R

include R hc in
/-- The actual upper normalizer is literally the source initial-fibre
integral of the lower weight times the dual-speed product. -/
theorem actualAbsorbingLeftEqualNormalizer_eq_lintegral
    (h : Upper → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : V → ℝ≥0∞, Measurable hbar ∧ (∀ y : Upper, hbar y.val = h y) ∧
      ∀ x : Upper, H h x =
        ∫⁻ y in equalInitialFibre I x.val, (∏ i, speed (y i)) * hbar y := by
  let e : MeasurableEmbedding (Subtype.val : Upper → V) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  obtain ⟨hbar,hbarM,hbarH⟩ := e.exists_measurable_extend hh (fun _ => ⟨0⟩)
  refine ⟨hbar,hbarM,fun y => congrFun hbarH y,?_⟩
  intro x
  let μ : Measure V := volume.restrict (physicalLiveYFibre (weak := weakₙ) x)
  let lift : V → Pair := Prod.mk x.val
  have hLift : Measurable lift := measurable_const.prodMk measurable_id
  have hwM := measurable_actualPhysicalDualSpeed R hc k
  have hwY : Measurable (fun y : V => ∏ i, speed (y i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hwM.comp (measurable_pi_apply i))
  have hg (z : Live) : h (liveYProjection z) = hbar z.val.2 :=
    (congrFun hbarH (liveYProjection z)).symm
  calc
    H h x = ∫⁻ z : Live, hbar z.val.2 ∂Λ₀ x := by
      unfold actualAbsorbingLeftEqualNormalizer kernelNormalizer
      change (∫⁻ z : Live, h (liveYProjection z) ∂Λ₀ x) = _
      exact lintegral_congr hg
    _ = ∫⁻ z : Pair, hbar z.2 ∂Measure.map Subtype.val (Λ₀ x) :=
      (lintegral_map (hbarM.comp measurable_snd) measurable_subtype_coe).symm
    _ = ∫⁻ y, hbar y ∂μ.withDensity (fun y => ∏ i, speed (y i)) := by
      rw [map_physicalWeightedFibreKernel R.isOpen hw hwM
        (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)) x]
      change (∫⁻ z : Pair, hbar z.2 ∂Measure.map lift
        (μ.withDensity (fun y => ∏ i, speed (y i)))) = _
      have hm : Measurable (fun z : Pair => hbar z.2) := hbarM.comp measurable_snd
      exact lintegral_map hm hLift
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hwY hbarM]
      change (∫⁻ y in physicalLiveYFibre (weak := weakₙ) x,
        (∏ i, speed (y i)) * hbar y) = _
      rw [restrict_physicalLiveYFibre_equal_eq x]

/-- The source speed-weighted fibre normalized by its actual upper
integral on the interior observation carrier. -/
def actualAbsorbingLeftEqualNormalizedLink (h : Upper → ℝ≥0∞) : Kernel Upper Live :=
  let _ : IsSFiniteKernel Λ₀ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  normalizedLink Λ₀ (h ∘ liveYProjection)

local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := n) (c := c) (k := k) R

/-- The upper killed Karlin–McGregor kernel tilted by the actual
speed-weighted initial-fibre integral. -/
def actualAbsorbingLeftEqualUpperDoobKernel (rate : ℝ) (h : Upper → ℝ≥0∞)
    (t : ℝ≥0) : Kernel Upper Upper :=
  let _ : IsFiniteKernel (K t) := actualFellerKMKernel_isFinite X R hNull hc hk t
  hTransform (K t) (fellerDoobEigenvalue rate t) (H h)

local notation "Kh" => actualAbsorbingLeftEqualUpperDoobKernel (n := n) X R hNull hc hk

/-- The actual joint interior source kernel tilted by the lower weight. -/
def actualAbsorbingLeftEqualJointDoobKernel (rate : ℝ) (h : Upper → ℝ≥0∞)
    (t : ℝ≥0) : Kernel Live Live :=
  let _ : IsSFiniteKernel (Q t) := actualAbsorbingLeftEqualInteriorKernel_isSFinite
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v t
  hTransform (Q t) (fellerDoobEigenvalue rate t) (h ∘ liveYProjection)

local notation "Qh" => actualAbsorbingLeftEqualJointDoobKernel (n := n) X Y G R R' D'
  hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv in
/-- Equation (27) for the absorbing-left equal-size block. Both the
actual all-time lower killed eigenrelation and the finite-positive
source initial fibre integral remain explicit assumptions. -/
theorem actualAbsorbingLeftEqualNormalizedIntertwining
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    IsMarkovKernel (Λ h) ∧ IsMarkovKernel (Kh rate h t) ∧ IsMarkovKernel (Qh rate h t) ∧
      Λ h ∘ₖ Kh rate h t = Qh rate h t ∘ₖ Λ h := by
  let _ : IsFiniteKernel (K t) := actualFellerKMKernel_isFinite X R hNull hc hk t
  let _ : IsSFiniteKernel (Q t) := actualAbsorbingLeftEqualInteriorKernel_isSFinite
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v t
  let _ : IsSFiniteKernel Λ₀ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  have hProj := actualAbsorbingLeftEqualInteriorKernel_project_y (n := n) X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb t
  exact normalizedLink_hTransform (K t) (Q t) Λ₀
    (hh.comp measurable_liveYProjection) (fun z => hhPosFin (liveYProjection z)) hH
    (fellerDoobEigenvalue_pos_finite rate t)
    (eigen_comp_projection measurable_liveYProjection (Q t) (Ky t) hProj hh (hEigen t))
    (actualAbsorbingLeftEqualWeightedKernel_intertwining X Y G R R' D D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb t)

include D hd q₀ huv in
/-- Equation (26), the speed-weighted lower projection of the source
joint intertwining, on the interior observation carriers. -/
theorem actualAbsorbingLeftEqualWeightedY_intertwining
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) (t : ℝ≥0) :
    (Π ∘ₖ Λ₀) ∘ₖ K t = Ky t ∘ₖ (Π ∘ₖ Λ₀) := by
  have hLink := actualAbsorbingLeftEqualWeightedKernel_intertwining (n := n) X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb t
  have hProj := actualAbsorbingLeftEqualInteriorKernel_project_y (n := n) X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb t
  calc
    _ = Π ∘ₖ (Λ₀ ∘ₖ K t) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Q t) ∘ₖ Λ₀ := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

include D hd q₀ huv in
/-- The literal source fibre integral inherits the all-time upper
killed eigenrelation before its separate finite-positive assumption. -/
theorem actualAbsorbingLeftEqualNormalizer_eigen
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (t : ℝ≥0) (x : Upper) :
    ∫⁻ x', H h x' ∂K t x = fellerDoobEigenvalue rate t * H h x := by
  have hProj := actualAbsorbingLeftEqualInteriorKernel_project_y (n := n) X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb t
  exact kernelNormalizer_eigen_of_intertwining (K t) (Q t) Λ₀
    (hh.comp measurable_liveYProjection) _ (eigen_comp_projection
      measurable_liveYProjection (Q t) (Ky t) hProj hh (hEigen t))
    (actualAbsorbingLeftEqualWeightedKernel_intertwining X Y G R R' D D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb t) x

include hd q₀ huv in
/-- The actual killed reflecting-dual observation kernel has a uniform
bound of one on row masses. -/
theorem actualAbsorbingLeftEqualLowerKernel_isFinite
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤) (t : ℝ≥0) :
    IsFiniteKernel (Ky t) := by
  have hN : scalarFellerUpperN a d I c (1/(a c*k)) q₀ = ⊤ := by
    rw [(R'.fellerTests_eq_of_eqOn_drift hd hc q₀.property).2.2.2,
      R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property,hSigma]
  have hFin : IsFiniteKernel (Kw t) := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [Y.actualOneWallUpperKernel_zero G R' D' hNull hc hkd L hbd hρ hNoise u v]
      infer_instance
    refine ⟨⟨1,ENNReal.one_lt_top,?_⟩⟩
    intro x
    exact (Y.actualOneWallUpperKernel_properties (n := n) G R' D' hNull hc hkd
      L hbd hρ hNoise u v q₀ huv (Or.inr hN) ht x).2
  exact regularInteriorUpperKernel_isFinite R.isOpen (Kw t)

include hd q₀ huv in
/-- The reflecting-dual killed kernel tilted by its actual lower
eigenfunction on the interior observation carrier. -/
def actualAbsorbingLeftEqualLowerDoobKernel
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (rate : ℝ) (h : Upper → ℝ≥0∞) (t : ℝ≥0) : Kernel Upper Upper :=
  let _ := actualAbsorbingLeftEqualLowerKernel_isFinite (n := n) Y G R R' D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma t
  hTransform (Ky t) (fellerDoobEigenvalue rate t) h

local notation "Kyh" => actualAbsorbingLeftEqualLowerDoobKernel (n := n) Y G R R' D' hd hNull
  hc hk L hbd hρ hNoise q₀ u v huv

include D hd q₀ huv in
/-- Projecting the joint tilt gives precisely the actual lower Doob
kernel, using the same lower eigenfunction on both sides. -/
theorem actualAbsorbingLeftEqualLowerDoob_projection
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y) (t : ℝ≥0) :
    IsMarkovKernel (Qh rate h t) ∧ IsMarkovKernel (Kyh hSigma rate h t) ∧
      Π ∘ₖ Qh rate h t = Kyh hSigma rate h t ∘ₖ Π := by
  let _ : IsSFiniteKernel (Q t) := actualAbsorbingLeftEqualInteriorKernel_isSFinite
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v t
  let _ := actualAbsorbingLeftEqualLowerKernel_isFinite (n := n) Y G R R' D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma t
  exact projected_hTransform measurable_liveYProjection (Q t) (Ky t)
    (actualAbsorbingLeftEqualInteriorKernel_project_y X Y G R R' D D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb t)
    hh hhPosFin (fellerDoobEigenvalue_pos_finite rate t) (hEigen t)

include D hd q₀ huv in
/-- The normalized lower link intertwines the actual upper and lower
Doob transition operators. -/
theorem actualAbsorbingLeftEqualNormalizedY_intertwining
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    (Π ∘ₖ Λ h) ∘ₖ Kh rate h t = Kyh hSigma rate h t ∘ₖ (Π ∘ₖ Λ h) := by
  have hLink := (actualAbsorbingLeftEqualNormalizedIntertwining X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb rate h hh hhPosFin hEigen hH t).2.2.2
  have hProj := (actualAbsorbingLeftEqualLowerDoob_projection X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb rate h hh hhPosFin hEigen t).2.2
  calc
    _ = Π ∘ₖ (Λ h ∘ₖ Kh rate h t) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Qh rate h t) ∘ₖ Λ h := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

include D hd q₀ huv in
/-- The upper Doob operators form a Markov semigroup with the literal
source normalizer and its inherited all-time eigenrelation. -/
theorem actualAbsorbingLeftEqualUpperDoob_semigroup
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) :
    Kh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Kh rate h t)) ∧
      ∀ s t, Kh rate h (s+t) = Kh rate h t ∘ₖ Kh rate h s := by
  let _ : IsSFiniteKernel Λ₀ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  exact actualFellerKMDoobKernel_semigroup X R hNull hc hk (fellerDoobEigenvalue rate)
    (H h) (measurable_kernelNormalizer Λ₀ (hh.comp measurable_liveYProjection)) hH
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate)
    (actualAbsorbingLeftEqualNormalizer_eigen X Y G R R' D D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb rate h hh hEigen)

include hd q₀ huv in
/-- The reflecting-dual killed kernel restricts to a semigroup on
strictly interior deterministic-time observations. -/
theorem actualAbsorbingLeftEqualLowerKernel_semigroup
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤) :
    Ky 0 = Kernel.id ∧ ∀ s t, Ky (s+t) = Ky t ∘ₖ Ky s := by
  let emb := measurableEmbedding_regularInteriorUpperInclusion (wall := wall) (m := n+1) R.isOpen
  have hN : scalarFellerUpperN a d I c (1/(a c*k)) q₀ = ⊤ := by
    rw [(R'.fellerTests_eq_of_eqOn_drift hd hc q₀.property).2.2.2,
      R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property,hSigma]
  have hZero := Y.actualOneWallUpperKernel_zero (m := n+1) G R' D' hNull hc hkd L hbd hρ hNoise u v
  have hSupp (t : ℝ≥0) (x : Upper) :
      ∀ᵐ y ∂Kw t (regularInteriorUpperInclusion x),
        y ∈ range (regularInteriorUpperInclusion (I := I) (wall := wall) (m := n+1)) := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hZero,Kernel.id_apply]
      exact (ae_dirac_iff emb.measurableSet_range).mpr (mem_range_self x)
    exact ae_regularInteriorUpperInclusion_of_density R.isOpen (Kw t) _ _
      (Y.map_actualOneWallUpperKernel_pos G R' D' hNull hc hkd L hbd hρ hNoise u v
        q₀ huv (Or.inr hN) ht (regularInteriorUpperInclusion x))
  constructor
  · change kernelOnEmbeddedCarrier emb (Kw 0) = Kernel.id
    rw [hZero]
    exact kernelOnEmbeddedCarrier_id emb
  intro s t
  change kernelOnEmbeddedCarrier emb (Kw (s+t)) =
    kernelOnEmbeddedCarrier emb (Kw t) ∘ₖ kernelOnEmbeddedCarrier emb (Kw s)
  have hAdd := Y.actualOneWallUpperKernel_add (n := n) G R' D' hNull hc hkd L hbd hρ hNoise
    u v q₀ huv (Or.inr hN) s t
  rw [hAdd]
  apply kernelOnEmbeddedCarrier_comp emb _ _ (hSupp s) (hSupp t)
  simpa only [← hAdd] using hSupp (s+t)

include hd q₀ huv in
/-- The lower Doob operators are a Markov semigroup for the given
finite-positive all-time killed eigenfunction. -/
theorem actualAbsorbingLeftEqualLowerDoob_semigroup
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y) :
    Kyh hSigma rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Kyh hSigma rate h t)) ∧
      ∀ s t, Kyh hSigma rate h (s+t) = Kyh hSigma rate h t ∘ₖ Kyh hSigma rate h s := by
  let _ (t : ℝ≥0) : IsFiniteKernel (Ky t) := actualAbsorbingLeftEqualLowerKernel_isFinite (n := n)
    Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma t
  obtain ⟨hZero,hAdd⟩ := actualAbsorbingLeftEqualLowerKernel_semigroup (n := n) Y G R R' D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma
  exact hTransform_semigroup Ky (fellerDoobEigenvalue rate) hh hhPosFin
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hZero hAdd hEigen

end InterlacingDiffusions.Stochastic.ScalarStartLaw
