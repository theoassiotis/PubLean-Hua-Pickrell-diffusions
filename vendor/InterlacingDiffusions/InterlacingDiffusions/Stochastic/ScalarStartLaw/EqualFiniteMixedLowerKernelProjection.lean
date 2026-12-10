module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedWeightedKernel
public import InterlacingDiffusions.Kernel.LiveYProjection
public import InterlacingDiffusions.Kernel.IndependentTilt
public import InterlacingDiffusions.Kernel.HTransform

/-! The actual finite mixed lower projection on the interior live carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "κ" => X.realTimeKernel hNull R Dᵤ L hb hρ hNoise
local notation "ss" => scalarScaleDensity a b mid 1

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "V" => (Fin (n+1) → ℝ)
local notation "Pair" => V × V
local notation "q" => finiteMixedEqualBlockDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "weakₙ" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weakₙ I I
local notation "hw" => isClosed_equalInterlacing (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b mid 1
local notation "ν" => terminalInterlacingVolume weakₙ I

local notation "Q" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Π" => liveYProjectionKernel weakₙ I I
local notation "Ky" => actualFiniteMixedUpperInteriorKernel Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise (m := n+1)

/-- The interior block kernel in the same sum coordinates as the checked
source SDER law. -/
theorem map_sum_actualFiniteMixedEqualInteriorKernel_pos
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
  have hz (i : ι) : Sum.elim z.val.1 z.val.2 i ∈ J := by
    cases i with
    | inl i => exact Ioo_subset_Icc_self (z.property.2.2.1 i)
    | inr i => exact Ioo_subset_Icc_self (z.property.2.2.2 i)
  have hCont : ContinuousOn (fun w => q (t:ℝ) (Sum.elim z.val.1 z.val.2) w) O :=
    (finiteMixedEqualBlockDensity_continuousOn_terminal X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (NNReal.coe_pos.mpr ht) (Sum.elim z.val.1 z.val.2) hz).mono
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
  have hD : (fun w => ENNReal.ofReal (pairedFiniteMixedEqualDensity
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t z.val w)) =ᵐ[ν]
      (O.indicator dS ∘ e) := by
    filter_upwards [hop] with w hw'
    rw [Function.comp_apply,indicator_of_mem hw',he]
    rfl
  change Measure.map (e ∘ (Subtype.val : Live → Pair)) (Q t z) = _
  rw [← Measure.map_map hMeas measurable_subtype_coe,
    map_actualFiniteMixedEqualInteriorKernel_pos X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht z,
    withDensity_congr_ae hD,map_withDensity_observable _ _ _ hMeas hm,hRef]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hO.measurableSet] with w hw'
  exact indicator_of_mem hw' dS

include F in
set_option maxHeartbeats 3000000 in
/-- The exact lower projection on the interior carrier, with the lower
one-wall endpoint reflecting up to collision or genuine absorption. -/
theorem actualFiniteMixedEqualInteriorKernel_project_y
    (t : ℝ≥0) :
    Π ∘ₖ Q t = Ky t ∘ₖ Π := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [actualFiniteMixedEqualInteriorKernel_zero,actualFiniteMixedUpperInteriorKernel_zero,
      Kernel.comp_id,Kernel.id_comp]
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
  obtain ⟨C,_,_,_,hLaw⟩ := F.exists_finiteMixed_equal_sder_with_sourceBlock
    (P := P') (ℱ' := ℱ') (YB := fun i => B' (.inr i)) (hYB := fun i => hB' (.inr i))
    (hYBa := fun i => hBa' (.inr i)) (hindY := fun i => hind' (.inr i))
    (XB := fun i => B' (.inl i)) (hXB := fun i => hB' (.inl i))
    (hXBa := fun i => hBa' (.inl i)) (hindX := fun i => hind' (.inl i))
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    (fun N _ hn => hNull' N hn) hPathsY
    (by simpa only [hSum] using hCross) (by simpa only [hSum] using hJoint)
    hInd (fun i => Ioo_subset_Icc_self (hx i)) (fun i => Ioo_subset_Ico_self (hy i)) hyRank z.property.1
  have hBlock := map_sum_actualFiniteMixedEqualInteriorKernel_pos
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht z
  rw [← (hLaw t ht).2] at hBlock
  have hLower := (C.map_killedLaw_lower_eq_finiteMixedDensity
    Y Y₀ hlu RY DY LY hbY hρ hNoise hNull' hNull hPathsY hVec
    (fun i => mem_insert_of_mem l (hy i)) hyRank ht).2
  let h (w : ι → ℝ) (i : Fin (n+1)) := w (.inr i)
  have hm : Measurable h := Measurable.of_eval fun i => measurable_pi_apply (Sum.inr i : ι)
  have hSumM : Measurable (fun w : Live => Sum.elim w.val.1 w.val.2) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm.measurable.comp measurable_subtype_coe
  rw [← hBlock,Measure.map_map hm hSumM] at hLower
  let y₀ := liveYProjection z
  have hRow := (map_actualFiniteMixedUpperInteriorKernel_pos Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise ht y₀).2
  rw [hRow]
  refine hLower.trans ?_
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with w hw'
  have hi : w ∈ univ.pi (fun _ : Fin (n+1) => I) := mem_univ_pi.mpr hw'.2
  simp only [finiteMixedUpperDensity,indicator_of_mem hi]
  rfl

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
