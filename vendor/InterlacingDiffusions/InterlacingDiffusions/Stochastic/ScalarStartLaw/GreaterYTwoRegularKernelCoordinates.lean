module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualUnequalWeightedIntertwiningMeasure
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYBlockTerminalDensity

/-! Exact merged-coordinate realization of the finite reverse absorbing
block. The weak terminal faces removed here are Lebesgue null. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

local notation "I" => Ioo l u
local notation "J" => Icc l u
variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny
local notation "Pair" => (Fin nx → ℝ) × (Fin ny → ℝ)
local notation "raw" => F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk

variable (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
local notation "Live" => interlacingLiveSet weak J J
local notation "ν" => terminalInterlacingVolume weak I

/-- Exact sum-coordinate density of the closed carrier kernel. Removing
weak terminal contacts uses the already checked null-face volume identity. -/
theorem map_sum_actualReverseAbsorbedBlockKernel
    (hw : IsClosed weak) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : ScalarPositiveTime) (x : Live) {m : ℕ} (r : Fin m ≃ ι)
    (hWeak : ∀ z, z ∈ weakChamber m ↔ rankedTerminalPairEquiv r z ∈ weak)
    (hY : ∀ z ∈ weak, Monotone z.2) :
    Measure.map (fun z : Live => Sum.elim z.val.1 z.val.2)
      (F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x) =
      (volume.restrict (rankedInteriorTerminal r I)).withDensity
        (fun z => ENNReal.ofReal (raw rank (t.val : ℝ) (Sum.elim x.val.1 x.val.2) z)) := by
  classical
  let O := rankedInteriorTerminal r I
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm
  have he (z : Pair) : e z = Sum.elim z.1 z.2 := rfl
  have hMeas := e.measurable
  have hPres : MeasurePreserving e (volume : Measure Pair) volume := by
    change MeasurePreserving e ((volume : Measure (Fin nx → ℝ)).prod (volume : Measure (Fin ny → ℝ))) volume
    simpa only [volume_pi] using
      (measurePreserving_sumPiEquivProdPi (fun _ : ι => (volume : Measure ℝ))).symm
  have hν : (volume : Measure Pair).restrict (e ⁻¹' O) = ν :=
    volume_restrict_strictRanked_eq_terminalInterlacing r I weak hWeak hY
  have hRef : Measure.map e ν = volume.restrict O := by
    rw [← hν,← e.restrict_map,hPres.map_eq]
  let dS (z : ι → ℝ) := ENNReal.ofReal (raw rank (t.val : ℝ) (Sum.elim x.val.1 x.val.2) z)
  have hO : IsOpen O := isOpen_rankedInteriorTerminal r isOpen_Ioo
  have hx (i : ι) : Sum.elim x.val.1 x.val.2 i ∈ J := by
    cases i with
    | inl i => exact x.property.2.2.1 i
    | inr i => exact x.property.2.2.2 i
  have hCont : ContinuousOn (raw rank (t.val : ℝ) (Sum.elim x.val.1 x.val.2)) O :=
    (F.reverseAbsorbedBlockDensity_continuousOn_terminal hlu hNull L hb R G hc hk rank
      (NNReal.coe_pos.mpr t.property) _ hx).mono
        (fun z hz => mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates r hz))
  have hm : Measurable (O.indicator dS) := by
    have hh := hCont.measurable_piecewise
      (show Continuous (fun _ : ι → ℝ => (0 : ℝ)) from continuous_const).continuousOn hO.measurableSet
    convert ENNReal.measurable_ofReal.comp hh using 1
    funext z
    by_cases hz : z ∈ O <;> simp [hz,dS]
  have hop : ∀ᵐ z ∂ν, e z ∈ O := by
    rw [← hν]
    exact ae_restrict_mem (hMeas hO.measurableSet)
  have hD : (fun z : Pair => ENNReal.ofReal (raw rank (t.val : ℝ)
      (Sum.elim x.val.1 x.val.2) (Sum.elim z.1 z.2))) =ᵐ[ν] (O.indicator dS ∘ e) := by
    filter_upwards [hop] with z hz
    rw [Function.comp_apply,indicator_of_mem hz,he]
  change Measure.map (e ∘ (Subtype.val : Live → Pair))
    (F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x) = _
  rw [← Measure.map_map hMeas measurable_subtype_coe,
    F.map_actualReverseAbsorbedBlockKernel_apply hlu hNull L hb R G hc hk weak hw rank t x,
    withDensity_congr_ae hD,map_withDensity_observable _ _ _ hMeas hm,hRef]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
  exact indicator_of_mem hz dS

/-- The actual greater-Y kernel has the literal raw determinant density
in merged sum coordinates on the strict physical terminal chamber. -/
theorem map_sum_actualTwoRegularGreaterYBlockKernel {n : ℕ}
    (t : ScalarPositiveTime) (x : twoRegularGreaterYBlockLiveSet l u n) :
    Measure.map (fun z : twoRegularGreaterYBlockLiveSet l u n => Sum.elim z.val.1 z.val.2)
      (F.actualTwoRegularGreaterYBlockKernel hlu hNull L hb R G hc hk t x) =
      (volume.restrict (rankedInteriorTerminal (greaterYFlowRankEquiv n) I)).withDensity
        (fun z => ENNReal.ofReal (raw (greaterYRankStep n) (t.val : ℝ) (Sum.elim x.val.1 x.val.2) z)) :=
  F.map_sum_actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk _
    (isClosed_greaterYInterlacing n) (greaterYRankStep n) t x (greaterYFlowRankEquiv n)
    mem_weakChamber_iff_rankedTerminalGreaterY (fun _ hz => monotone_greaterYInterlaces_Y hz)


end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
