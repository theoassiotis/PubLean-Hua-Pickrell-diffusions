module

public import InterlacingDiffusions.Kernel.LiftedWeightedFibreKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYWeightedProjectionMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightWeightedProjection
public import InterlacingDiffusions.Kernel.IndependentTilt

/-! The speed-weighted intertwining of the actual one-wall greater-Y
block on the physical pair carrier. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Up" => (Fin (n+1) → ℝ)
local notation "Low" => (Fin (n+2) → ℝ)
local notation "Idx" => (Fin (n+1) ⊕ Fin (n+2))
local notation "Pair" => Up × Low
local notation "weak" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing (n+1)
local notation "Live" => greaterYOneRegularRightPairState (n+1) I wall
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "ν" => terminalInterlacingVolume weak I
local notation "ranks" => greaterYFlowRankEquiv (n+1)
local notation "O" => rankedInteriorTerminal ranks I
local notation "regroup" => MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "mhat" => scalarScaleDensity a b c k
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd
local notation "rank" => greaterYRankStep (n+1)
local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v rank
local notation "weight" => actualGreaterYOneRegularRightAmbientBlockWeight (n := n+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Q" => actualGreaterYOneRegularRightPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "K" => actualFellerKMKernel (n := n+1) X R hNull hc hk

/-- The source weighted link, retaining the whole initial fibre and the
primal scale density as the dual speed. -/
def actualGreaterYOneRegularRightWeightedLink (c₀ k₀ wall₀ : ℝ) :
    Kernel Upper (greaterYOneRegularRightPairState (n+1) I wall₀) :=
  liftedWeightedFibreKernel R.isOpen hw (subset_insert wall₀ I) (actualPhysicalDualSpeed I a b c₀ k₀)

local notation "Γ" => actualGreaterYOneRegularRightWeightedLink (n := n) R c k wall

private theorem map_regroup_restrict_rankedInteriorTerminal :
    Measure.map regroup ((volume : Measure (Idx → ℝ)).restrict O) = ν := by
  let e := regroup
  have he : MeasurePreserving e (volume : Measure (Idx → ℝ)) (volume : Measure Pair) := by
    simpa only [e,Measure.volume_eq_prod,volume_pi] using
      measurePreserving_sumPiEquivProdPi (fun _ : Idx => (volume : Measure ℝ))
  have hPre : e ⁻¹' (e.symm ⁻¹' O) = O := by
    ext w
    simp only [mem_preimage,MeasurableEquiv.symm_apply_apply]
  rw [← hPre,← e.restrict_map,he.map_eq]
  exact volume_restrict_strictRanked_eq_terminalInterlacing ranks I weak
    mem_weakChamber_iff_rankedTerminalGreaterY (fun _ hz => monotone_greaterYInterlaces_Y hz)

include D hd q₀ huv hN in
/-- The physical pair kernel in product coordinates has the same
positive-time block density and Lebesgue normalization. -/
theorem map_subtype_actualGreaterYOneRegularRightPairKernel_pos (t : ScalarPositiveTime) (w : Live) :
    Measure.map Subtype.val (Q t.val w) =
      (ν).withDensity (fun z => weight t (Sum.elim w.val.1 w.val.2) (Sum.elim z.1 z.2)) := by
  let e := regroup
  let z₀ := Sum.elim w.val.1 w.val.2
  let f (z : Pair) := weight t z₀ (e.symm z)
  have hm := measurable_actualGreaterYOneRegularRightAmbientBlockWeight (n := n+1)
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN t
  have hf : Measurable f := hm.comp (measurable_const.prodMk e.symm.measurable)
  rw [map_subtype_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hN,
    actualGreaterYOneRegularRightAmbientBlockKernel,dite_eq_left t.property,densityKernel_apply _ hm]
  have hEq (w' : Idx → ℝ) : weight t z₀ w' = f (e w') := by
    simp only [f,e.symm_apply_apply]
  change Measure.map e ((volume.restrict O).withDensity (weight t z₀)) = (ν).withDensity f
  rw [show weight t z₀ = f ∘ e from funext hEq,
    map_withDensity_observable _ e f e.measurable hf,
    map_regroup_restrict_rankedInteriorTerminal (n := n)]

include D hd q₀ huv hN in
private theorem map_snd_rightWeightedBlock (t : ScalarPositiveTime) (x : Upper) :
    let μ := (volume : Measure Low).restrict (greaterYInitialFibre I x.val)
    Measure.map Prod.snd ((μ.prod ν).withDensity
      (fun yz => (∏ i, speed (yz.1 i)) * weight t (Sum.elim x.val yz.1) (Sum.elim yz.2.1 yz.2.2))) =
      (ν).withDensity (fun z => ENNReal.ofReal ((∏ j, mhat (z.2 j)) * determinantKernel (p t.val) x.val z.1)) := by
  intro μ
  let J := greaterYInitialFibre I x.val
  let T : Set Pair := (regroup).symm ⁻¹' O
  let S := J ×ˢ T
  let f (yz : Low × Pair) := (∏ i, speed (yz.1 i)) * weight t (Sum.elim x.val yz.1) (Sum.elim yz.2.1 yz.2.2)
  let q (yz : Low × Pair) := (f yz).toReal
  have hJ : MeasurableSet J := measurableSet_greaterYInitialFibre R.isOpen.measurableSet x.val
  have hT : MeasurableSet T := (isOpen_rankedInteriorTerminal ranks R.isOpen).measurableSet.preimage
    (regroup).symm.measurable
  have hS : MeasurableSet S := hJ.prod hT
  have hm := measurable_actualGreaterYOneRegularRightAmbientBlockWeight (n := n+1)
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN t
  have hf : Measurable f := (Finset.measurable_fun_prod _ (fun i _ =>
    (measurable_actualPhysicalDualSpeed R hc k).comp ((measurable_pi_apply i).comp measurable_fst))).mul
    (hm.comp (((regroup).symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      ((regroup).symm.measurable.comp measurable_snd)))
  have hOfReal : (fun yz => ENNReal.ofReal (q yz)) = f := by
    funext yz
    apply ENNReal.ofReal_toReal
    apply ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => actualPhysicalDualSpeed_ne_top (yz.1 i))
    by_cases h : (Sum.elim x.val yz.1,Sum.elim yz.2.1 yz.2.2) ∈
        greaterYOneRegularRightLiveState (n+1) I wall ×ˢ O
    · exact (indicator_of_mem h _).trans_ne ENNReal.ofReal_ne_top
    · exact (indicator_of_notMem h _).trans_ne (by simp)
  have hRef : volume.restrict T = ν := volume_restrict_strictRanked_eq_terminalInterlacing ranks
    I weak mem_weakChamber_iff_rankedTerminalGreaterY (fun _ hz => monotone_greaterYInterlaces_Y hz)
  change Measure.map Prod.snd ((μ.prod ν).withDensity f) = _
  rw [← hOfReal,← hRef]
  change Measure.map Prod.snd (((volume.restrict J).prod (volume.restrict T)).withDensity _) = _
  rw [Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S T (fun _ => J)
    hS hT (fun _ _ => hJ) (fun _ _ => Iff.rfl) q _ (hf.ennreal_toReal.indicator hS)
    (fun _ _ => Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  intro z hz
  have hIntX (i : Fin (n+1)) : z.1 i ∈ I :=
    rankedInteriorTerminal_mem_coordinates ranks hz (.inl i)
  have hIntY (i : Fin (n+2)) : z.2 i ∈ I :=
    rankedInteriorTerminal_mem_coordinates ranks hz (.inr i)
  obtain ⟨hInt,hVal⟩ := integral_regularAbsorbingRight_weighted_greaterYDensity X Y G R R' D D' hd
    (physicalWall_mem_closure (W := W)) (fun _ hy => W.strict_side_of_mem R.ordConnected D.endpoint_outside hy)
    hNull hc hk L hbd hρ hNoise q₀ u v huv hN t.property x.val z.1 z.2
    x.property.2 hIntX hIntY x.property.1.monotone hz.1
  have hFibre := ae_restrict_mem (μ := (volume : Measure Low)) (measurableSet_physicalLiveYFibre R.isOpen hw x)
  rw [restrict_physicalLiveYFibre_greaterY_eq] at hFibre
  have heq : (fun y => q (y,z)) =ᵐ[μ] fun y => (∏ i, mhat (y i)) *
      diffusionBlockDensity rank (p t.val) (X.absorbedRealCDF t.val) (pd t.val u v) mhat x.val z.1 y z.2 := by
    filter_upwards [hFibre] with y hy
    have hyI : ∀ i, y i ∈ I := hy.2.2.2
    have hLive : Sum.elim x.val y ∈ greaterYOneRegularRightLiveState (n+1) I wall :=
      ⟨hy.1,hy.2.1,Sum.rec (fun i => mem_insert_of_mem wall (x.property.2 i))
        (fun i => mem_insert_of_mem wall (hyI i))⟩
    have hNN := absorbingRightBlockDensity_nonneg_weak X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hN t.property x.val z.1 y z.2
      (fun i => mem_insert_of_mem wall (x.property.2 i)) hIntX
      (fun i => mem_insert_of_mem wall (hyI i)) hIntY (monotone_greaterYFlowRankEquiv hy.1) hz.1
    have hEq := absorbingRightBlockDensity_eq_diffusionBlockDensity X Y G R R' D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hN rank (NNReal.coe_pos.mpr t.property) x.val z.1 y z.2 hyI hIntX
    have hMem : (Sum.elim x.val y,Sum.elim z.1 z.2) ∈ greaterYOneRegularRightLiveState (n+1) I wall ×ˢ O :=
      ⟨hLive,hz⟩
    change ((∏ i, speed (y i)) * weight t (Sum.elim x.val y) (Sum.elim z.1 z.2)).toReal = _
    rw [actualGreaterYOneRegularRightAmbientBlockWeight,indicator_of_mem hMem,prod_actualPhysicalDualSpeed hk y hyI,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ =>
        (scalarScaleDensity_pos a b c hk (y i)).le),ENNReal.toReal_ofReal hNN,hEq,Real.toNNReal_coe]
  exact ⟨hInt.congr heq.symm,(integral_congr_ae heq).trans hVal⟩

include D hd q₀ huv hN in
/-- Equation (25) for the literal positive-time transition, lifted to the
half-closed physical carrier and including the identity at time zero. -/
theorem actualGreaterYOneRegularRightWeightedLink_intertwining (t : ℝ≥0) :
    Γ ∘ₖ K t = Q t ∘ₖ Γ := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualFellerKMKernel_zero,actualGreaterYOneRegularRightPairKernel_zero,Kernel.comp_id,Kernel.id_comp]
  apply Kernel.ext
  intro x
  apply (MeasurableEmbedding.subtype_coe
    (measurableSet_greaterYOneRegularRightPairState R.isOpen.measurableSet)).map_injective
  let t₀ : ScalarPositiveTime := ⟨t,ht⟩
  let g (z z' : Pair) := weight t₀ (Sum.elim z.1 z.2) (Sum.elim z'.1 z'.2)
  have hg : Measurable (uncurry g) :=
    (measurable_actualGreaterYOneRegularRightAmbientBlockWeight (n := n+1)
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN t₀).comp
      (((regroup).symm.measurable.comp measurable_fst).prodMk ((regroup).symm.measurable.comp measurable_snd))
  have hRows (z : Live) : Measure.map Subtype.val (Q t z) = (ν).withDensity (g z.val) :=
    map_subtype_actualGreaterYOneRegularRightPairKernel_pos X Y G R R' D D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN t₀ z
  have hP := actualFellerKMKernel_map_physicalDensity X R hNull hc hk ht x
  have hm := measurable_actualPhysicalDualSpeed R hc k
  have hFin := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  have hMono (z : Pair) (hz : z ∈ weak) : Monotone z.1 :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz i.castSucc).2.trans (hz i.succ).1)
  unfold actualGreaterYOneRegularRightWeightedLink
  rw [map_liftedWeightedFibre_comp_of_upperDensity R.isOpen hw (subset_insert wall I)
    hm hFin (K t) x _ hP.1 hP.2 hMono,
    map_comp_liftedWeightedFibre_of_blockDensity R.isOpen hw (subset_insert wall I) hm hFin
      (Q t) g hg hRows x,restrict_physicalLiveYFibre_greaterY_eq,
    map_snd_rightWeightedBlock X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN t₀ x]
  apply withDensity_congr_ae
  have hMem : MeasurableSet (interlacingLiveSet weak I I) := interlacingLiveSet_measurableSet hw
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  filter_upwards [ae_restrict_mem hMem] with z hz
  rw [prod_actualPhysicalDualSpeed hk z.2 hz.2.2.2,ENNReal.ofReal_mul
    (Finset.prod_nonneg fun i _ => (scalarScaleDensity_pos a b c hk (z.2 i)).le)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
