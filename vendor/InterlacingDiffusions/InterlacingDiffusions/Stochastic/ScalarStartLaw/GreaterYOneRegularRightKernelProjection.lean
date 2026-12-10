module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightTerminalProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightAmbientBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYBlockTerminalDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperKernel
public import InterlacingDiffusions.Kernel.IndependentTilt
public import InterlacingDiffusions.Kernel.TerminalFibreTonelli

/-! Measure-level projection of the actual one-wall greater-Y kernel. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z - b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Pair" => (Fin n → ℝ) × (Fin (n+1) → ℝ)
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "κ" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd
local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v (greaterYRankStep n)
local notation "κY" => Y.actualOneWallUpperKernel (m := n+1) G R' D' hNull hc hkd L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
/-- Integrate out the upper row of the actual Borel pair kernel. The
projection is the original reflected, collision-killed lower law. -/
theorem map_lower_actualGreaterYOneRegularRightAmbientBlockKernel
    {t : ℝ≥0} (ht : 0 < t) {w : Idx → ℝ} (hw : w ∈ Live) :
    Measure.map (fun z i => z (.inr i)) (κ t w) =
      Measure.map Subtype.val (κY t ⟨fun i => w (.inr i),hw.2.1,fun i => hw.2.2 (.inr i)⟩) := by
  classical
  let μx : Measure (Fin n → ℝ) := volume
  let μy : Measure (Fin (n+1) → ℝ) := volume
  let W₀ := interiorStrictChamber I (n+1)
  let weak : Set Pair := {z | greaterYInterlaces z.1 z.2}
  let T := interlacingLiveSet weak I I
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)
  let q (z : Pair) := raw (t : ℝ) w (Sum.elim z.1 z.2)
  have hS : MeasurableSet T := interlacingLiveSet_measurableSet
    (isClosed_greaterYInterlacing n) R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hW : MeasurableSet W₀ := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hSections (xp : Fin n → ℝ) (z : Fin (n+1) → ℝ) :
      (xp,z) ∈ T ↔ xp ∈ fibre z ∧ z ∈ W₀ := by
    constructor
    · intro h
      exact ⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,h.2.1,h.2.2.2⟩
    · rintro ⟨hxp,hz⟩
      refine ⟨fun i => ⟨hxp.1 i,hxp.2 i⟩,hz.1,?_,hz.2⟩
      intro i
      exact R.ordConnected.out (hz.2 i.castSucc) (hz.2 i.succ) ⟨hxp.1 i,hxp.2 i⟩
  have hPres : MeasurePreserving e (volume : Measure (Idx → ℝ)) (μx.prod μy) := by
    simpa only [μx,μy,volume_pi] using
      measurePreserving_sumPiEquivProdPi (fun _ : Idx => (volume : Measure ℝ))
  have hRef : Measure.map e (volume.restrict O) = (μx.prod μy).restrict T := by
    have hPre : e ⁻¹' (e.symm ⁻¹' O) = O := by
      ext p
      simp only [mem_preimage,MeasurableEquiv.symm_apply_apply]
    rw [← hPre,← e.restrict_map,hPres.map_eq]
    change (μx.prod μy).restrict {z : Pair | Sum.elim z.1 z.2 ∘ greaterYFlowRankEquiv n ∈
      interiorStrictChamber I (2*n+1)} = (μx.prod μy).restrict T
    rw [← Measure.volume_eq_prod,volume_restrict_strictRanked_eq_terminalInterlacing
      (greaterYFlowRankEquiv n) I weak mem_weakChamber_iff_rankedTerminalGreaterY
      (fun _ hz => monotone_greaterYInterlaces_Y hz)]
    simpa only [terminalInterlacingVolume,T,volume_pi,Measure.volume_eq_prod] using
      (restrict_interlacingLiveSet_eq_weak_terminalInterlacing I weak
        (fun _ hz => monotone_greaterYInterlaces_Y hz)).symm
  have hCont : ContinuousOn q T := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let z (u : T) : Idx → I := fun i =>
      ⟨Sum.elim u.val.1 u.val.2 i,by cases i with
      | inl j => exact u.property.2.2.1 j
      | inr j => exact u.property.2.2.2 j⟩
    have hz : Continuous z := continuous_pi fun i => by
      cases i with
      | inl j => exact (((continuous_apply j).comp continuous_fst).comp continuous_subtype_val).subtype_mk _
      | inr j => exact (((continuous_apply j).comp continuous_snd).comp continuous_subtype_val).subtype_mk _
    exact continuous_absorbingRightBlockDensity_comp X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd (greaterYRankStep n) (fun _ : T => (t : ℝ))
      (fun _ => w) z continuous_const continuous_const hz (fun _ => NNReal.coe_pos.mpr ht)
      (fun _ => hw.2.2)
  have hMeas : Measurable (T.indicator q) := by
    exact hCont.measurable_piecewise continuous_zero.continuousOn hS
  have hw' : Sum.elim (fun i => w (.inl i)) (fun i => w (.inr i)) = w := by
    funext i
    cases i <;> rfl
  have hN (z : Fin (n+1) → ℝ) (hz : z ∈ W₀) :
      ∀ᵐ xp ∂μx.restrict (fibre z), 0 ≤ q (xp,z) := by
    have hNe : ∀ᵐ xp ∂μx.restrict (fibre z), ∀ i j, xp i ≠ z j := by
      apply ae_restrict_of_ae
      rw [show μx = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) by simp only [μx,volume_pi]]
      exact ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
        Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i (z j))
    filter_upwards [ae_restrict_mem (μ := μx) (measurableSet_Icc (a := lower z) (b := upper z)),hNe]
      with xp hxp hn
    have hStrict := strictMono_greaterYFlowRankEquiv xp z (fun i =>
      ⟨lt_of_le_of_ne (hxp.1 i) (hn i i.castSucc).symm,lt_of_le_of_ne (hxp.2 i) (hn i i.succ)⟩)
    have h := absorbingRightBlockDensity_nonneg_weak X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht (fun i => w (.inl i)) xp (fun i => w (.inr i)) z
      (fun i => hw.2.2 (.inl i)) (fun i => (hSections xp z).mpr ⟨hxp,hz⟩ |>.2.2.1 i)
      (fun i => hw.2.2 (.inr i)) hz.2 (monotone_greaterYFlowRankEquiv hw.1) hStrict
    simpa only [q,hw'] using h
  have hP (z : Fin (n+1) → ℝ) (hz : z ∈ W₀) :
      IntegrableOn (fun xp => q (xp,z)) (fibre z) μx ∧
      (∫ xp in fibre z, q (xp,z) ∂μx) = determinantKernel (pd t u v) (fun i => w (.inr i)) z := by
    have hh := integral_absorbingRightBlockDensity_terminal X R hNull hc hk Y G R' D D' hd
      L hbd hρ hNoise q₀ u v huv hEnd ht (fun i => w (.inl i)) (fun i => w (.inr i)) z
      (fun i => hw.2.2 (.inr i)) hz.2 hz.1.monotone
    let p := actualLifetimeRegularDensity X R hNull hc hk t
    let m := scalarScaleDensity a b c k
    let C₀ := absorbingRightBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v (t : ℝ)
    let f (xp : Fin n → ℝ) := (Matrix.fromBlocks (BlockFormula.A p (fun i => w (.inl i)) xp)
      (fun i j => m (z j) * (X.absorbedRealCDF t (w (.inl i)) (z j) - greaterYRankStep n i j))
      (fun i j => C₀ (w (.inr i)) (xp j)) (BlockFormula.D (pd t u v) (fun i => w (.inr i)) z)).det
    have he : (fun xp => q (xp,z)) = f := by
      funext xp
      unfold q f absorbingRightBlockDensity
      apply congrArg Matrix.det
      ext i j
      cases i <;> cases j <;> simp [closedProductBlockMatrix,p,m,C₀,BlockFormula.A,BlockFormula.D,Real.toNNReal_coe]
    rw [he]
    exact hh
  have hMarg := map_snd_withDensity_restrict_of_terminal_fibres μx μy T W₀ fibre
    hS hW (fun _ _ => measurableSet_Icc) hSections q (determinantKernel (pd t u v) (fun i => w (.inr i)))
    hMeas hN hP
  have hDst : ∀ᵐ z ∂(volume.restrict O), e z ∈ T := by
    apply (ae_map_iff e.measurable.aemeasurable hS).mp
    rw [hRef]
    exact ae_restrict_mem hS
  have hMap : Measure.map e (κ t w) = ((μx.prod μy).restrict T).withDensity
      (fun z => ENNReal.ofReal (q z)) := by
    have hQ : (fun z => ENNReal.ofReal (raw (t : ℝ) w z)) =ᵐ[volume.restrict O]
        ((fun p => ENNReal.ofReal (T.indicator q p)) ∘ e) := by
      filter_upwards [hDst] with z hz
      rw [Function.comp_apply,indicator_of_mem hz]
      change ENNReal.ofReal (raw (t : ℝ) w z) = ENNReal.ofReal (raw (t : ℝ) w (e.symm (e z)))
      rw [e.symm_apply_apply]
    rw [actualGreaterYOneRegularRightAmbientBlockKernel_apply X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht hw,withDensity_congr_ae hQ,
      map_withDensity_observable _ _ _ e.measurable hMeas.ennreal_ofReal,hRef]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := μx.prod μy) hS] with z hz
    rw [indicator_of_mem hz]
  have hOpp := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
  change Measure.map (Prod.snd ∘ e) (κ t w) = _
  rw [← Measure.map_map measurable_snd e.measurable,hMap,hMarg,
    Y.map_actualOneWallUpperKernel_pos G R' D' hNull hc hkd L hbd hρ hNoise u v q₀ huv hOpp ht]

include D hd q₀ huv hEnd in
/-- The actual pair mass is at most one, uniformly up to any physical
moving contact and up to the reflecting lower endpoint. -/
theorem actualGreaterYOneRegularRightAmbientBlockKernel_mass_le_one
    {t : ℝ≥0} (ht : 0 < t) {w : Idx → ℝ} (hw : w ∈ Live) : κ t w univ ≤ 1 := by
  let π (z : Idx → ℝ) (i : Fin (n+1)) := z (.inr i)
  have hπ : Measurable π := measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inr i : Idx)
  have hProj := map_lower_actualGreaterYOneRegularRightAmbientBlockKernel X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht hw
  have h := congrArg (fun ν : Measure (Fin (n+1) → ℝ) => ν univ) hProj
  change Measure.map π (κ t w) univ = _ at h
  rw [Measure.map_apply hπ MeasurableSet.univ,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ,preimage_univ] at h
  rw [h]
  exact (Y.actualOneWallUpperKernel_properties G R' D' hNull hc hkd L hbd hρ hNoise u v q₀ huv
    (regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hEnd) ht _).2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
