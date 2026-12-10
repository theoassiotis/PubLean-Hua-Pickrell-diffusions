module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockBoundary
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Terminal primitives of the literal finite mixed block. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter Function MeasureTheory ProbabilityTheory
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
local notation "C" => X.actualFiniteMixedCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "Q" => finiteMixedBlockCDF X Dᵤ hNull R L hb hρ hNoise
local notation "κ" => X.realTimeKernel hNull R Dᵤ L hb hρ hNoise
local notation "ss" => scalarScaleDensity a b mid 1

private theorem pX_terminal_continuousOn {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x ∈ J) :
    ContinuousOn (pX t x) J := by
  let e (y : ℝ) : ℝ × ℝ × ℝ := (t,x,y)
  have h := (X.actualFiniteMixedDensity_continuousOn_time_start_terminal
    X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    (show MapsTo e J (Pos ×ˢ (J ×ˢ J)) from fun y hy => ⟨NNReal.coe_pos.mpr ht,hx,hy⟩)
  simpa only [e,Function.comp_def,id_eq,Real.toNNReal_coe] using h

include X₀ in
/-- On interior terminal intervals the full CDF differences integrate the
genuine killed density. The physical absorbing atom cancels. -/
theorem finiteMixedBlockCDF_sub_eq_intervalIntegral {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ J) (r s : I) (hrs : r.val ≤ s.val) :
    Q t x s.val - Q t x r.val = ∫ z in r.val..s.val, pX t x z := by
  have he (y : I) : Q t x y.val = 1 - (κ t x).real (Ioc y.val u) := by
    simp only [finiteMixedBlockCDF,dite_eq_left y.property,Real.toNNReal_coe,
      OneWallLifetimeKernelFamily.actualFiniteMixedFullCDF,regularWallCDFSide,Bool.false_eq_true,
      ite_false]
  have hI : Icc r.val s.val ⊆ I := fun y hy =>
    ⟨r.property.1.trans_le hy.1,hy.2.trans_lt s.property.2⟩
  have hInt : IntegrableOn (pX t x) (Ioc r.val s.val) volume :=
    (((pX_terminal_continuousOn X hlu Dᵤ hNull R L hb hρ hNoise X₀ ht hx).mono
      (hI.trans Ioo_subset_Icc_self)).integrableOn_compact (μ := volume) isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hDiff : Ioc r.val u \ Ioc s.val u = Ioc r.val s.val := by
    ext y
    simp only [Set.mem_sdiff,mem_Ioc,not_and_or,not_lt,not_le]
    constructor
    · rintro ⟨⟨hr,hu⟩,hs | hs⟩
      · exact ⟨hr,hs⟩
      · exact (not_lt_of_ge hu hs).elim
    · intro h
      exact ⟨⟨h.1,h.2.trans s.property.2.le⟩,Or.inl h.2⟩
  have hSub : Ioc s.val u ⊆ Ioc r.val u := fun _ h => ⟨hrs.trans_lt h.1,h.2⟩
  rw [he s,he r,show 1-(κ t x).real (Ioc s.val u)-(1-(κ t x).real (Ioc r.val u)) =
    (κ t x).real (Ioc r.val u)-(κ t x).real (Ioc s.val u) by ring,
    ← measureReal_sdiff hSub measurableSet_Ioc,hDiff,
    X.realTimeKernel_eq_withDensity_actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht x,
    measureReal_def,withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans hI),intervalIntegral.integral_of_le hrs]
  exact (integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ hy =>
      X.actualFiniteMixedDensity_nonneg X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht x
        (hI (Ioc_subset_Icc_self hy))) hInt.aestronglyMeasurable).symm

include X₀ in
/-- The terminal derivative of the full mixed CDF is the actual density
throughout the interior terminal chart. -/
theorem finiteMixedBlockCDF_terminal_hasDerivAt {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ J) (y : I) :
    HasDerivAt (Q t x) (pX t x y.val) y.val := by
  have hCont := (pX_terminal_continuousOn X hlu Dᵤ hNull R L hb hρ hNoise X₀ ht hx).mono
    (Ioo_subset_Icc_self : I ⊆ J)
  have hD := (intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (f := pX t x) (a := y.val))
    (hCont.stronglyMeasurableAtFilter isOpen_Ioo y.val y.property)
    (hCont.continuousAt (isOpen_Ioo.mem_nhds y.property))).const_add (Q t x y.val)
  apply hD.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds y.property] with z hz
  change Q t x z = Q t x y.val + ∫ r in y.val..z, pX t x r
  rcases le_total y.val z with h | h
  · linarith only [finiteMixedBlockCDF_sub_eq_intervalIntegral X hlu Dᵤ hNull R L hb hρ hNoise X₀
      ht hx y ⟨z,hz⟩ h]
  · rw [intervalIntegral.integral_symm z y.val]
    linarith only [finiteMixedBlockCDF_sub_eq_intervalIntegral X hlu Dᵤ hNull R L hb hρ hNoise X₀
      ht hx ⟨z,hz⟩ y h]

local notation "dY" => Y.actualFiniteMixedRelativeDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "mY" => scalarSpeedDensity a A.dualDrift mid 1
local notation "DYx" => fun (t : ℝ≥0) (y x : ℝ) =>
  mY x * derivWithin (fun z => dY t z x) J y

private theorem pY_hasDerivAt_start (t : ℝ≥0) (ht : 0 < t) {y : ℝ} (hy : y ∈ I) (x : ℝ) :
    HasDerivAt (fun z => pY t z x) (DYx t y x) y := by
  have hyJ := Ioo_subset_Icc_self hy
  have h := ((Y.actualFiniteMixedRelativeDensity_contDiffOn_closed Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
    (NNReal.coe_pos.mpr ht) x).differentiableOn (by norm_num) y hyJ)
  have hD := h.hasDerivWithinAt
  change HasDerivAt (fun z => mY x * dY t z x) (DYx t y x) y
  simpa only [Real.toNNReal_coe] using
    (hD.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds hy) Ioo_subset_Icc_self)).const_mul (mY x)

private theorem pY_start_deriv_continuousOn (t : ℝ≥0) (ht : 0 < t) :
    ContinuousOn (fun w : ℝ × ℝ => DYx t w.2 w.1) (J ×ˢ J) := by
  have hm : ContinuousOn mY J := by
    let E := A.swap Dₗ Dᵤ hlu
    have hc : mid ∈ J := ⟨by linarith,by linarith⟩
    apply ((E.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)).congr
    intro z hz
    change scalarSpeedDensity a A.dualDrift mid 1 z = scalarSpeedDensity E.diffusion E.drift mid 1 z
    rw [scalarSpeedDensity,scalarSpeedDensity,E.diffusion_eq hz,E.scaleDensity_eq hc hz]
  let e (w : ℝ × ℝ) : ℝ × ℝ × ℝ := (t,w.2,w.1)
  have he : Continuous e := continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  have hT := (Y.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn
    Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise).2.1
  have hD := (Y.actualFiniteMixedRelativeDensity_closedSpatialJets_continuousOn
    Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise (Subset.refl (Ioi (0:ℝ))) hT).1
  have h := hD.comp he.continuousOn (show MapsTo e (J ×ˢ J) (Pos ×ˢ (J ×ˢ J)) from
    fun w hw => ⟨NNReal.coe_pos.mpr ht,hw.2,hw.1⟩)
  refine ((hm.comp continuous_fst.continuousOn (fun _ hw => hw.1)).mul h).congr ?_
  intro w _
  change mY w.1 * derivWithin (fun z => dY t z w.1) J w.2 =
    mY w.1 * derivWithin (fun z => dY (t:ℝ).toNNReal z w.1) J w.2
  rw [Real.toNNReal_coe]

include F X₀ in
/-- The terminal primitive of the actual C entry is the dual density
divided by the original primal scale. -/
theorem finiteMixedC_hasDerivAt_terminal_primitive {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ J) (y : I) :
    HasDerivAt (fun z => pY t x z / ss z) (C t x y.val) y.val := by
  have hEqI : EqOn (fun x => C t x y.val) (fun x => DYx t y.val x / ss x) I := by
    intro x hx
    have hStart (r : ℝ) (hr : r ∈ I) (z : ℝ) (hz : z ∈ I) :
        HasDerivAt (fun v => Q t v z) (-pY t z r) r := by
      simpa only [finiteMixedBlockCDF,dite_eq_left hz,Real.toNNReal_coe] using
        F.actualMixedFullCDF_start_hasDerivAt X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
          hρ hNoise ht ⟨r,hr⟩ ⟨z,hz⟩
    have hTerminal (r : ℝ) (hr : r ∈ I) (z : ℝ) (hz : z ∈ I) :
        HasDerivAt (Q t r) (pX t r z) z :=
      finiteMixedBlockCDF_terminal_hasDerivAt X hlu Dᵤ hNull R L hb hρ hNoise X₀ ht
        (Ioo_subset_Icc_self hr) ⟨z,hz⟩
    have hDer (r : ℝ) (_ : r ∈ I) (z : ℝ) (hz : z ∈ I) :
        HasDerivAt (fun v => -pY t v r) (-(DYx t z r)) z :=
      (pY_hasDerivAt_start Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise t ht hz r).neg
    let e (w : ℝ × ℝ) : ℝ × ℝ × ℝ := (t,w.2,w.1)
    have he : Continuous e := continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
    have hCont : ContinuousOn (fun w : ℝ × ℝ => -pY t w.2 w.1) (I ×ˢ I) := by
      have h := (Y.actualFiniteMixedDensity_continuousOn_time_start_terminal
        Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise).comp he.continuousOn
        (show MapsTo e (I ×ˢ I) (Pos ×ˢ (J ×ˢ J)) from
          fun w hw => ⟨NNReal.coe_pos.mpr ht,Ioo_subset_Icc_self hw.2,Ioo_subset_Icc_self hw.1⟩)
      refine h.neg.congr ?_
      intro w _
      change -pY t w.2 w.1 = -pY (t:ℝ).toNNReal w.2 w.1
      rw [Real.toNNReal_coe]
    have hDerC : ContinuousOn (fun w : ℝ × ℝ => -(DYx t w.2 w.1)) (I ×ˢ I) :=
      ((pY_start_deriv_continuousOn Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise t ht).mono
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).neg
    have h := Analysis.hasDerivAt_time_of_space_derivative isOpen_Ioo ordConnected_Ioo isOpen_Ioo
      hStart hTerminal hDer hCont hDerC hx y.property
    show C t x y.val = _
    rw [X.actualFiniteMixedCEntry_eq_scalarBlockCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
      (NNReal.coe_pos.mpr ht) hx]
    simp only [scalarBlockCEntry,Real.toNNReal_coe,h.deriv]
    ring
  have hC₀ : ContinuousOn (fun x => C t x y.val) J :=
    (X.actualFiniteMixedCEntry_value_space_continuousOn X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise).1.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx => ⟨NNReal.coe_pos.mpr ht,hx,Ioo_subset_Icc_self y.property⟩)
  have hs : ContinuousOn ss J := by
    have hc : mid ∈ J := ⟨by linarith,by linarith⟩
    exact ((A.regular.scaleDensity_continuousOn (mem_univ mid) 1).mono (subset_univ J)).congr
      (fun z hz => (A.scaleDensity_eq hc hz 1).symm)
  have hDy : ContinuousOn (fun x => DYx t y.val x / ss x) J :=
    ((pY_start_deriv_continuousOn Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise t ht).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx,Ioo_subset_Icc_self y.property⟩)).div hs
      (fun x _ => (scalarScaleDensity_pos a b mid one_pos x).ne')
  have hEq : C t x y.val = DYx t y.val x / ss x :=
    hEqI.of_subset_closure hC₀ hDy Ioo_subset_Icc_self (by rw [closure_Ioo hlu.ne]) hx
  rw [hEq]
  apply ((pY_hasDerivAt_start Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise t ht y.property x).div_const
    (ss x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds y.property] with z hz
  have hSym := actualMixedDualDensity_sourceScale_symmetry Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise
    t hx (Ioo_subset_Icc_self hz)
  apply (div_eq_div_iff (scalarScaleDensity_pos a b mid one_pos z).ne'
    (scalarScaleDensity_pos a b mid one_pos x).ne').mpr
  exact (mul_comm _ _).trans (hSym.symm.trans (mul_comm _ _))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
