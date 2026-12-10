module

public import InterlacingDiffusions.Stochastic.FellerOneWallChart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PhysicalWallGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund

/-! A selected finite (BC+) endpoint has both finite Feller tests. The
check keeps the original one-sided normalization and derives all
integrability from the literal coefficient and drift limits. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval

namespace InterlacingDiffusions

private theorem ofReal_setLIntegral_lt_top_of_compact_control
    {D : Set ℝ} (hD : MeasurableSet D) {p q : ℝ} (hDC : D ⊆ Icc p q)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫⁻ z in D, ENNReal.ofReal (f z)) < ⊤ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc p q)).exists_bound_of_continuousOn hf.continuousOn
  have hBound : (∫⁻ z in D, ENNReal.ofReal (f z)) ≤ ∫⁻ _ in D, ENNReal.ofReal C := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hD] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC z (hDC hz)))
  refine hBound.trans_lt ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono hDC).trans_lt (isCompact_Icc : IsCompact (Icc p q)).measure_lt_top)

theorem ScalarOneWallExhaustion.fellerTests_lt_top_of_bcPlus
    {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (E : ScalarOneWallExhaustion I isLower wall) (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I) :
    (if isLower then scalarFellerLowerSigma a b I c k q < ⊤
      else scalarFellerUpperSigma a b I c k q < ⊤) ∧
    (if isLower then scalarFellerLowerN a b I c k q < ⊤
      else scalarFellerUpperN a b I c k q < ⊤) := by
  obtain ⟨n,hn⟩ := ((E.cutoff_mem_Ioo_of_mem R.ordConnected D.endpoint_outside hc).and
    (E.cutoff_mem_Ioo_of_mem R.ordConnected D.endpoint_outside hq)).exists
  have hc' : c ∈ Icc (E.lower n) (E.upper n) := Ioo_subset_Icc_self hn.1
  have hq' : q ∈ Icc (E.lower n) (E.upper n) := Ioo_subset_Icc_self hn.2
  obtain ⟨A⟩ := E.exists_twoRegularExtension_of_bcPlus R D n
  let s := scalarScaleDensity A.diffusion A.drift c k
  let m := scalarSpeedDensity A.diffusion A.drift c k
  let S := scalarScalePrimitive A.diffusion A.drift c k
  let M := scalarSpeedPrimitive A.diffusion A.drift c k
  have hs : Continuous s := continuousOn_univ.mp (A.regular.scaleDensity_continuousOn (mem_univ c) k)
  have hm : Continuous m := continuousOn_univ.mp (A.regular.speedDensity_continuousOn (mem_univ c) hk)
  have hS : Continuous S := (contDiffOn_univ.mp (A.regular.scalePrimitive_contDiffOn (mem_univ c) k)).continuous
  have hM : Continuous M := continuous_iff_continuousAt.mpr fun z =>
    (A.regular.hasDerivAt_speedPrimitive (mem_univ c) (mem_univ z) hk).continuousAt
  have hs_eq {z : ℝ} (hz : z ∈ Icc (E.lower n) (E.upper n)) :
      s z = scalarScaleDensity a b c k z := A.scaleDensity_eq hc' hz k
  have hm_eq {z : ℝ} (hz : z ∈ Icc (E.lower n) (E.upper n)) :
      m z = scalarSpeedDensity a b c k z := A.fellerSpeedDensity_eq hc' hz
  have hM_eq {z : ℝ} (hz : z ∈ Icc (E.lower n) (E.upper n)) :
      M z = scalarSpeedPrimitive a b c k z := A.fellerSpeedPrimitive_eq hc' hz
  have hS_eq {z : ℝ} (hz : z ∈ Icc (E.lower n) (E.upper n)) :
      S z = scalarScalePrimitive a b c k z := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact A.scaleDensity_eq hc' (uIcc_subset_Icc hc' hz hv) k
  cases isLower
  · change scalarFellerUpperSigma a b I c k q < ⊤ ∧ scalarFellerUpperN a b I c k q < ⊤
    have hSub : I ∩ Ici q ⊆ Icc (E.lower n) (E.upper n) := by
      intro z hz
      exact ⟨hq'.1.trans hz.2,(E.strict_side_of_mem R.ordConnected D.endpoint_outside hz.1).le⟩
    have hMeas : MeasurableSet (I ∩ Ici q) := R.isOpen.measurableSet.inter measurableSet_Ici
    have hSigma : scalarFellerUpperSigma a b I c k q =
        ∫⁻ z in I ∩ Ici q, ENNReal.ofReal (s z * (M z - M q)) := by
      apply setLIntegral_congr_fun hMeas
      intro z hz
      change ENNReal.ofReal (scalarScaleDensity a b c k z *
        (scalarSpeedPrimitive a b c k z - scalarSpeedPrimitive a b c k q)) =
          ENNReal.ofReal (s z * (M z - M q))
      rw [hs_eq (hSub hz),hM_eq (hSub hz),hM_eq hq']
    have hN : scalarFellerUpperN a b I c k q =
        ∫⁻ z in I ∩ Ici q, ENNReal.ofReal (m z * (S z - S q)) := by
      apply setLIntegral_congr_fun hMeas
      intro z hz
      dsimp only
      rw [hm_eq (hSub hz),hS_eq (hSub hz),hS_eq hq']
    rw [hSigma,hN]
    exact ⟨ofReal_setLIntegral_lt_top_of_compact_control hMeas hSub (hs.mul (hM.sub continuous_const)),
      ofReal_setLIntegral_lt_top_of_compact_control hMeas hSub (hm.mul (hS.sub continuous_const))⟩
  · change scalarFellerLowerSigma a b I c k q < ⊤ ∧ scalarFellerLowerN a b I c k q < ⊤
    have hSub : I ∩ Iic q ⊆ Icc (E.lower n) (E.upper n) := by
      intro z hz
      exact ⟨(E.strict_side_of_mem R.ordConnected D.endpoint_outside hz.1).le,hz.2.trans hq'.2⟩
    have hMeas : MeasurableSet (I ∩ Iic q) := R.isOpen.measurableSet.inter measurableSet_Iic
    have hSigma : scalarFellerLowerSigma a b I c k q =
        ∫⁻ z in I ∩ Iic q, ENNReal.ofReal ((M q - M z) * s z) := by
      apply setLIntegral_congr_fun hMeas
      intro z hz
      dsimp only
      rw [hs_eq (hSub hz),hM_eq (hSub hz),hM_eq hq']
    have hN : scalarFellerLowerN a b I c k q =
        ∫⁻ z in I ∩ Iic q, ENNReal.ofReal ((S q - S z) * m z) := by
      apply setLIntegral_congr_fun hMeas
      intro z hz
      dsimp only
      rw [hm_eq (hSub hz),hS_eq (hSub hz),hS_eq hq']
    rw [hSigma,hN]
    exact ⟨ofReal_setLIntegral_lt_top_of_compact_control hMeas hSub ((continuous_const.sub hM).mul hs),
      ofReal_setLIntegral_lt_top_of_compact_control hMeas hSub ((continuous_const.sub hS).mul hm)⟩

end InterlacingDiffusions
