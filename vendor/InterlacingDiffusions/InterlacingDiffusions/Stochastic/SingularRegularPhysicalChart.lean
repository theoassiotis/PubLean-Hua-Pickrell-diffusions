module

public import InterlacingDiffusions.Stochastic.SingularRegularFoldedClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedLifetimeThreshold

/-! The closed regular scale coordinate maps continuously to the physical
EReal interval, including a possibly infinite physical endpoint. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

/-- The inverse shifted scale coordinate, with its actual lower trace. -/
def lowerRegularPhysicalChart (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) (z : ℝ) : EReal :=
  if z = 0 then scalarAbsorbingLower I else
    (scalarScaleInverse a b I c k (sInf (scalarScalePrimitive a b c k '' I) + z) : EReal)

@[simp] theorem lowerRegularPhysicalChart_zero (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) :
    lowerRegularPhysicalChart a b I c k 0 = scalarAbsorbingLower I := by
  simp [lowerRegularPhysicalChart]

/-- Every positive point in the closed chart has its literal interior inverse. -/
theorem lowerRegularPhysicalChart_of_pos
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤) :
    let s := scalarScalePrimitive a b c k
    let e := sInf (s '' I)
    ∀ z ∈ Ioc 0 (s q - e), ∃ p ∈ I, p ≤ q ∧ s p = e + z ∧
      lowerRegularPhysicalChart a b I c k z = (p : EReal) := by
  intro s e z hz
  obtain ⟨_,hSlice⟩ := R.lower_scale_slice_eq_Ioc hc hk hq hSigma
  have hi : e + z ∈ Ioc e (s q) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  change s '' (I ∩ Iic q) = Ioc e (s q) at hSlice
  rw [← hSlice] at hi
  obtain ⟨p,⟨hp,hpq⟩,he⟩ := hi
  refine ⟨p,hp,hpq,he,?_⟩
  rw [lowerRegularPhysicalChart,ite_eq_right hz.1.ne']
  change (scalarScaleInverse a b I c k (e+z) : EReal) = p
  rw [← he,R.scaleInverse_scale hc hk hp]

theorem lowerRegularPhysicalChart_continuousOn
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤) :
    let s := scalarScalePrimitive a b c k
    let e := sInf (s '' I)
    ContinuousOn (lowerRegularPhysicalChart a b I c k) (Icc 0 (s q - e)) := by
  intro s e z hz
  let J := Icc (0 : ℝ) (s q - e)
  let V := lowerRegularPhysicalChart a b I c k
  have hPoints := lowerRegularPhysicalChart_of_pos R hc hk hq hSigma
  obtain ⟨L,hL⟩ := R.exists_scalePrimitive_lowerBound_of_lowerSigma_lt_top hc hk hq hSigma
  have hBelow : BddBelow (s '' I) := by
    refine ⟨L,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hL p hp
  have hPos (p : ℝ) (hp : p ∈ I) : e < s p := by
    obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.isOpen hp
    have hlI : l ∈ I := hI ⟨le_rfl,(hl.trans hu).le⟩
    exact (csInf_le hBelow (mem_image_of_mem s hlI)).trans_lt
      ((R.scalePrimitive_strictMonoOn hc hk) hlI hp hl)
  by_cases hz0 : z = 0
  · subst z
    change Tendsto V (𝓝[J] 0) (𝓝 (V 0))
    rw [show V 0 = scalarAbsorbingLower I from lowerRegularPhysicalChart_zero a b I c k]
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro v hv
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ∈ J)
      by_cases hw0 : w = 0
      · simpa only [V,hw0,lowerRegularPhysicalChart_zero] using hv
      · have hwp : 0 < w := lt_of_le_of_ne hw.1 (Ne.symm hw0)
        obtain ⟨p,hp,_,_,he⟩ := hPoints w ⟨hwp,hw.2⟩
        rw [show V w = (p : EReal) from he]
        exact hv.trans_le (coe_mem_scalarAbsorbingBounds hp).1
    · intro v hv
      change sInf (Real.toEReal '' I) < v at hv
      obtain ⟨_,⟨p,hp,rfl⟩,hpv⟩ := sInf_lt_iff.mp hv
      have hp0 : 0 < s p - e := sub_pos.mpr (hPos p hp)
      have hNear : Iio (s p - e) ∈ 𝓝[J] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds hp0)
      filter_upwards [self_mem_nhdsWithin,hNear] with w (hw : w ∈ J) hwp
      by_cases hw0 : w = 0
      · subst w
        rw [show V 0 = scalarAbsorbingLower I from lowerRegularPhysicalChart_zero a b I c k]
        exact hv
      · obtain ⟨r,hr,_,hScale,hInv⟩ := hPoints w ⟨lt_of_le_of_ne hw.1 (Ne.symm hw0),hw.2⟩
        change s r = e + w at hScale
        have hlt : s r < s p := by
          rw [hScale]
          have hwlt : w < s p - e := hwp
          linarith only [hwlt]
        rw [show V w = (r : EReal) from hInv]
        exact (EReal.coe_lt_coe ((R.scalePrimitive_strictMonoOn hc hk).lt_iff_lt hr hp |>.mp hlt)).trans hpv
  · have hzp : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
    obtain ⟨p,hp,_,hpScale,_⟩ := hPoints z ⟨hzp,hz.2⟩
    have hv : e + z ∈ s '' I := ⟨p,hp,hpScale⟩
    have hInv := (R.scaleInverse_contDiffAt hc hk hv).continuousAt
    have hMap : ContinuousAt (fun w => (scalarScaleInverse a b I c k (e + w) : EReal)) z :=
      continuous_coe_real_ereal.continuousAt.comp (hInv.comp (continuous_const.add continuous_id).continuousAt)
    apply hMap.continuousWithinAt.congr_of_eventuallyEq
    · have hNear : Ioi (0 : ℝ) ∈ 𝓝[J] z := nhdsWithin_le_nhds (Ioi_mem_nhds hzp)
      filter_upwards [hNear] with w hw
      rw [lowerRegularPhysicalChart,
        ite_eq_right (show w ≠ 0 from (show 0 < w from hw).ne')]
    · rw [lowerRegularPhysicalChart,ite_eq_right hz0]

end InterlacingDiffusions.Stochastic
