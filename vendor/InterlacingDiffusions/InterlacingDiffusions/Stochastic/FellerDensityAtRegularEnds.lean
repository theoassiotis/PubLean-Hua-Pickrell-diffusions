module

public import InterlacingDiffusions.Stochastic.FellerUpperFiniteBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerSiegmund

/-! The exact regular-end tests, without (BC+), give integrable original
scale and speed densities near that end. This supplies the finite
natural-scale coordinate and speed mass needed at a singular regular wall. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Interval

namespace InterlacingDiffusions

private theorem integrableOn_of_bounded_nondecreasing_set_integrals
    {D : Set ℝ} (hD : MeasurableSet D) (S : ℕ → Set ℝ)
    (hS : ∀ n, MeasurableSet (S n)) (hMono : Monotone S) (hUnion : (⋃ n, S n) = D)
    {f : ℝ → ℝ} (hf : ContinuousOn f D) (hfpos : ∀ z ∈ D, 0 ≤ f z)
    (hInt : ∀ n, IntegrableOn f (S n)) (C : ℝ) (hC : ∀ n, (∫ z in S n, f z) ≤ C) :
    IntegrableOn f D := by
  let μ := volume.withDensity (fun z => ENNReal.ofReal (f z))
  have hSub (n : ℕ) : S n ⊆ D := fun _ hz => hUnion ▸ mem_iUnion.mpr ⟨n,hz⟩
  have hPos (n : ℕ) : 0 ≤ᵐ[volume.restrict (S n)] f :=
    (ae_restrict_mem (hS n)).mono fun z hz => hfpos z (hSub n hz)
  have hμ (n : ℕ) : μ (S n) ≤ ENNReal.ofReal C := by
    rw [show μ (S n) = ∫⁻ z in S n, ENNReal.ofReal (f z) from withDensity_apply _ (hS n),
      ← ofReal_integral_eq_lintegral_ofReal (hInt n) (hPos n)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hμD : μ D ≤ ENNReal.ofReal C := by
    have hLim := tendsto_measure_iUnion_atTop (μ := μ) hMono
    rw [hUnion] at hLim
    exact isClosed_Iic.mem_of_tendsto hLim (Eventually.of_forall hμ)
  have hFinite : (∫⁻ z in D, ENNReal.ofReal (f z)) < ⊤ := by
    rw [← withDensity_apply _ hD]
    exact hμD.trans_lt ENNReal.ofReal_lt_top
  have hDf : 0 ≤ᵐ[volume.restrict D] f :=
    (ae_restrict_mem hD).mono fun _ hz => hfpos _ hz
  exact ⟨hf.aestronglyMeasurable hD,(hasFiniteIntegral_iff_ofReal hDf).mpr hFinite⟩

namespace ScalarDiffusionRegularOn

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
include R

theorem integrableOn_scaleDensity_lower_of_fellerSigma_lt_top {c k q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerLowerSigma a b I c k q < ⊤) :
    IntegrableOn (scalarScaleDensity a b c k) (I ∩ Iic q) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hq
  have hL (n : ℕ) : E.lower n ∈ I := E.inside n ⟨le_rfl, ((E.lower_initial n).trans (E.upper_initial n)).le⟩
  obtain ⟨B,hB⟩ := R.exists_scalePrimitive_lowerBound_of_lowerSigma_lt_top hc hk hq hSigma
  let s := scalarScalePrimitive a b c k
  let f := scalarScaleDensity a b c k
  have hf : ContinuousOn f I := R.scaleDensity_continuousOn hc k
  have hfI (n : ℕ) : IntervalIntegrable f volume (E.lower n) q :=
    (hf.mono (R.ordConnected.uIcc_subset (hL n) hq)).intervalIntegrable
  apply integrableOn_of_bounded_nondecreasing_set_integrals (R.isOpen.measurableSet.inter measurableSet_Iic)
    (fun n => Ioc (E.lower n) q) (fun _ => measurableSet_Ioc)
    (fun _ _ h _ hz => ⟨(E.lower_antitone h).trans_lt hz.1,hz.2⟩) (E.iUnion_Ioc_lower_eq R.ordConnected hq)
    (hf.mono inter_subset_left) (fun z _ => (scalarScaleDensity_pos a b c hk z).le)
    (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le (E.lower_initial n).le).mp (hfI n))
    (s q - B)
  intro n
  rw [← intervalIntegral.integral_of_le (E.lower_initial n).le,← R.scalePrimitive_sub hc hq (hL n)]
  exact sub_le_sub_left (hB _ (hL n)) _

theorem integrableOn_scaleDensity_upper_of_fellerSigma_lt_top {c k q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : scalarFellerUpperSigma a b I c k q < ⊤) :
    IntegrableOn (scalarScaleDensity a b c k) (I ∩ Ici q) := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hq
  have hU (n : ℕ) : E.upper n ∈ I := E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le,le_rfl⟩
  obtain ⟨B,hB⟩ := R.exists_scalePrimitive_upperBound_of_upperSigma_lt_top hc hk hq hSigma
  let s := scalarScalePrimitive a b c k
  let f := scalarScaleDensity a b c k
  have hf : ContinuousOn f I := R.scaleDensity_continuousOn hc k
  apply integrableOn_of_bounded_nondecreasing_set_integrals (R.isOpen.measurableSet.inter measurableSet_Ici)
    (fun n => Icc q (E.upper n)) (fun _ => measurableSet_Icc)
    (fun _ _ h _ hz => ⟨hz.1,hz.2.trans (E.upper_monotone h)⟩) (E.iUnion_Icc_upper_eq R.ordConnected hq)
    (hf.mono inter_subset_left) (fun z _ => (scalarScaleDensity_pos a b c hk z).le)
    (fun n => (hf.mono (R.ordConnected.out hq (hU n))).integrableOn_compact isCompact_Icc)
    (B - s q)
  intro n
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (E.upper_initial n).le,
    ← R.scalePrimitive_sub hc (hU n) hq]
  exact sub_le_sub_right (hB _ (hU n)) _

theorem integrableOn_speedDensity_lower_of_fellerN_lt_top {c k q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hN : scalarFellerLowerN a b I c k q < ⊤) :
    IntegrableOn (scalarSpeedDensity a b c k) (I ∩ Iic q) := by
  have hk' : 0 < 1 / (a c * k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hF := R.dual.integrableOn_scaleDensity_lower_of_fellerSigma_lt_top hc hk' hq
    ((R.dual_fellerLowerSigma_eq_lowerN hc hk hq).trans_lt hN)
  apply hF.congr
  filter_upwards [ae_restrict_mem (R.isOpen.measurableSet.inter measurableSet_Iic)] with z hz
  exact R.dual_scaleDensity hc hz.1 hk

theorem integrableOn_speedDensity_upper_of_fellerN_lt_top {c k q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hN : scalarFellerUpperN a b I c k q < ⊤) :
    IntegrableOn (scalarSpeedDensity a b c k) (I ∩ Ici q) := by
  have hk' : 0 < 1 / (a c * k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hF := R.dual.integrableOn_scaleDensity_upper_of_fellerSigma_lt_top hc hk' hq
    ((R.dual_fellerUpperSigma_eq_upperN hc hk hq).trans_lt hN)
  apply hF.congr
  filter_upwards [ae_restrict_mem (R.isOpen.measurableSet.inter measurableSet_Ici)] with z hz
  exact R.dual_scaleDensity hc hz.1 hk

end ScalarDiffusionRegularOn
end InterlacingDiffusions
