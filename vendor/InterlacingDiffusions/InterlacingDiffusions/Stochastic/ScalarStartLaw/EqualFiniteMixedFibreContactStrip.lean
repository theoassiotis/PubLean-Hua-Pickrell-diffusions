module

public import InterlacingDiffusions.Analysis.VandermondeContactStrip
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedTailVandermondeFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedNormalizedTailMoment
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwiningSource

/-! Actual weighted equal-size initial-fibre contact strips, retaining the
free first-coordinate weight and the exact neighbouring-upper gap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions

/-- The free first-coordinate weight factors even after restricting the
remaining coordinates to any measurable terminal set. -/
theorem lintegral_equalInitialFibre_firstWeight_tailRestriction {n : ℕ} {l u : ℝ}
    {x : Fin (n+1) → ℝ} (hx : ∀ i, x i∈Ioo l u)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    (∫⁻ y in equalInitialFibre (Ioo l u) x ∩ Fin.tail ⁻¹' S,
      w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) =
      (∫⁻ z in Ioc l (x 0), w z)*
        (∫⁻ z in fibre x ∩ S, ENNReal.ofReal (vandermonde z)) := by
  let E : (Fin (n+1) → ℝ) → ℝ × (Fin n → ℝ) := fun y => (y 0,Fin.tail y)
  have hTail : Measurable (Fin.tail : (Fin (n+1) → ℝ) → Fin n → ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ
  have hE : Measurable E := (measurable_pi_apply 0).prodMk hTail
  let F (p : ℝ × (Fin n → ℝ)) := w p.1 * S.indicator (fun z => ENNReal.ofReal (vandermonde z)) p.2
  have hFM : Measurable F := (hw.comp measurable_fst).mul
    ((continuous_vandermonde.measurable.ennreal_ofReal.indicator hS).comp measurable_snd)
  calc
    _ = ∫⁻ y in equalInitialFibre (Ioo l u) x,
        (Fin.tail ⁻¹' S).indicator (fun y => w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) y := by
      rw [setLIntegral_indicator (hS.preimage hTail),inter_comm]
    _ = ∫⁻ y in equalInitialFibre (Ioo l u) x, F (E y) := by
      apply lintegral_congr
      intro y
      by_cases hy : Fin.tail y∈S <;> simp [F,E,hy]
    _ = ∫⁻ p, F p ∂((volume : Measure (Fin (n+1) → ℝ)).restrict (equalInitialFibre (Ioo l u) x)).map E :=
      (lintegral_map hFM hE).symm
    _ = _ := by
      rw [map_equalInitialFibre_first_tail hx]
      unfold F
      rw [lintegral_prod_mul hw.aemeasurable
        (continuous_vandermonde.measurable.ennreal_ofReal.indicator hS).aemeasurable,
        setLIntegral_indicator hS,inter_comm]

/-- Actual equal-fibre lower-contact mass with an arbitrary free first weight. -/
theorem lintegral_equalInitialFibre_firstWeight_lowerStrip_le {m : ℕ} {l u : ℝ}
    (x : Fin (m+2) → ℝ) (hx : ∀ i, x i∈Ioo l u) (hxMono : StrictMono x)
    (i : Fin (m+1)) (w : ℝ → ℝ≥0∞) (hw : Measurable w) {ε : ℝ} (hε : 0≤ε) :
    (∫⁻ y in equalInitialFibre (Ioo l u) x ∩ {y | y i.succ≤lower x i+ε},
      w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) ≤
      ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(upper x i-lower x i))))*
        ((∫⁻ z in Ioc l (x 0), w z)*ENNReal.ofReal (vandermonde x / ((m+1).factorial : ℝ))) := by
  rw [show {y : Fin (m+2) → ℝ | y i.succ≤lower x i+ε} =
    Fin.tail ⁻¹' {z | z i≤lower x i+ε} from rfl,
    lintegral_equalInitialFibre_firstWeight_tailRestriction hx w hw _
      (measurableSet_le (measurable_pi_apply i) measurable_const)]
  have h := mul_le_mul_of_nonneg_left (lintegral_vandermonde_fibre_lowerStrip_le x hxMono i hε)
    (zero_le : 0≤(∫⁻ z in Ioc l (x 0), w z))
  convert h using 1 <;> ac_rfl

/-- Actual equal-fibre upper-contact mass with the same first weight. -/
theorem lintegral_equalInitialFibre_firstWeight_upperStrip_le {m : ℕ} {l u : ℝ}
    (x : Fin (m+2) → ℝ) (hx : ∀ i, x i∈Ioo l u) (hxMono : StrictMono x)
    (i : Fin (m+1)) (w : ℝ → ℝ≥0∞) (hw : Measurable w) {ε : ℝ} (hε : 0≤ε) :
    (∫⁻ y in equalInitialFibre (Ioo l u) x ∩ {y | upper x i-ε≤y i.succ},
      w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) ≤
      ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(upper x i-lower x i))))*
        ((∫⁻ z in Ioc l (x 0), w z)*ENNReal.ofReal (vandermonde x / ((m+1).factorial : ℝ))) := by
  rw [show {y : Fin (m+2) → ℝ | upper x i-ε≤y i.succ} =
    Fin.tail ⁻¹' {z | upper x i-ε≤z i} from rfl,
    lintegral_equalInitialFibre_firstWeight_tailRestriction hx w hw _
      (measurableSet_le measurable_const (measurable_pi_apply i))]
  have h := mul_le_mul_of_nonneg_left (lintegral_vandermonde_fibre_upperStrip_le x hxMono i hε)
    (zero_le : 0≤(∫⁻ z in Ioc l (x 0), w z))
  convert h using 1 <;> ac_rfl

namespace Stochastic.ScalarTwoRegularMixedSiegmundFamily
open ScalarStartLaw

/-- Direct lower-row test formula for the actual normalized source link,
using any measurable extension of its true terminal weight. -/
theorem lintegral_actualFiniteMixedEqualNormalizedLink_eq_fibre
    {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l<u)
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0<h y ∧ h y<∞)
    (hbar : (Fin (n+1) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hAgree : ∀ y, hbar y.val=h y)
    (x : interiorStrictChamber (Ioo l u) (n+1))
    (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z.val.2 ∂actualFiniteMixedEqualNormalizedLink R h x) =
      (∫⁻ y in equalInitialFibre (Ioo l u) x.val,
        (∏ i, actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i))*hbar y*f y) /
        actualFiniteMixedEqualNormalizer R h x := by
  have he (z : interlacingLiveSet {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
      (Ioo l u) (Ioo l u)) :
      (hbar z.val.2*f z.val.2)/h (liveYProjection z)=f z.val.2 := by
    have hg : hbar z.val.2=h (liveYProjection z) := hAgree (liveYProjection z)
    rw [hg]
    calc
      _ = (h (liveYProjection z)*(h (liveYProjection z))⁻¹)*f z.val.2 := by
        simp only [div_eq_mul_inv]; ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (hPos _).1.ne' (hPos _).2.ne,one_mul]
  have hFormula := lintegral_actualFiniteMixedEqualNormalizedLink_div_lowerWeight R hlu h hh hPos
    x (fun y => hbar y*f y) (hbarM.mul hf)
  simpa only [he,mul_assoc] using hFormula


/-- Actual lower-row events under the normalized source link. -/
theorem actualFiniteMixedEqualNormalizedLink_lower_set_eq_fibre
    {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l<u)
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0<h y ∧ h y<∞)
    (hbar : (Fin (n+1) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hAgree : ∀ y, hbar y.val=h y)
    (x : interiorStrictChamber (Ioo l u) (n+1))
    (S : Set (Fin (n+1) → ℝ)) (hS : MeasurableSet S) :
    actualFiniteMixedEqualNormalizedLink R h x {z | z.val.2∈S} =
      (∫⁻ y in equalInitialFibre (Ioo l u) x.val ∩ S,
        (∏ i, actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i))*hbar y) /
        actualFiniteMixedEqualNormalizer R h x := by
  let weight (y : Fin (n+1) → ℝ) :=
    (∏ i, actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i))*hbar y
  have hF := lintegral_actualFiniteMixedEqualNormalizedLink_eq_fibre R hlu h hh hPos
    hbar hbarM hAgree x (S.indicator 1) (measurable_const.indicator hS)
  have hL : (∫⁻ z, S.indicator 1 z.val.2 ∂actualFiniteMixedEqualNormalizedLink R h x) =
      actualFiniteMixedEqualNormalizedLink R h x {z | z.val.2∈S} := by
    have hm : MeasurableSet {z : interlacingLiveSet
        {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
        (Ioo l u) (Ioo l u) | z.val.2∈S} :=
      hS.preimage (measurable_snd.comp measurable_subtype_coe)
    exact lintegral_indicator_one hm
  have hR : (∫⁻ y in equalInitialFibre (Ioo l u) x.val, weight y*S.indicator 1 y) =
      ∫⁻ y in equalInitialFibre (Ioo l u) x.val ∩ S, weight y := by
    calc
      _ = ∫⁻ y in equalInitialFibre (Ioo l u) x.val, S.indicator weight y := by
        apply lintegral_congr
        intro y
        by_cases hy : y∈S <;> simp [hy]
      _ = _ := by rw [setLIntegral_indicator hS,inter_comm]
  dsimp only [weight] at hR
  rw [hL,hR] at hF
  exact hF

/-- Domination on actual normalized fibres, leaving a literal weighted
Vandermonde strip integral before the deterministic contact estimate. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_lower_set_terminalWeight_bound
    {a b : ℝ → ℝ} {l u r s : ℝ} {m : ℕ}
    (A : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l<u)
    (h : interiorStrictChamber (Ioo l u) (m+2) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0<h y ∧ h y<∞)
    (hbar : (Fin (m+2) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hAgree : ∀ y, hbar y.val=h y)
    (C₀ : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hWeight : ∀ᵐ y ∂(volume : Measure (Fin (m+2) → ℝ)),
      y∈interiorStrictChamber (Ioo l u) (m+2) →
      Fin.tail y∈interiorStrictChamber (Ioo r s) (m+1) →
      hbar y≤C₀*w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) :
    ∃ M > 0, ∀ x : interiorStrictChamber (Ioo l u) (m+2),
      (∀ i, x.val i∈Ioo r s) → ∀ S : Set (Fin (m+2) → ℝ), MeasurableSet S →
      actualFiniteMixedEqualNormalizedLink R h x {z | z.val.2∈S} ≤
        (C₀*ENNReal.ofReal M^(m+1))*
          (∫⁻ y in equalInitialFibre (Ioo l u) x.val ∩ S,
            (actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y 0)*w (y 0))*
              ENNReal.ofReal (vandermonde (Fin.tail y))) / actualFiniteMixedEqualNormalizer R h x := by
  obtain ⟨M,hM,hSpeed⟩ := exists_actualFiniteMixedDualSpeed_upper_bound A hlu
  refine ⟨M,hM,?_⟩
  intro x hx S hS
  rw [actualFiniteMixedEqualNormalizedLink_lower_set_eq_fibre R hlu h hh hPos hbar hbarM hAgree x S hS]
  have hSet : MeasurableSet (equalInitialFibre (Ioo l u) x.val ∩ S) :=
    (measurableSet_equalInitialFibre measurableSet_Ioo x.val).inter hS
  have hAE : ∀ᵐ y ∂(volume : Measure (Fin (m+2) → ℝ)).restrict (equalInitialFibre (Ioo l u) x.val ∩ S),
      (∏ i, actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i))*hbar y ≤
      (C₀*ENNReal.ofReal M^(m+1))*
        ((actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y 0)*w (y 0))*
          ENNReal.ofReal (vandermonde (Fin.tail y))) := by
    have hRestrict : (volume : Measure (Fin (m+2) → ℝ)).restrict (equalInitialFibre (Ioo l u) x.val ∩ S) ≤
        volume.restrict (equalInitialFibre (Ioo l u) x.val) := Measure.restrict_mono inter_subset_left le_rfl
    filter_upwards [ae_restrict_of_ae hWeight,
      (ae_mem_equalInitialFibre_interiorStrictChamber measurableSet_Ioo x.val).filter_mono (ae_mono hRestrict),
      ae_restrict_mem hSet] with y hWeightY hyI hyS
    have hTail : Fin.tail y∈interiorStrictChamber (Ioo r s) (m+1) := by
      refine ⟨fun i j hij => hyI.1 (by change i.val+1<j.val+1; omega),fun i => ?_⟩
      exact ⟨(hx i.castSucc).1.trans_le (hyS.1.1.2 i.castSucc i.succ rfl),
        (hyS.1.1.1 i.succ).trans_lt (hx i.succ).2⟩
    have hProd : (∏ i : Fin (m+1), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i.succ)) ≤
        ENNReal.ofReal M^(m+1) := by
      calc
        _ ≤ ∏ _ : Fin (m+1), ENNReal.ofReal M := Finset.prod_le_prod fun i _ => by
          rw [← ENNReal.ofReal_toReal (actualPhysicalDualSpeed_ne_top (y i.succ))]
          exact ENNReal.ofReal_le_ofReal (hSpeed _ (hyI.2 i.succ))
        _ = _ := by simp
    calc
      _ ≤ (∏ i, actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i))*
          (C₀*w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) := by
            exact mul_le_mul_of_nonneg_left (hWeightY hyI hTail) bot_le
      _ ≤ (actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y 0)*ENNReal.ofReal M^(m+1))*
          (C₀*w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) := by
            rw [Fin.prod_univ_succ]
            gcongr
      _ = _ := by ac_rfl
  simp only [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ bot_le
  calc
    _ ≤ ∫⁻ y in equalInitialFibre (Ioo l u) x.val ∩ S,
        (C₀*ENNReal.ofReal M^(m+1))*
          ((actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y 0)*w (y 0))*
            ENNReal.ofReal (vandermonde (Fin.tail y))) := lintegral_mono_ae hAE
    _ = _ := by
      have hSpeedM := measurable_actualPhysicalDualSpeed R
        (show (l+u)/2∈Ioo l u from ⟨by linarith,by linarith⟩) 1
      have hTailM : Measurable (Fin.tail : (Fin (m+2) → ℝ) → Fin (m+1) → ℝ) :=
        measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ
      exact lintegral_const_mul _ (((hSpeedM.comp (measurable_pi_apply 0)).mul
        (hw.comp (measurable_pi_apply 0))).mul
        (continuous_vandermonde.measurable.ennreal_ofReal.comp hTailM))


/-- Quantitative contact strips under the literal normalized equal-size
link, before cancellation of the upper normalizer near coincidence. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_contactStrip_terminalWeight_bound
    {a b : ℝ → ℝ} {l u r s : ℝ} {m : ℕ}
    (A : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l<u)
    (h : interiorStrictChamber (Ioo l u) (m+2) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0<h y ∧ h y<∞)
    (hbar : (Fin (m+2) → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hAgree : ∀ y, hbar y.val=h y)
    (C₀ : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hWeight : ∀ᵐ y ∂(volume : Measure (Fin (m+2) → ℝ)),
      y∈interiorStrictChamber (Ioo l u) (m+2) →
      Fin.tail y∈interiorStrictChamber (Ioo r s) (m+1) →
      hbar y≤C₀*w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) :
    ∃ M > 0, ∀ x : interiorStrictChamber (Ioo l u) (m+2),
      (∀ i, x.val i∈Ioo r s) → ∀ i : Fin (m+1), ∀ ε : ℝ, 0≤ε →
      let B := (C₀*ENNReal.ofReal M^(m+1))*
        ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(upper x.val i-lower x.val i))))*
        ((∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
          ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ))) /
            actualFiniteMixedEqualNormalizer R h x
      actualFiniteMixedEqualNormalizedLink R h x {z | z.val.2 i.succ≤lower x.val i+ε}≤B ∧
      actualFiniteMixedEqualNormalizedLink R h x {z | upper x.val i-ε≤z.val.2 i.succ}≤B := by
  obtain ⟨M,hM,hBound⟩ := exists_actualFiniteMixedEqualNormalizedLink_lower_set_terminalWeight_bound
    A R hlu h hh hPos hbar hbarM hAgree C₀ w hw hWeight
  refine ⟨M,hM,?_⟩
  intro x hx i ε hε B
  have hSpeedM := measurable_actualPhysicalDualSpeed R
    (show (l+u)/2∈Ioo l u from ⟨by linarith,by linarith⟩) 1
  have hv := hSpeedM.mul hw
  constructor
  · have hs := lintegral_equalInitialFibre_firstWeight_lowerStrip_le x.val x.property.2 x.property.1
      i (fun z => actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z) hv hε
    have h0 := hBound x hx {y | y i.succ≤lower x.val i+ε}
      (measurableSet_le (measurable_pi_apply i.succ) measurable_const)
    refine h0.trans ?_
    calc
      _ ≤ (C₀*ENNReal.ofReal M^(m+1))*
        (ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(upper x.val i-lower x.val i))))*
        ((∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
          ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ)))) /
            actualFiniteMixedEqualNormalizer R h x := by gcongr
      _ = B := by dsimp [B]; simp only [div_eq_mul_inv]; ac_rfl
  · have hs := lintegral_equalInitialFibre_firstWeight_upperStrip_le x.val x.property.2 x.property.1
      i (fun z => actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z) hv hε
    have h0 := hBound x hx {y | upper x.val i-ε≤y i.succ}
      (measurableSet_le measurable_const (measurable_pi_apply i.succ))
    refine h0.trans ?_
    calc
      _ ≤ (C₀*ENNReal.ofReal M^(m+1))*
        (ENNReal.ofReal (min 1 (2*(4 : ℝ)^m*(ε/(upper x.val i-lower x.val i))))*
        ((∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
          ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ)))) /
            actualFiniteMixedEqualNormalizer R h x := by gcongr
      _ = B := by dsimp [B]; simp only [div_eq_mul_inv]; ac_rfl

end Stochastic.ScalarTwoRegularMixedSiegmundFamily
end InterlacingDiffusions
