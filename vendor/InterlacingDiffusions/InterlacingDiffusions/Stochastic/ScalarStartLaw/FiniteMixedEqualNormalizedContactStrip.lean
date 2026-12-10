module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFibreContactStrip
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualLowerTerminalWeight

/-! Uniform contact-strip bounds for the actual finite mixed normalized
link near the prescribed nonzero Wronskian coincidence point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
open ScalarStartLaw

private theorem min_one_mul_le_mul_min_one {K r : ℝ} (hK : 1≤K) (hr : 0≤r) :
    min 1 (K*r)≤K*min 1 r := by
  rcases le_total r 1 with h|h
  · rw [min_eq_right h]
    exact min_le_right _ _
  · rw [min_eq_left h,mul_one]
    exact (min_le_left _ _).trans hK

/-- Actual normalized contact strips, uniformly over all strict initial
upper rows near coincidence. Only the printed source normalizer, its jets,
and its nonzero Wronskian are assumed; the density majorant is constructed. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_uniform_contactStrip
    {a b : ℝ → ℝ} {l u x₀ : ℝ} {m : ℕ}
    (A : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hx₀ : x₀∈Ioo l u)
    (h : interiorStrictChamber (Ioo l u) (m+2) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0<h y ∧ h y<∞)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (m+2),
      0<actualFiniteMixedEqualNormalizer R h x ∧ actualFiniteMixedEqualNormalizer R h x<∞)
    (g : Fin (m+2) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (m+2), ENNReal.ofReal (evaluationDeterminant g x.val)=
      actualFiniteMixedEqualNormalizer R h x)
    (hg : ∀ j, ContDiffAt ℝ (m+1 : ℕ) (g j) x₀) (hW : derivativeDeterminant g x₀≠0) :
    ∃ C : ℝ≥0∞, C<∞ ∧ ∃ δ>0, ∀ x : interiorStrictChamber (Ioo l u) (m+2),
      (∀ j, |x.val j-x₀|≤δ) → ∀ i : Fin (m+1), ∀ ε : ℝ, 0≤ε →
      let B := C*ENNReal.ofReal (min 1 (ε/(upper x.val i-lower x.val i)))
      actualFiniteMixedEqualNormalizedLink R h x {z | z.val.2 i.succ≤lower x.val i+ε}≤B ∧
      actualFiniteMixedEqualNormalizedLink R h x {z | upper x.val i-ε≤z.val.2 i.succ}≤B := by
  have hlu := hx₀.1.trans hx₀.2
  let c := (x₀+u)/2
  have hxc : x₀∈Ioo l c := ⟨hx₀.1,by dsimp [c]; linarith [hx₀.2]⟩
  have hcu : c<u := by dsimp [c]; linarith [hx₀.2]
  obtain ⟨hbar,hbarM,hAgree,w,hw,hInt,C₀,η,hη,hSeg,hWeight⟩ :=
    exists_actualFiniteMixedEqualLowerTerminalWeight R hxc hcu h hh hPos hH g hDet hg
  obtain ⟨M,hM,hStrip⟩ := exists_actualFiniteMixedEqualNormalizedLink_contactStrip_terminalWeight_bound
    A R hlu h hh hPos hbar hbarM hAgree C₀ w hw hWeight
  have hAll : ∀ᶠ x in coalescingStarts (m+2) x₀, ∀ i, x i∈Ioo l u :=
    eventually_all.mpr fun i => (tendsto_coalescingStarts_apply x₀ i) (isOpen_Ioo.mem_nhds hx₀)
  have hPosDet : ∀ᶠ x in coalescingStarts (m+2) x₀, 0<evaluationDeterminant g x := by
    filter_upwards [hAll,eventually_coalescingStarts_strictMono (n := m+2) x₀] with x hx hMono
    let z : interiorStrictChamber (Ioo l u) (m+2) := ⟨x,hMono,hx⟩
    exact ENNReal.ofReal_pos.mp ((hDet z).symm ▸ (hH z).1)
  have hg' : ∀ j, ContDiffAt ℝ ((m+2)-1 : ℕ) (g j) x₀ := by
    have he : (m+2)-1=m+1 := by omega
    rw [he]
    exact hg
  obtain ⟨q,hq,hNear⟩ := eventually_mul_vandermonde_le_evaluationDeterminant hg' hW hPosDet
  obtain ⟨U,hU,hGood⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hU
  let δ := min (η/2) (r/2)
  let W := ∫⁻ z, w z ∂volume.withDensity (actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1)
  let Q := ENNReal.ofReal (1/(q*((m+1).factorial : ℝ)))
  let K : ℝ := 2*4^m
  let C := ((C₀ : ℝ≥0∞)*ENNReal.ofReal M^(m+1))*Q*W*ENNReal.ofReal K
  refine ⟨C,by dsimp [C,Q,K]; finiteness,δ,by dsimp [δ]; positivity,?_⟩
  intro x hx i ε hε B
  have hδ₁ : δ≤η/2 := min_le_left _ _
  have hδ₂ : δ≤r/2 := min_le_right _ _
  have hChart : ∀ j, x.val j∈Ioo (x₀-η) (x₀+η) := by
    intro j
    have hj := abs_le.mp (hx j)
    constructor <;> linarith
  have hXBall : x.val∈Metric.ball (fun _ : Fin (m+2) => x₀) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have hn : ‖x.val-(fun _ : Fin (m+2) => x₀)‖≤r/2 :=
      (pi_norm_le_iff_of_nonneg (by positivity : 0≤r/2)).2 fun j => by
        simpa only [Pi.sub_apply,Real.norm_eq_abs] using (hx j).trans hδ₂
    exact hn.trans_lt (by linarith)
  have hLower : ENNReal.ofReal (q*vandermonde x.val)≤actualFiniteMixedEqualNormalizer R h x := by
    rw [← hDet x]
    exact ENNReal.ofReal_le_ofReal (hGood ⟨hBall hXBall,x.property.1⟩)
  have hV := vandermonde_pos x.property.1
  have hFact : ((m+1).factorial : ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
  have hRatio : ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ)) /
      actualFiniteMixedEqualNormalizer R h x≤Q := by
    calc
      _ ≤ ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ)) /
          ENNReal.ofReal (q*vandermonde x.val) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr hLower) bot_le
      _ = Q := by
        rw [← ENNReal.ofReal_div_of_pos (mul_pos hq hV)]
        dsimp [Q]
        congr 1
        field_simp [hq.ne',hV.ne',hFact]
  have hSpeedM := measurable_actualPhysicalDualSpeed R
    (show (l+u)/2∈Ioo l u from ⟨by linarith,by linarith⟩) 1
  have hp : (∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)≤W := by
    calc
      _ ≤ ∫⁻ z, actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z := setLIntegral_le_lintegral _ _
      _ = W := (lintegral_withDensity_eq_lintegral_mul _ hSpeedM hw).symm
  have hGap : 0<upper x.val i-lower x.val i := sub_pos.mpr (x.property.1 (by
    change i.val < i.val + 1; omega))
  have hκ : ENNReal.ofReal (min 1 (K*(ε/(upper x.val i-lower x.val i)))) ≤
      ENNReal.ofReal K*ENNReal.ofReal (min 1 (ε/(upper x.val i-lower x.val i))) := by
    rw [← ENNReal.ofReal_mul (by dsimp [K]; positivity : 0≤K)]
    exact ENNReal.ofReal_le_ofReal (min_one_mul_le_mul_min_one
      (by dsimp [K]; have : (1 : ℝ)≤4^m := one_le_pow₀ (by norm_num); linarith)
      (div_nonneg hε hGap.le))
  have hBoth := hStrip x hChart i ε hε
  have hB : ((C₀ : ℝ≥0∞)*ENNReal.ofReal M^(m+1))*
      ENNReal.ofReal (min 1 (K*(ε/(upper x.val i-lower x.val i))))*
      ((∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
        ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ))) /
          actualFiniteMixedEqualNormalizer R h x≤B := by
    calc
      _ = ((C₀ : ℝ≥0∞)*ENNReal.ofReal M^(m+1))*
          ENNReal.ofReal (min 1 (K*(ε/(upper x.val i-lower x.val i))))*
          (∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
          (ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ)) /
            actualFiniteMixedEqualNormalizer R h x) := by simp only [div_eq_mul_inv]; ac_rfl
      _ ≤ ((C₀ : ℝ≥0∞)*ENNReal.ofReal M^(m+1))*
          (ENNReal.ofReal K*ENNReal.ofReal (min 1 (ε/(upper x.val i-lower x.val i))))*W*Q := by gcongr
      _ = B := by dsimp [B,C]; ac_rfl
  exact ⟨hBoth.1.trans hB,hBoth.2.trans hB⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
