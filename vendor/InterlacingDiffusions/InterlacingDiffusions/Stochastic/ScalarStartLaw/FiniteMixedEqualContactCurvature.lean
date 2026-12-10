module

public import InterlacingDiffusions.Analysis.VandermondeContactCurvature
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualNormalizedContactStrip
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport

/-! Actual nonnegative contact-curvature candidates under finite mixed
normalized fibres, with uniform smoothing-independent inverse-gap bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Product integration on the literal equal initial fibre for an arbitrary
nonnegative measurable tail test. -/
theorem lintegral_equalInitialFibre_firstWeight_tailTest {n : ℕ} {l u : ℝ}
    {x : Fin (n+1) → ℝ} (hx : ∀ i, x i∈Ioo l u)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in equalInitialFibre (Ioo l u) x, w (y 0)*f (Fin.tail y)) =
      (∫⁻ z in Ioc l (x 0), w z)*(∫⁻ z in fibre x, f z) := by
  let E : (Fin (n+1) → ℝ) → ℝ × (Fin n → ℝ) := fun y => (y 0,Fin.tail y)
  have hE : Measurable E := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ)
  let F (p : ℝ × (Fin n → ℝ)) := w p.1*f p.2
  have hFM : Measurable F := (hw.comp measurable_fst).mul (hf.comp measurable_snd)
  change (∫⁻ y in equalInitialFibre (Ioo l u) x, F (E y)) = _
  rw [← lintegral_map hFM hE,map_equalInitialFibre_first_tail hx]
  exact lintegral_prod_mul hw.aemeasurable hf.aemeasurable

namespace Stochastic.ScalarTwoRegularMixedSiegmundFamily
open ScalarStartLaw

/-- A nonnegative test version of the actual normalized-fibre terminal
majorant, obtained from genuine measure domination on all Borel events. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_lower_test_terminalWeight_bound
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
      (∀ i, x.val i∈Ioo r s) → ∀ f : (Fin (m+2) → ℝ) → ℝ≥0∞, Measurable f →
      (∫⁻ z, f z.val.2 ∂actualFiniteMixedEqualNormalizedLink R h x) ≤
        (C₀*ENNReal.ofReal M^(m+1))*
          (∫⁻ y in equalInitialFibre (Ioo l u) x.val,
            ((actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y 0)*w (y 0))*
              ENNReal.ofReal (vandermonde (Fin.tail y)))*f y) / actualFiniteMixedEqualNormalizer R h x := by
  obtain ⟨M,hM,hBound⟩ := exists_actualFiniteMixedEqualNormalizedLink_lower_set_terminalWeight_bound
    A R hlu h hh hPos hbar hbarM hAgree C₀ w hw hWeight
  refine ⟨M,hM,?_⟩
  intro x hx f hf
  let speed := actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1
  let d (y : Fin (m+2) → ℝ) := (speed (y 0)*w (y 0))*ENNReal.ofReal (vandermonde (Fin.tail y))
  let ν := ((volume : Measure (Fin (m+2) → ℝ)).restrict (equalInitialFibre (Ioo l u) x.val)).withDensity d
  let read : interlacingLiveSet
      {z : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) | equalInterlaces z.1 z.2}
      (Ioo l u) (Ioo l u) → (Fin (m+2) → ℝ) := fun z => z.val.2
  have hRead : Measurable read := measurable_snd.comp measurable_subtype_coe
  have hSpeedM : Measurable speed := measurable_actualPhysicalDualSpeed R
    (show (l+u)/2∈Ioo l u from ⟨by linarith,by linarith⟩) 1
  have hTailM : Measurable (Fin.tail : (Fin (m+2) → ℝ) → Fin (m+1) → ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ
  have hd : Measurable d := ((hSpeedM.comp (measurable_pi_apply 0)).mul (hw.comp (measurable_pi_apply 0))).mul
    (continuous_vandermonde.measurable.ennreal_ofReal.comp hTailM)
  let c := (C₀*ENNReal.ofReal M^(m+1))/actualFiniteMixedEqualNormalizer R h x
  have hμ : (actualFiniteMixedEqualNormalizedLink R h x).map read≤c • ν := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply hRead hS,Measure.smul_apply]
    have hν : ν S = ∫⁻ y in equalInitialFibre (Ioo l u) x.val ∩ S, d y := by
      dsimp only [ν]
      rw [withDensity_apply _ hS,Measure.restrict_restrict hS,inter_comm]
    rw [hν]
    have h0 := hBound x hx S hS
    refine h0.trans_eq ?_
    dsimp only [c,d,speed]
    simp only [div_eq_mul_inv,smul_eq_mul]
    ac_rfl
  calc
    _ = ∫⁻ y, f y ∂(actualFiniteMixedEqualNormalizedLink R h x).map read := (lintegral_map hf hRead).symm
    _ ≤ ∫⁻ y, f y ∂c • ν := lintegral_mono' hμ le_rfl
    _ = c*(∫⁻ y in equalInitialFibre (Ioo l u) x.val, d y*f y) := by
      rw [lintegral_smul_measure]
      dsimp only [ν]
      rw [lintegral_withDensity_eq_lintegral_mul _ hd hf]
      rfl
    _ = _ := by dsimp [c,d,speed]; simp only [div_eq_mul_inv]; ac_rfl

/-- The actual normalized-link curvature bound before local cancellation
of its true normalizing integral. The wall is arbitrary and ε is positive. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_curvature_terminalWeight_bound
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
      (∀ i, x.val i∈Ioo r s) → ∀ i : Fin (m+1), ∀ ε wall : ℝ, 0<ε →
      (∫⁻ z, ENNReal.ofReal (softAbsoluteCurvature ε (z.val.2 i.succ-wall))
        ∂actualFiniteMixedEqualNormalizedLink R h x) ≤
        (C₀*ENNReal.ofReal M^(m+1))*ENNReal.ofReal ((4 : ℝ)*4^m/(upper x.val i-lower x.val i))*
          ((∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
            ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ))) /
              actualFiniteMixedEqualNormalizer R h x := by
  obtain ⟨M,hM,hBound⟩ := exists_actualFiniteMixedEqualNormalizedLink_lower_test_terminalWeight_bound
    A R hlu h hh hPos hbar hbarM hAgree C₀ w hw hWeight
  refine ⟨M,hM,?_⟩
  intro x hx i ε wall hε
  have hSpeedM := measurable_actualPhysicalDualSpeed R
    (show (l+u)/2∈Ioo l u from ⟨by linarith,by linarith⟩) 1
  have hc := continuous_softAbsoluteCurvature ε hε
  have hf : Measurable (fun y : Fin (m+2) → ℝ => ENNReal.ofReal (softAbsoluteCurvature ε (y i.succ-wall))) :=
    (hc.comp ((continuous_apply i.succ).sub continuous_const)).measurable.ennreal_ofReal
  have he : (∫⁻ y in equalInitialFibre (Ioo l u) x.val,
      ((actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y 0)*w (y 0))*
        ENNReal.ofReal (vandermonde (Fin.tail y)))*ENNReal.ofReal (softAbsoluteCurvature ε (y i.succ-wall))) =
      (∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
        (∫⁻ z in fibre x.val, ENNReal.ofReal (softAbsoluteCurvature ε (z i-wall))*ENNReal.ofReal (vandermonde z)) := by
    have ht : Measurable (fun z : Fin (m+1) → ℝ =>
        ENNReal.ofReal (softAbsoluteCurvature ε (z i-wall))*ENNReal.ofReal (vandermonde z)) :=
      ((hc.comp ((continuous_apply i).sub continuous_const)).measurable.ennreal_ofReal).mul
        continuous_vandermonde.measurable.ennreal_ofReal
    have h0 := lintegral_equalInitialFibre_firstWeight_tailTest x.property.2 _ (hSpeedM.mul hw) _ ht
    convert h0 using 1
    apply lintegral_congr
    intro y
    dsimp only [Pi.mul_apply,Fin.tail]
    ac_rfl
  have h0 := hBound x hx _ hf
  rw [he] at h0
  refine h0.trans ?_
  have hV := lintegral_vandermonde_fibre_curvature_le x.val x.property.1 i ε wall hε
  calc
    _ ≤ (C₀*ENNReal.ofReal M^(m+1))*
      ((∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
        (ENNReal.ofReal ((4 : ℝ)*4^m/(upper x.val i-lower x.val i))*
          ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ)))) /
            actualFiniteMixedEqualNormalizer R h x := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ac_rfl


/-- Source-facing uniform curvature estimate. Every density, first-coordinate
weight, speed bound and Vandermonde-normalizer ratio is derived from the
actual finite mixed source data. The smoothing scale and wall are arbitrary. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_uniform_curvature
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
      (∀ j, |x.val j-x₀|≤δ) → ∀ i : Fin (m+1), ∀ ε wall : ℝ, 0<ε →
      (∫⁻ z, ENNReal.ofReal (softAbsoluteCurvature ε (z.val.2 i.succ-wall))
        ∂actualFiniteMixedEqualNormalizedLink R h x) ≤
          C/ENNReal.ofReal (upper x.val i-lower x.val i) := by
  have hlu := hx₀.1.trans hx₀.2
  let c := (x₀+u)/2
  have hxc : x₀∈Ioo l c := ⟨hx₀.1,by dsimp [c]; linarith [hx₀.2]⟩
  have hcu : c<u := by dsimp [c]; linarith [hx₀.2]
  obtain ⟨hbar,hbarM,hAgree,w,hw,hInt,C₀,η,hη,hSeg,hWeight⟩ :=
    exists_actualFiniteMixedEqualLowerTerminalWeight R hxc hcu h hh hPos hH g hDet hg
  obtain ⟨M,hM,hCurv⟩ := exists_actualFiniteMixedEqualNormalizedLink_curvature_terminalWeight_bound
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
  let K : ℝ := 4*4^m
  let C := ((C₀ : ℝ≥0∞)*ENNReal.ofReal M^(m+1))*Q*W*ENNReal.ofReal K
  refine ⟨C,by dsimp [C,Q,K]; finiteness,δ,by dsimp [δ]; positivity,?_⟩
  intro x hx i ε wall hε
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
  have hBound := hCurv x hChart i ε wall hε
  refine hBound.trans ?_
  calc
    _ = ((C₀ : ℝ≥0∞)*ENNReal.ofReal M^(m+1))*ENNReal.ofReal K*
        (∫⁻ z in Ioc l (x.val 0), actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 z*w z)*
        (ENNReal.ofReal (vandermonde x.val / ((m+1).factorial : ℝ)) /
          actualFiniteMixedEqualNormalizer R h x)/ENNReal.ofReal (upper x.val i-lower x.val i) := by
      rw [ENNReal.ofReal_div_of_pos hGap]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ ((C₀ : ℝ≥0∞)*ENNReal.ofReal M^(m+1))*ENNReal.ofReal K*W*Q/
        ENNReal.ofReal (upper x.val i-lower x.val i) := by gcongr
    _ = _ := by dsimp [C]; ac_rfl


/-- Actual moving-contact curvature at either face adjacent to a tail lower
coordinate. It is the literal nonnegative square-root regularizer candidate. -/
def finiteMixedEqualLowerContactCurvature {l u : ℝ} {m : ℕ} (ε : ℝ)
    (upperContact : Bool) (i : Fin (m+1))
    (z : interlacingLiveSet {z : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) | equalInterlaces z.1 z.2}
      (Ioo l u) (Ioo l u)) : ℝ≥0∞ :=
  ENNReal.ofReal (softAbsoluteCurvature ε (z.val.2 i.succ-
    if upperContact=true then z.val.1 i.succ else z.val.1 i.castSucc))

theorem measurable_finiteMixedEqualLowerContactCurvature {l u : ℝ} {m : ℕ}
    (ε : ℝ) (upperContact : Bool) (i : Fin (m+1)) (hε : 0<ε) :
    Measurable (finiteMixedEqualLowerContactCurvature (l := l) (u := u) ε upperContact i) := by
  have hc := (continuous_softAbsoluteCurvature ε hε).measurable.ennreal_ofReal
  have hlo : Measurable (fun z : interlacingLiveSet
      {z : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) | equalInterlaces z.1 z.2}
      (Ioo l u) (Ioo l u) => z.val.2 i.succ) :=
    (measurable_pi_apply i.succ).comp (measurable_snd.comp measurable_subtype_coe)
  have hu (j : Fin (m+2)) : Measurable (fun z : interlacingLiveSet
      {z : (Fin (m+2) → ℝ) × (Fin (m+2) → ℝ) | equalInterlaces z.1 z.2}
      (Ioo l u) (Ioo l u) => z.val.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_subtype_coe)
  cases upperContact
  · exact hc.comp (hlo.sub (hu i.castSucc))
  · exact hc.comp (hlo.sub (hu i.succ))

/-- The actual normalized equal-size link keeps the upper row fixed. -/
theorem ae_actualFiniteMixedEqualNormalizedLink_upper
    {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l<u)
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (x : interiorStrictChamber (Ioo l u) (n+1)) :
    ∀ᵐ z ∂actualFiniteMixedEqualNormalizedLink R h x, z.val.1=x.val := by
  have hSpeedM := measurable_actualPhysicalDualSpeed R
    (show (l+u)/2∈Ioo l u from ⟨by linarith,by linarith⟩) 1
  unfold actualFiniteMixedEqualNormalizedLink
  exact ae_normalizedPhysicalWeightedFibreKernel_upper R.isOpen (isClosed_equalInterlacing (n+1))
    hSpeedM (fun y => actualPhysicalDualSpeed_ne_top y) (hh.comp measurable_liveYProjection) x

/-- Uniform inverse-upper-gap bound for the actual measurable moving-contact
curvature candidate at both physical interlacing faces. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_uniform_contactCurvature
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
      (∀ j, |x.val j-x₀|≤δ) → ∀ i : Fin (m+1), ∀ ε : ℝ, 0<ε → ∀ upperContact : Bool,
      (∫⁻ z, finiteMixedEqualLowerContactCurvature ε upperContact i z
        ∂actualFiniteMixedEqualNormalizedLink R h x) ≤
          C/ENNReal.ofReal (upper x.val i-lower x.val i) := by
  obtain ⟨C,hC,δ,hδ,hBound⟩ := exists_actualFiniteMixedEqualNormalizedLink_uniform_curvature
    A R hx₀ h hh hPos hH g hDet hg hW
  refine ⟨C,hC,δ,hδ,?_⟩
  intro x hx i ε hε upperContact
  have he : (∫⁻ z, finiteMixedEqualLowerContactCurvature ε upperContact i z
      ∂actualFiniteMixedEqualNormalizedLink R h x) =
      ∫⁻ z, ENNReal.ofReal (softAbsoluteCurvature ε (z.val.2 i.succ-
        if upperContact=true then x.val i.succ else x.val i.castSucc))
        ∂actualFiniteMixedEqualNormalizedLink R h x := by
    apply lintegral_congr_ae
    filter_upwards [ae_actualFiniteMixedEqualNormalizedLink_upper R (hx₀.1.trans hx₀.2) h hh x] with z hz
    simp only [finiteMixedEqualLowerContactCurvature,hz]
  rw [he]
  exact hBound x hx i ε _ hε

end Stochastic.ScalarTwoRegularMixedSiegmundFamily
end InterlacingDiffusions
