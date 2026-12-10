module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerTypedYProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYTerminalMarginal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYConservativeCDF

/-! The typed Borel block for the opposite unequal orientation and its
projection onto the collision-killed lower row. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (hv : v ∈ I)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k



variable {n : ℕ}
local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "S" => GreaterYInitialLive I n
local notation "μ" => interlacingLiveVolume weak I I

/-- The literal positive-time determinant and time-zero identity in
the orientation with an extra lower coordinate. -/
def actualGreaterYFellerBlockKernel (t : ℝ≥0) : Kernel S S :=
  actualFellerBlockKernel F G R hNull hc hk weak (greaterYRankStep n) (isClosed_greaterYInterlacing n) t

local notation "Q" => actualGreaterYFellerBlockKernel (n := n) F G R hNull hc hk
local notation "q" => actualFellerBlockDensity F G R hNull hc hk weak (greaterYRankStep n)
local notation "Π" => liveYProjectionKernel weak I I
local notation "Kh" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd_pos

include hv in
/-- Fixed-positive-time joint continuity includes every weak
interlacing contact at the start. -/
theorem continuous_actualGreaterYFellerBlockDensity
    (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    Continuous (uncurry (q t)) := by
  let e (i : Fin n ⊕ Fin (n+1)) (z : S) := Sum.elim z.val.1 z.val.2 i
  have he (i : Fin n ⊕ Fin (n+1)) : Continuous (e i) := by
    cases i with
    | inl i => exact (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    | inr i => exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have hm (i : Fin n ⊕ Fin (n+1)) (z : S) : e i z ∈ I := by
    cases i with
    | inl i => exact z.property.2.2.1 i
    | inr i => exact z.property.2.2.2 i
  let E (i j : Fin n ⊕ Fin (n+1)) (z : S × S) := (e i z.1,e j z.2)
  have hE (i j) : Continuous (E i j) :=
    ((he i).comp continuous_fst).prodMk ((he j).comp continuous_snd)
  have hEI (i j) (z : S × S) : E i j z ∈ I ×ˢ I := ⟨hm i z.1,hm j z.2⟩
  have hCDF := F.continuousOn_absorbedRealCDF_of_both_primalN G R hNull hc hk hv hL hU
  have hCDF' : ContinuousOn (uncurry (F.absorbedRealCDF t)) (I ×ˢ I) := by
    let f (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((t,z.1),z.2)
    have hf : Continuous f := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact (hCDF.comp hf.continuousOn (fun z hz => ⟨⟨NNReal.coe_pos.mpr ht,hz.1⟩,hz.2⟩)).congr
      (fun _ _ => by simp only [f,uncurry,Function.comp_apply,Real.toNNReal_coe])
  change Continuous (fun z : S × S => (diffusionBlockMatrix (greaterYRankStep n)
    (p t) (F.absorbedRealCDF t) (phat t) mhat z.1.val.1 z.2.val.1 z.1.val.2 z.2.val.2).det)
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact (actualLifetimeRegularDensity_continuousOn_pair F R hNull hc hk ht).comp_continuous
      (hE (.inl i) (.inl j)) (hEI (.inl i) (.inl j))
  · have hC := hCDF'.comp_continuous (hE (.inl i) (.inr j)) (hEI (.inl i) (.inr j))
    have hS : Continuous (fun z : S × S => mhat (e (.inr j) z.2)) :=
      (R.scaleDensity_continuousOn hc k).comp_continuous ((he (.inr j)).comp continuous_snd) (fun z => hm (.inr j) z.2)
    exact hS.mul (hC.sub continuous_const)
  · have hC := (actualLifetimeRegularDensity_start_deriv_continuousOn_pair F R hNull hc hk ht).comp_continuous
      (hE (.inr i) (.inl j)) (hEI (.inr i) (.inl j))
    have hS : Continuous (fun z : S × S => mhat (e (.inr i) z.1)) :=
      (R.scaleDensity_continuousOn hc k).comp_continuous ((he (.inr i)).comp continuous_fst) (fun z => hm (.inr i) z.1)
    exact (hS.inv₀ (fun z => (scalarScaleDensity_pos a b c hk _).ne')).neg.mul hC
  · exact (actualLifetimeRegularDensity_continuousOn_pair G R.dual hNull hc kd_pos ht).comp_continuous
      (hE (.inr i) (.inr j)) (hEI (.inr i) (.inr j))

@[simp] theorem actualGreaterYFellerBlockKernel_zero : Q 0 = Kernel.id :=
  actualFellerBlockKernel_zero F G R hNull hc hk weak _ (isClosed_greaterYInterlacing n)

include hv in
theorem actualGreaterYFellerBlockKernel_apply
    (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (z : S) :
    Q t z = (μ).withDensity (fun z' => ENNReal.ofReal (q t z z')) := by
  let _ : SFinite μ := liveVolume_sFinite R weak (isClosed_greaterYInterlacing n)
  have hm : Measurable (uncurry (fun u v => ENNReal.ofReal (q t u v))) :=
    ENNReal.measurable_ofReal.comp (continuous_actualGreaterYFellerBlockDensity F G R
      hNull hc hk hv hL hU ht).measurable
  simpa only [actualGreaterYFellerBlockKernel,actualFellerBlockKernel,ite_eq_right ht.ne'] using
    (densityKernel_apply μ hm z)

include hv in
/-- The actual lower projection (23) on strict interior observations,
with its untransformed scalar Karlin–McGregor kernel. -/
theorem actualGreaterYFellerBlockKernel_project_y
    (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (t : ℝ≥0) : Π ∘ₖ Q t = Kh t ∘ₖ Π := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYFellerBlockKernel_zero,actualFellerKMKernel_zero,Kernel.comp_id,Kernel.id_comp]
  apply liveYProjectionKernel_comp_eq_of_ambient_map R.isOpen
  intro z
  let d (z' : (Fin n → ℝ) × (Fin (n+1) → ℝ)) := ENNReal.ofReal
    (diffusionBlockDensity (greaterYRankStep n) (p t) (F.absorbedRealCDF t)
      (phat t) mhat z.val.1 z'.1 z.val.2 z'.2)
  rw [actualGreaterYFellerBlockKernel_apply F G R hNull hc hk hv hL hU ht z]
  change Measure.map (Prod.snd ∘ (Subtype.val : S → _))
      ((μ).withDensity (fun z' => d z'.val)) = _
  rw [← Measure.map_map measurable_snd measurable_subtype_coe,
    map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume (isClosed_greaterYInterlacing n) R.isOpen d]
  exact (actual_absorbedGreaterYDensity_terminal_marginal_of_nonregular F G R hNull hc hk hv
    (Or.inr hL) (Or.inr hU) ht z.val.1 z.val.2 z.property.2.2.1 z.property.2.2.2 z.property.1).1.trans
    (actualFellerKMKernel_map G R.dual hNull hc kd_pos ht (liveYProjection z)).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
