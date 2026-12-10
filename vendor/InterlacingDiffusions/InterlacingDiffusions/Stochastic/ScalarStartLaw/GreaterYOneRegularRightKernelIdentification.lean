module

public import InterlacingDiffusions.Kernel.ConditionalProductMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightAmbientBlockKernel

/-! Interior box tests identify the literal one-right-wall source kernel
at fixed starts and on earlier-filtration events. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open OneWallLifetimeKernelFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample-B₀ s sample) inferInstance) (ℱ₀ s) P₀}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (Y : OneWallLifetimeKernelFamily a d W hB₀ ℱ₀ hBa₀ hind₀)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v (greaterYRankStep n)
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
theorem absorbingRightBlockDensity_continuousOn_terminal {t : ℝ} (ht : 0 < t)
    (w : Idx → ℝ) (hw : ∀ i, w i ∈ insert wall I) : ContinuousOn (raw t w) O := by
  let z (p : O) (i : Idx) : I :=
    ⟨p.val i,rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) p.property i⟩
  have hz : Continuous z := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_absorbingRightBlockDensity_comp X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
      (greaterYRankStep n) (fun _ : O => t) (fun _ => w) z continuous_const continuous_const hz
      (fun _ => ht) (fun _ => hw))

include D hd q₀ huv hEnd in
theorem absorbingRightBlockDensity_nonneg_on_ranked {t : ℝ≥0} (ht : 0 < t)
    {w z : Idx → ℝ} (hw : w ∈ Live) (hz : z ∈ O) : 0 ≤ raw t w z := by
  let x (i : Fin n) := w (.inl i)
  let y (i : Fin (n+1)) := w (.inr i)
  let xp (i : Fin n) := z (.inl i)
  let yp (i : Fin (n+1)) := z (.inr i)
  have hw' : Sum.elim x y = w := by funext i; cases i <;> rfl
  have hz' : Sum.elim xp yp = z := by funext i; cases i <;> rfl
  rw [← hw',← hz']
  apply absorbingRightBlockDensity_nonneg_weak X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
    ht x xp y yp (fun i => hw.2.2 (.inl i))
    (fun i => rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz (.inl i))
    (fun i => hw.2.2 (.inr i))
    (fun i => rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz (.inr i))
    (monotone_greaterYFlowRankEquiv hw.1)
  rw [hz']
  exact hz.1

include D hd q₀ huv hEnd in
/-- Signed integration of a test supported on a strict terminal box is
the same literal determinant integral as in the stopped equation. -/
theorem absorbingRight_ambientBlock_integral_box
    {t : ℝ≥0} (ht : 0 < t) {w : Idx → ℝ} (hw : w ∈ Live)
    {lo hi : Idx → ℝ} (hBox : Icc lo hi ⊆ O)
    (g : (Idx → ℝ) → ℝ) (hg : ∀ z ∉ Icc lo hi, g z = 0) :
    (∫ z, g z ∂K t w) = ∫ z in Icc lo hi, g z * raw t w z := by
  have heq := actualGreaterYOneRegularRightAmbientBlockKernel_apply X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd ht hw
  let box := Icc lo hi
  have hmBox : MeasurableSet box := measurableSet_Icc
  have hRestrict : (volume.restrict O).restrict box = (volume : Measure (Idx → ℝ)).restrict box := by
    rw [Measure.restrict_restrict hmBox,inter_eq_left.mpr hBox]
  have hCont := (absorbingRightBlockDensity_continuousOn_terminal X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd (NNReal.coe_pos.mpr ht) w hw.2.2).mono hBox
  have hm : AEMeasurable (fun z => ENNReal.ofReal (raw t w z)) ((volume.restrict O).restrict box) := by
    rw [hRestrict]
    exact (hCont.aemeasurable hmBox).ennreal_ofReal
  calc
    _ = ∫ z in box, g z ∂K t w := (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = ∫ z in box, (ENNReal.ofReal (raw t w z)).toReal • g z ∂volume.restrict O := by
      rw [heq]
      exact setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g hmBox
    _ = ∫ z in box, g z * raw t w z := by
      rw [hRestrict]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hmBox] with z hz
      rw [ENNReal.toReal_ofReal (absorbingRightBlockDensity_nonneg_on_ranked X Y G R R' D D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hEnd ht hw (hBox hz)),smul_eq_mul,mul_comm]

local notation "prodTest" => fun (f : Idx → ℝ → ℝ) (z : Idx → ℝ) => ∏ i, f i (z i)

include D hd q₀ huv hEnd in
/-- Fixed-start identification from terminal box products. The finite
measure and its strict terminal support are explicit inputs. -/
theorem measure_eq_absorbingRight_ambientBlockKernel_of_products
    {t : ℝ≥0} (ht : 0 < t) {w : Idx → ℝ} (hw : w ∈ Live)
    (μ : Measure (Idx → ℝ)) [IsFiniteMeasure μ] (hSupp : ∀ᵐ z ∂μ, z ∈ O)
    (hTest : ∀ lo hi : Idx → ℝ, (∀ i, lo i < hi i) → Icc lo hi ⊆ O →
      ∀ f : Idx → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) →
        (∫ z, prodTest f z ∂μ) = ∫ z in Icc lo hi, prodTest f z * raw t w z) :
    μ = K t w := by
  rw [actualGreaterYOneRegularRightAmbientBlockKernel_apply X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd ht hw]
  have h := measure_eq_withDensity_of_smooth_products_inside_open μ volume
    (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen) hSupp (raw t w)
    (absorbingRightBlockDensity_continuousOn_terminal X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd (NNReal.coe_pos.mpr ht) w hw.2.2)
    (by simpa only [mul_comm] using hTest)
  exact h.2

include D hd q₀ huv hEnd in
/-- Conditional identification from signed smooth-product tests on
earlier events and strict live terminal support. -/
theorem measure_map_restrict_eq_absorbingRight_ambientBlockKernel_bind_of_products
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Zs Zt : Ω → (Idx → ℝ)) (hZs : Measurable Zs) (hZt : Measurable Zt)
    (A B : Set Ω) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hLive : ∀ᵐ ω ∂P.restrict A, Zs ω ∈ Live) (hSupp : ∀ᵐ ω ∂P.restrict B, Zt ω ∈ O)
    (hBound : ∀ w ∈ Live, K Δ w univ ≤ 1)
    (hTest : ∀ lo hi : Idx → ℝ, (∀ i, lo i < hi i) → Icc lo hi ⊆ O →
      ∀ f : Idx → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) →
        (∫ ω in B, prodTest f (Zt ω) ∂P) =
          ∫ ω in A, (∫ z in Icc lo hi, prodTest f z * raw Δ (Zs ω) z) ∂P) :
    (P.restrict B).map Zt = ((P.restrict A).map Zs).bind (K Δ) := by
  have hMass (w : Idx → ℝ) : K Δ w univ ≤ 1 := by
    by_cases hw : w ∈ Live
    · exact hBound w hw
    · rw [actualGreaterYOneRegularRightAmbientBlockKernel_apply_of_notMem X Y G R R' D D' hd
        hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hΔ hw]
      exact zero_le
  let _ : IsFiniteKernel (K Δ) := ⟨⟨1,ENNReal.one_lt_top,hMass⟩⟩
  change _ = (K Δ ∘ₖ Kernel.const Unit ((P.restrict A).map Zs)) ()
  apply measure_map_restrict_eq_kernelComp_of_smooth_products P Zs Zt hZs hZt A B _ rfl (K Δ)
    (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen) hSupp
    (actualGreaterYOneRegularRightAmbientBlockKernel_apply_terminalCompl X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hΔ)
  intro lo hi hlt hBox f hf hfS
  have hzero (z : Idx → ℝ) (hz : z ∉ Icc lo hi) : prodTest f z = 0 := by
    obtain ⟨i,hi'⟩ : ∃ i, z i ∉ Icc (lo i) (hi i) := by
      by_contra! h
      exact hz ⟨fun i => (h i).1,fun i => (h i).2⟩
    have hfzero : f i (z i) = 0 := by
      by_contra h
      exact hi' (hfS i (subset_tsupport _ h))
    exact Finset.prod_eq_zero (f := fun j => f j (z j)) (Finset.mem_univ i) hfzero
  refine (hTest lo hi hlt hBox f hf hfS).trans ?_
  apply integral_congr_ae
  filter_upwards [hLive] with ω hω
  exact (absorbingRight_ambientBlock_integral_box X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd hΔ hω hBox (prodTest f) hzero).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
