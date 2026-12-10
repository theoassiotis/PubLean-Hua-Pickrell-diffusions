module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightInteriorKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightWeightedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYNormalizedKernel

/-! The weighted source intertwining on interior observation carriers. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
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
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => greaterYOneRegularRightPairState (n+1) I wall
local notation "PairI" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "iP" => greaterYOneRegularRightInteriorPairInclusion (n := n+1) (I := I) (wall := wall)
local notation "hP" => measurableEmbedding_greaterYOneRegularRightInteriorPairInclusion (n := n+1) (wall := wall) R.isOpen
local notation "Λ" => physicalWeightedFibreKernel R.isOpen (isClosed_greaterYInterlacing (n+1))
  (actualPhysicalDualSpeed I a b c k)
local notation "Λc" => actualGreaterYOneRegularRightWeightedLink (n := n) R c k wall
local notation "KX" => actualFellerKMKernel (n := n+1) X R hNull hc hk
local notation "Qc" => actualGreaterYOneRegularRightPairKernel (n := n+1) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v
local notation "Qi" => actualGreaterYOneRegularRightInteriorPairKernel (n := n+1) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
/-- The literal full-fibre intertwining on the same interior state spaces
as the paper's eigenfunctions and normalizing integrals. -/
theorem actualGreaterYOneRegularRightInteriorWeightedLink_intertwining (t : ℝ≥0) :
    Λ ∘ₖ KX t = Qi t ∘ₖ Λ := by
  let inc : Kernel PairI Pair := Kernel.deterministic iP (hP).measurable
  have hQ : inc ∘ₖ Qi t = Qc t ∘ₖ inc :=
    deterministic_comp_kernelOnEmbeddedCarrier hP (Qc t)
      (actualGreaterYOneRegularRightPairKernel_supportsInterior X Y G R R' D D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hEnd t)
  have hΛ : inc ∘ₖ Λ = Λc := rfl
  have hC := actualGreaterYOneRegularRightWeightedLink_intertwining (n := n) X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  have he : inc ∘ₖ (Λ ∘ₖ KX t) = inc ∘ₖ (Qi t ∘ₖ Λ) := by
    simp only [← Kernel.comp_assoc,hC,hQ,Kernel.comp_assoc (Qc t) inc,hΛ]
  ext1 x
  apply (hP).map_injective
  have hMeasure := congrArg (fun K : Kernel Upper Pair => K x) he
  simpa only [inc,Kernel.deterministic_comp_eq_map,Kernel.map_apply _ (hP).measurable] using hMeasure

/-- Adding a physical endpoint to the initial fibre leaves its Lebesgue
reference measure unchanged. -/
theorem restrict_greaterYInitialFibre_insert_eq {m : ℕ} (x : Fin m → ℝ) (w : ℝ) :
    volume.restrict (greaterYInitialFibre (insert w I) x) =
      volume.restrict (greaterYInitialFibre I x) := by
  apply Measure.restrict_congr_set
  rw [volume_pi]
  have hA : ∀ᵐ y ∂Measure.pi (fun _ : Fin (m+1) => (volume : Measure ℝ)), ∀ i, y i ≠ w :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin (m+1) => (volume : Measure ℝ)) i w
  filter_upwards [hA] with y hy
  change (greaterYInterlaces x y ∧ ∀ i, y i ∈ insert w I) =
    (greaterYInterlaces x y ∧ ∀ i, y i ∈ I)
  apply propext
  exact and_congr_right fun _ =>
    ⟨fun hz i => (mem_insert_iff.mp (hz i)).resolve_left (hy i),fun hz i => mem_insert_of_mem w (hz i)⟩

include hc hk in
/-- The Doob normalizer is the literal integral over the full physical
initial fibre, with the original speed product. -/
theorem actualGreaterYOneRegularRightNormalizer_eq_fullFibre
    (h : interiorStrictChamber I (n+2) → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : (Fin (n+2) → ℝ) → ℝ≥0∞, Measurable hbar ∧
      (∀ y : interiorStrictChamber I (n+2), hbar y.val = h y) ∧
      ∀ x : Upper, actualGreaterYNormalizer (n := n) (c := c) (k := k) R h x =
        ∫⁻ y in greaterYInitialFibre (insert wall I) x.val,
          ENNReal.ofReal (∏ i, scalarScaleDensity a b c k (y i)) * hbar y := by
  obtain ⟨hbar,hm,hEq,hInt⟩ := actualGreaterYNormalizer_eq_lintegral (n := n) R hc hk h hh
  refine ⟨hbar,hm,hEq,fun x => ?_⟩
  rw [restrict_greaterYInitialFibre_insert_eq]
  exact hInt x

end InterlacingDiffusions.Stochastic.ScalarStartLaw
