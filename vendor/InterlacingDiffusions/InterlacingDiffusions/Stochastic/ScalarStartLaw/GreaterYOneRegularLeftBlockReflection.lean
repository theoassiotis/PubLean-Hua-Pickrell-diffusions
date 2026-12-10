module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftScalarKernels
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRows

/-! The literal greater-Y absorbing-left determinant is the pullback of
the literal absorbing-right determinant, including closed start rows. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}
  {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-c)}
  {Wᵣ : ScalarOneWallExhaustion ((fun z : ℝ => -z) ⁻¹' I) false (-wall)}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (Xᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => -b (-z)) Eᵣ
    hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Yᵣ : OneWallLifetimeKernelFamily (fun z => a (-z)) (fun z => -d (-z)) Wᵣ
    hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Gᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => deriv (fun y => a (-y)) z-(-d (-z)))
    Eᵣ hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (uᵣ vᵣ : ↑((fun z : ℝ => -z) ⁻¹' I : Set ℝ)) (huvᵣ : uᵣ.val < vᵣ.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property
local notation "hbᵣ" => lipschitzOnWith_reflectSpace hb
local notation "hNoiseᵣ" => scalarNoiseBound_reflectSpace hNoise
local notation "Dᵣ'" => ScalarRegularEndpointLimits.reflectSpace R' D'
local notation "kD" => 1/(a c*k)
local notation "hkD" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "m₀" => scalarScaleDensity a b c k
local notation "mᵣ" => scalarScaleDensity aᵣ bᵣ (-c) k
local notation "p₀" => fun (t x z : ℝ) => actualLifetimeRegularDensity X R hNull hc hk t.toNNReal x z
local notation "pᵣ" => fun (t x z : ℝ) =>
  actualLifetimeRegularDensity Xᵣ R.reflectSpace hNull hcᵣ hk t.toNNReal x z
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "Fᵣ" => fun (t x z : ℝ) => Xᵣ.absorbedRealCDF t.toNNReal x z
local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "Cᵣ" => absorbingRightBlockC Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ'
  hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ
local notation "D₀" => fun (t x z : ℝ) =>
  Y.averagedDensity G hNull R' D' L hb hρ hNoise hc hkD t.toNNReal u v x z
local notation "Dᵣ" => fun (t x z : ℝ) =>
  Yᵣ.averagedDensity Gᵣ hNull R'.reflectSpace Dᵣ' L hbᵣ hρ hNoiseᵣ hcᵣ
    (one_div_pos.mpr (mul_pos (R.reflectSpace.positive (-c) hcᵣ) hk)) t.toNNReal uᵣ vᵣ x z

/-- The literal absorbing-left greater-Y determinant in block coordinate order. -/
def absorbingGreaterYLeftBlockDensity {n : ℕ} (t : ℝ)
    (x z : (Fin n ⊕ Fin (n+1)) → ℝ) : ℝ :=
  (closedProductBlockMatrix (greaterYRankStep n) p₀ F₀ C₀ D₀ m₀ t x z).det

include hd q₀ huv huvᵣ hEnd in
/-- The literal dual block density carries over, keeping terminal
Lebesgue normalization at both interior and reflecting-wall starts. -/
theorem absorbingGreaterYBlockD_reflectSpace {t x : ℝ} (ht : 0 < t) (hx : x ∈ insert wall I)
    (z : I) : Dᵣ t (-x) (-z.val) = D₀ t x z.val := by
  have hEndD := regularAbsorbingLeft_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
  have hD := oneWallAveragedDensity_reflectSpace_right_of_left Y G Yᵣ Gᵣ R' D' hNull hc hkD
    L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hEndD (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ z
  convert hD using 2
  simp only [neg_neg]

include X D hd q₀ huv huvᵣ hEnd in
/-- The negative terminal derivative in the C entry is exact on the
whole physical start carrier, including the reflecting wall. -/
theorem absorbingGreaterYBlockC_reflectSpace {t x : ℝ} (ht : 0 < t) (hx : x ∈ insert wall I)
    (z : I) : Cᵣ t (-x) (-z.val) = -C₀ t x z.val := by
  obtain ⟨J,_,hJ,_⟩ := exists_regularAbsorbingLeft_CEntry_closed_jets_of_normalized_D
    X Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hEnd D
  have hDeriv := hJ z t ht x hx
  have hNear : (fun w => Dᵣ t (-x) w / mᵣ w) =ᶠ[𝓝 (-z.val)]
      (fun w => D₀ t x (-w) / m₀ (-w)) := by
    filter_upwards [R.reflectSpace.isOpen.mem_nhds (reflectedScalarStart z).property] with w hw
    let wz : I := ⟨-w, hw⟩
    have hD₀ := absorbingGreaterYBlockD_reflectSpace Y G Yᵣ Gᵣ R R' D' hd hNull hc hk L hb hρ hNoise
      q₀ u v huv uᵣ vᵣ huvᵣ hEnd ht hx wz
    change Dᵣ t (-x) (-(-w)) = D₀ t x (-w) at hD₀
    simp only [neg_neg] at hD₀
    simp only [scalarScaleDensity_reflectSpace,neg_neg]
    exact congrArg (fun s => s / m₀ (-w)) hD₀
  exact hNear.deriv_eq.trans (deriv_normalizedD_reverseNegate (D₀ t) m₀ x z.val hDeriv.differentiableAt)

include D hd q₀ huv huvᵣ hEnd in
/-- Reflection with reversal inside the two level rows transfers the
entire literal determinant under the exact greater-Y rank convention. -/
theorem absorbingGreaterYBlock_det_reflectSpace {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x z : (Fin n ⊕ Fin (n+1)) → ℝ) (hx : ∀ i, x i ∈ insert wall I) (hz : ∀ i, z i ∈ I) :
    (closedProductBlockMatrix (greaterYRankStep n) pᵣ Fᵣ Cᵣ Dᵣ mᵣ t
      (reverseNegateCoordinates (greaterYReverseEquiv n) x)
      (reverseNegateCoordinates (greaterYReverseEquiv n) z)).det =
      (closedProductBlockMatrix (greaterYRankStep n) p₀ F₀ C₀ D₀ m₀ t x z).det := by
  let e := greaterYReverseEquiv n
  rw [← closedGreaterYBlock_det_reverseNegate p₀ F₀ C₀ D₀ m₀ t x z]
  congr 1
  ext i j
  have hA := actualLifetimeRegularDensity_reflectSpace X Xᵣ R hNull hc hk
    (Real.toNNReal_pos.mpr ht) (x (e i)) ⟨z (e j),hz (e j)⟩
  have hB₀ := absorbingPrimalCDF_reflectSpace X Xᵣ R hNull D (Real.toNNReal_pos.mpr ht)
    (hx (e i)) ⟨z (e j),hz (e j)⟩
  have hC₀ := absorbingGreaterYBlockC_reflectSpace X Y G Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise
    q₀ u v huv uᵣ vᵣ huvᵣ hEnd ht (hx (e i)) ⟨z (e j),hz (e j)⟩
  have hD₀ := absorbingGreaterYBlockD_reflectSpace Y G Yᵣ Gᵣ R R' D' hd hNull hc hk L hb hρ hNoise
    q₀ u v huv uᵣ vᵣ huvᵣ hEnd ht (hx (e i)) ⟨z (e j),hz (e j)⟩
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change pᵣ t (-x (e (.inl i))) (-z (e (.inl j))) =
        p₀ t (-(-x (e (.inl i)))) (-(-z (e (.inl j))))
      simpa only [neg_neg] using hA
    | inr j =>
      change mᵣ (-z (e (.inr j))) * (Fᵣ t (-x (e (.inl i))) (-z (e (.inr j))) - greaterYRankStep n i j) =
        m₀ (-(-z (e (.inr j)))) * (1-F₀ t (-(-x (e (.inl i)))) (-(-z (e (.inr j)))) - greaterYRankStep n i j)
      simp only [scalarScaleDensity_reflectSpace,neg_neg]
      rw [Real.coe_toNNReal _ ht.le] at hB₀
      exact congrArg (fun v => m₀ (z (e (.inr j))) * (v - greaterYRankStep n i j)) hB₀
  | inr i =>
    cases j with
    | inl j =>
      change Cᵣ t (-x (e (.inr i))) (-z (e (.inl j))) =
        -C₀ t (-(-x (e (.inr i)))) (-(-z (e (.inl j))))
      simp only [neg_neg]
      exact hC₀
    | inr j =>
      change Dᵣ t (-x (e (.inr i))) (-z (e (.inr j))) =
        D₀ t (-(-x (e (.inr i)))) (-(-z (e (.inr j))))
      simp only [neg_neg]
      simpa only [neg_neg] using hD₀

end InterlacingDiffusions.Stochastic.ScalarStartLaw
