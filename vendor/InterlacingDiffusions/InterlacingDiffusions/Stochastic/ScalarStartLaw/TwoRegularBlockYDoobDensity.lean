module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockYDoob
public import InterlacingDiffusions.Kernel.IndependentTilt

/-! The source density of the normalized joint transition on the two-wall
physical terminal chamber. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)
  {n : ℕ}

local notation "Interior" => Ioo l u
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin n → ℝ)
local notation "weak" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "rank" => (fun i j => if i.val ≤ j.val then (1 : ℝ) else 0)
local notation "hw" => isClosed_unequalInterlacing n
local notation "Y" => interiorStrictChamber Interior n
local notation "Live" => twoRegularUnequalBlockLiveSet l u n
local notation "Terminal" => interlacingLiveSet weak Interior Interior
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1
local notation "Qh" => F.actualTwoRegularUnequalYDoobKernel (n := n) hlu hNull Lb hb R G hc
local notation "Qw" => F.actualTwoRegularUnequalSemigroupKernel (n := n) hlu hNull Lb hb R G hc

/-- In ambient coordinates the actual positive-time joint Doob row is the
original determinant times the source's lower-eigenfunction density factor. -/
theorem map_actualTwoRegularUnequalYDoobKernel_apply_pos
    {t : ℝ≥0} (ht : 0 < t) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hbar : (Fin n → ℝ) → ℝ≥0∞) (hbarM : Measurable hbar)
    (hbarH : ∀ y : Y, hbar y.val = h y) (z : Live) :
    Measure.map (Subtype.val : Live → Pair) (Qh t (fellerDoobEigenvalue rate t) h z) =
      (terminalInterlacingVolume weak Interior).withDensity (fun z' =>
        ENNReal.ofReal (BlockFormula.unequalDensity (p t) (Q t) (phat t) mhat
          z.val.1 z'.1 z.val.2 z'.2) *
        (ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * hbar z'.2 / h (liveYProjection z))) := by
  let g (z' : Pair) := ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * hbar z'.2 / h (liveYProjection z)
  have hg : Measurable g := (measurable_const.mul (hbarM.comp measurable_snd)).div_const _
  have hG : (fun z' : Live => ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) *
      h (liveYProjection z') / h (liveYProjection z)) = g ∘ Subtype.val := by
    funext z'
    change _ = ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * hbar z'.val.2 / h (liveYProjection z)
    rw [← hbarH (liveYProjection z')]
    rfl
  let ν := terminalInterlacingVolume weak Interior
  let D (z' : Pair) := F.actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weak rank ⟨t,ht⟩ z z'
  have hD : Measurable D := (F.measurable_actualTwoRegularBlockTerminalDensity
    hlu hNull Lb hb R G hc weak hw rank ⟨t,ht⟩).of_uncurry_left
  have hC : ∀ᵐ z' ∂ν, z' ∈ Terminal := ae_restrict_mem
    (interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
  have hEq : ∀ᵐ z' ∂ν, D z' = ENNReal.ofReal (BlockFormula.unequalDensity
      (p t) (Q t) (phat t) mhat z.val.1 z'.1 z.val.2 z'.2) := by
    filter_upwards [hC] with z' hz'
    simp only [D,actualTwoRegularBlockTerminalDensity,indicator_of_mem hz',
      BlockFormula.unequalDensity_eq_diffusionBlockDensity]
  have hMap : Measure.map (Subtype.val : Live → Pair) (Qw t z) = ν.withDensity D := by
    rw [F.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull Lb hb R G hc t ht,
      F.map_actualTwoRegularUnequalBlockKernel_apply hlu hNull Lb hb R G hc ⟨t,ht⟩ z]
    exact withDensity_congr_ae (hEq.mono (fun _ he => he.symm))
  rw [F.actualTwoRegularUnequalYDoobKernel_apply hlu hNull Lb hb R G hc t rate h hh,
    hG,map_withDensity_observable _ _ _ measurable_subtype_coe hg,hMap,← withDensity_mul _ hD hg]
  exact withDensity_congr_ae (hEq.mono (fun z' hz' => congrArg (fun v => v * g z') hz'))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
