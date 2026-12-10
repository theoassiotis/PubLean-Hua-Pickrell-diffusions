module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRankedCompactBoundOfSign

/-! The literal equal-size block at a regular reflecting right endpoint.
Its signed density is nonnegative and has the actual killed-dual marginal. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false
set_option Elab.async false
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {wall : ℝ} {W : ScalarOneWallExhaustion I false wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀ = ⊤)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

variable {n : ℕ}

local notation "Pair" => (Fin n → ℝ) × (Fin n → ℝ)
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "rank" => fun (i j : Fin n) => if i.val < j.val then (1 : ℝ) else 0
local notation "hEnd" => (Or.inr hN)

/-- The equal-size block Borel kernel carries the closed right reflecting
primal state and strictly interior live lower states. -/
def actualEqualRightRegularBlockKernel (t : ScalarPositiveTime) : Kernel Live Live :=
  F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v weak
    (isClosed_equalInterlacing n) rank t

local notation "K" => F.actualEqualRightRegularBlockKernel (n := n) G R D hNull hc hk L hb hρ hNoise u v

include q₀ huv hN in
/-- Every right-regular equal-size row is the literal terminal density. -/
theorem map_actualEqualRightRegularBlockKernel_apply (t : ScalarPositiveTime) (z : Live) :
    Measure.map (Subtype.val : Live → Pair) (K t z) =
      (terminalInterlacingVolume weak I).withDensity (fun w => ENNReal.ofReal
        (BlockFormula.equalDensity (p t.val u v) (F.absorbedRealCDF t.val)
          (phat t.val) mhat z.val.1 w.1 z.val.2 w.2)) := by
  simpa only [actualEqualRightRegularBlockKernel,BlockFormula.equalDensity_eq_diffusionBlockDensity]
    using F.map_actualOneWallBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd weak (isClosed_equalInterlacing n) rank t z

include q₀ huv hN in
/-- The literal kernel projects to the actual dual collision-killed law. -/
theorem map_snd_actualEqualRightRegularBlockKernel_apply (t : ScalarPositiveTime) (z : Live) :
    Measure.map (fun w : Live => w.val.2) (K t z) =
      actualLifetimeRegularKMMeasure G R.dual hNull hc hkhat t.val z.val.2 := by
  rw [show (fun w : Live => w.val.2) = Prod.snd ∘ Subtype.val from rfl,
    ← Measure.map_map measurable_snd measurable_subtype_coe,
    F.map_actualEqualRightRegularBlockKernel_apply G R D hNull hc hk L hb hρ hNoise q₀ u v huv hN t z]
  exact (F.actualUpperWallEqualDensity_terminal_marginal G R D hNull hc hk L hb hρ hNoise
    u v q₀ huv hEnd t.property z.val.1 z.val.2 z.property.2.2.1 z.property.2.2.2 z.property.1).1

include q₀ huv hN in
theorem actualEqualRightRegularBlockKernel_apply_univ_le_one (t : ScalarPositiveTime) (z : Live) :
    K t z univ ≤ 1 := by
  have h := F.map_snd_actualEqualRightRegularBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hN t z
  have he := congrArg (fun μ : Measure (Fin n → ℝ) => μ univ) h
  have hl : Measurable (fun w : Live => w.val.2) := measurable_snd.comp measurable_subtype_coe
  rw [Measure.map_apply hl MeasurableSet.univ,preimage_univ] at he
  rw [he]
  exact (actualLifetimeRegularKMMeasure_properties G R.dual hNull hc hkhat z.val.2
    z.property.2.2.2 (monotone_equalInterlaces_Y z.property.1) t.val t.property).1

include q₀ huv hN in
theorem actualEqualRightRegularBlockKernel_isFinite (t : ScalarPositiveTime) : IsFiniteKernel (K t) :=
  ⟨⟨1, ENNReal.one_lt_top, F.actualEqualRightRegularBlockKernel_apply_univ_le_one G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN t⟩⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
