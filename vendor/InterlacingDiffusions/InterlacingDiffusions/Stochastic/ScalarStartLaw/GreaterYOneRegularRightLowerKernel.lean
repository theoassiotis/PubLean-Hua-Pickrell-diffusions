module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightLowerLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperRestart

/-! The literal lower determinant semigroup for the greater-Y
absorbing-right case, on the strict half-closed chamber. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
open GreaterYOneRegularRightStage

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {A : ℝ≥0 → Ξ → ℝ} {hA : IsBrownianReal A Q} {𝒢 : Filtration ℝ≥0 mΞ}
  {hAa : StronglyAdapted 𝒢 A}
  {hindA : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A t ω - A s ω) inferInstance) (𝒢 s) Q}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (F : OneWallLifetimeKernelFamily a d W hA 𝒢 hAa hindA)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hA 𝒢 hAa hindA)
  (R : ScalarDiffusionRegularOn a b I) (Rd : ScalarDiffusionRegularOn a d I)
  (Dd : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "kDualPos" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "hEnd" => Or.inl (regularAbsorbing_oneWall_dual_oppositeSigma
  (isLower := false) R Rd hd hc hk q₀ hN)
local notation "pd" => F.averagedDensity G hNullA Rd Dd L hbd hρ hNoise hc kDualPos

variable {n : ℕ}
local notation "Lower" => interiorStrictChamber (insert wall I) (n+1)
local notation "LowerInterior" => interiorStrictChamber I (n+1)
local notation "Row" => Fin (n+1) → ℝ

/-- The all-time lower Karlin–McGregor kernel. The positive-time row
uses the actual reflecting dual density and retains physical wall starts. -/
abbrev actualRegularAbsorbingRightLowerKernel : ℝ≥0 → Kernel Lower Lower :=
  F.actualOneWallUpperKernel G Rd Dd hNullA hc kDualPos L hbd hρ hNoise u v

local notation "K" => F.actualRegularAbsorbingRightLowerKernel (n := n) G R Rd Dd hNullA hc hk L hbd hρ hNoise u v
local notation "Kₐ" => F.actualOneWallUpperAmbientKernel (m := n+1) G Rd Dd hNullA hc kDualPos L hbd hρ hNoise u v

include hd huv hN in
/-- The positive-time source row is absolutely continuous on the
strict interior with the actual D-block determinant and no wall atom. -/
theorem map_actualRegularAbsorbingRightLowerKernel_pos {t : ℝ≥0} (ht : 0 < t) (x : Lower) :
    Measure.map Subtype.val (K t x) =
      ((volume : Measure Row).restrict LowerInterior).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (pd t u v) x.val y)) :=
  F.map_actualOneWallUpperKernel_pos G Rd Dd hNullA hc kDualPos L hbd hρ hNoise u v q₀ huv hEnd ht x

include hd huv hN in
/-- The lower determinant transition has mass at most one. -/
theorem actualRegularAbsorbingRightLowerKernel_mass_le_one (t : ℝ≥0) (x : Lower) :
    K t x univ ≤ 1 := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp [actualRegularAbsorbingRightLowerKernel]
  · exact (F.actualOneWallUpperKernel_properties G Rd Dd hNullA hc kDualPos L hbd hρ hNoise
      u v q₀ huv hEnd ht x).2

include hd huv hN in
/-- Chapman–Kolmogorov on the actual lower state, including time zero. -/
theorem actualRegularAbsorbingRightLowerKernel_add (s t : ℝ≥0) :
    K (s+t) = K t ∘ₖ K s :=
  F.actualOneWallUpperKernel_add G Rd Dd hNullA hc kDualPos L hbd hρ hNoise u v q₀ huv hEnd s t

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  (V : ∀ i, OneWallLifetimeKernelFamily a d W (hB i) ℱ (hBa i) (hind i))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (x : interiorStrictChamber (insert wall I) (n+1))
  (Y : LowerRow ℱ n I wall (fun (_ : Ω) => x.val))
  (hY : ∀ᵐ ω ∂P, ∀ t i, Y.path t ω i = ((V i).actual ⟨x.val i,x.property.2 i⟩).path t ω)

local notation "live" => (fun t : ℝ≥0 => {ω | (t : WithTop ℝ≥0) < Y.collisionTime ω})

include hd huv hN hNull hPaths hVector hY in
/-- The literal determinant is the killed lower-row observation of the
actual conservative reflected dual. The only death is lower collision. -/
theorem map_actualRegularAbsorbingRightLowerKernel_eq_lowerRow {t : ℝ≥0} (ht : 0 < t) :
    Measure.map Subtype.val (K t x) = Measure.map (Y.path t) (P.restrict (live t)) := by
  have hm := map_regularAbsorbingRight_lower_survival_restrict V x R Rd Dd hd hc hk q₀ hN Y hY univ t
  rw [univ_inter,univ_inter] at hm
  rw [hm]
  exact F.map_actualOneWallUpperKernel_eq_collisionKilledLaw G Rd Dd hNullA hc kDualPos L hbd hρ hNoise
    u v q₀ huv hEnd hNull hPaths hVector V ht x

include hd huv hN hNull hPaths hVector hY in
open Classical in
/-- The collision-killed lower row restarts on every earlier filtration
event, using the literal ambient D determinant on the strict lower state. -/
theorem regularAbsorbingRight_lowerRow_eq_bind (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t)
    (S : Set Ω) (hS : MeasurableSet[ℱ s] S) :
    Measure.map (Y.path (s+t)) (P.restrict (S ∩ live (s+t))) =
      (Measure.map (Y.path s) (P.restrict (S ∩ live s))).bind
        ((Lower).piecewise (Kₐ t) (fun _ => 0)) := by
  rw [map_regularAbsorbingRight_lower_survival_restrict V x R Rd Dd hd hc hk q₀ hN Y hY S (s+t),
    map_regularAbsorbingRight_lower_survival_restrict V x R Rd Dd hd hc hk q₀ hN Y hY S s]
  exact F.oneWallUpperCollisionKilledLaw_eq_bind V Rd Dd L hbd hρ hNoise G hNullA hc kDualPos
    q₀ u v huv hEnd hNull hPaths hVector x s ht S hS

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
