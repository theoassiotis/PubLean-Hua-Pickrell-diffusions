module

public import InterlacingDiffusions.Stochastic.RandomInitialDualFiltration
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall
public import MatrixBougerol.ContinuousLocalItoLocality

/-! Localize an original one-wall comparison to an event decided by
the initial position, retaining its actual stochastic integrals. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.ContinuousLocalItoLocality

namespace InterlacingDiffusions.Stochastic.OneWallPrefixEquation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {wall : Ω → C(ℝ≥0,ℝ)} {τ : Ω → ℝ≥0}

/-- Piece together two original equations on a time-zero measurable
event, using the original individual Stieltjes push on each part. -/
def pasteInitialEvent (U S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall τ)
    (A : Set Ω) (hA : MeasurableSet[ℱ 0] A) :
    OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall τ := by
  classical
  let pick (F G : ℝ≥0 → Ω → ℝ) := fun t => A.piecewise (F t) (G t)
  have hAdapt {F G : ℝ≥0 → Ω → ℝ} (hF : StronglyAdapted ℱ F) (hG : StronglyAdapted ℱ G) :
      StronglyAdapted ℱ (pick F G) :=
    fun t => (hF t).piecewise (ℱ.mono bot_le _ hA) (hG t)
  have hCont {F G : ℝ≥0 → Ω → ℝ}
      (hF : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) (hG : ∀ᵐ ω ∂P, Continuous (fun t => G t ω)) :
      ∀ᵐ ω ∂P, Continuous (fun t => pick F G t ω) := by
    filter_upwards [hF,hG] with ω hf hg
    by_cases hω : ω ∈ A <;> simp_all [pick]
  let N := pick U.noise S.noise
  let hNa := hAdapt U.noise_adapted S.noise_adapted
  let hNc := hCont U.noise_continuous S.noise_continuous
  have hPush : (fun t ω => A.piecewise U.push S.push ω t) =
      pick (fun t ω => U.push ω t) (fun t ω => S.push ω t) := by
    funext t ω
    by_cases hω : ω ∈ A <;> simp [hω,pick,Set.piecewise]
  exact {
    path := pick U.path S.path
    noise := N
    drift := pick U.drift S.drift
    push := A.piecewise U.push S.push
    adapted := hAdapt U.adapted S.adapted
    continuous_path := hCont U.continuous_path S.continuous_path
    continuous_push := by
      filter_upwards [U.continuous_push,S.continuous_push] with ω hU hS
      by_cases hω : ω ∈ A <;> simp_all [Set.piecewise]
    push_zero := by
      filter_upwards [U.push_zero,S.push_zero] with ω hU hS
      by_cases hω : ω ∈ A <;> simp_all [Set.piecewise]
    push_adapted := hPush ▸ hAdapt U.push_adapted S.push_adapted
    wall_bound := by
      filter_upwards [U.wall_bound,S.wall_bound] with ω hU hS t ht
      by_cases hω : ω ∈ A
      · simpa [hω,pick] using hU t ht
      · simpa [hω,pick] using hS t ht
    contact := by
      filter_upwards [U.contact,S.contact] with ω hU hS
      by_cases hω : ω ∈ A
      · simpa [hω,pick] using hU
      · simpa [hω,pick] using hS
    noise_adapted := hNa
    noise_continuous := hNc
    drift_adapted := hAdapt U.drift_adapted S.drift_adapted
    drift_continuous := hCont U.drift_continuous S.drift_continuous
    drift_integrable := by
      filter_upwards [U.drift_integrable,S.drift_integrable] with ω hU hS s t
      by_cases hω : ω ∈ A
      · simpa [hω,pick] using hU s t
      · simpa [hω,pick] using hS s t
    noise_prefix := by
      filter_upwards [U.noise_prefix,S.noise_prefix] with ω hU hS t ht
      by_cases hω : ω ∈ A
      · simpa [hω,N,pick] using hU t ht
      · simpa [hω,N,pick] using hS t ht
    drift_prefix := by
      filter_upwards [U.drift_prefix,S.drift_prefix] with ω hU hS t ht
      by_cases hω : ω ∈ A
      · simpa [hω,pick] using hU t ht
      · simpa [hω,pick] using hS t ht
    integral_equation := by
      have hIL := continuousLocalIto_prefix_locality hB ℱ hBa hind N U.noise hNa
        U.noise_adapted hNc U.noise_continuous
      have hIR := continuousLocalIto_prefix_locality hB ℱ hBa hind N S.noise hNa
        S.noise_adapted hNc S.noise_continuous
      filter_upwards [U.integral_equation,S.integral_equation,hIL,hIR] with ω hU hS hL hR t ht
      by_cases hω : ω ∈ A
      · have h := hL t (fun r _ => by simp [N,pick,hω]) t le_rfl
        rw [h]
        simpa [pick,hω] using hU t ht
      · have h := hR t (fun r _ => by simp [N,pick,hω]) t le_rfl
        rw [h]
        simpa [pick,hω] using hS t ht }

open Classical in
@[simp] theorem pasteInitialEvent_path
    (U S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wall τ)
    (A : Set Ω) (hA : MeasurableSet[ℱ 0] A) (t : ℝ≥0) :
    (U.pasteInitialEvent S A hA).path t = A.piecewise (U.path t) (S.path t) := rfl

end InterlacingDiffusions.Stochastic.OneWallPrefixEquation
