module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointSupplied
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices
public import InterlacingDiffusions.Kernel.LiveInterlacingCarrier

/-! The supplied transformed mixed system retains the original
half-open lower and closed upper physical paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

/-- A supplied upper SDER driven independently of its actual lower row.
The lower row may reflect at `l` and stays below its absorbing end `u`.
Only deterministic-time typed observations of its Doob law are needed. -/
structure SuppliedFiniteMixedTransformedSystem {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b : ℝ → ℝ) (l u : ℝ) (x : Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  upper_adapted : StronglyAdapted ℱ upper
  lower_adapted : StronglyAdapted ℱ lower
  upper_continuous : ∀ᵐ ω ∂P, Continuous (upper · ω)
  lower_continuous : ∀ᵐ ω ∂P, Continuous (lower · ω)
  physical : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (upper t ω,lower t ω) ∈
    interlacingLiveSet {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
      (Icc l u) (Ico l u)
  drivers_independent : iIndepFun (fun i ω t => B i t ω) P
  lower_independent_of_drivers : IndepFun (fun ω t => lower t ω) (fun ω i t => B i t ω) P
  upper_prefix : ∀ T : ℝ≥0, Nonempty
    (SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind (fun v => Real.sqrt (2*a v)) b
      (InterlacingWallIndices.equal (n+1)) l u upper lower (fun _ => T))

namespace SuppliedFiniteMixedTransformedSystem

variable {Ω : Type*} {n : ℕ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {x : Fin (n+1) → ℝ}
  (S : SuppliedFiniteMixedTransformedSystem P B hB ℱ hBa hind a b l u x)

def observation (t : ℝ≥0) (ω : Ω) : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,S.lower t ω)

theorem observation_measurable (t : ℝ≥0) : Measurable (S.observation t) :=
  (((S.upper_adapted t).mono (ℱ.le t)).measurable).prodMk
    (((S.lower_adapted t).mono (ℱ.le t)).measurable)

theorem actual_geometry :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      StrictMono (S.lower t ω) ∧ (∀ k, S.lower t ω k ∈ Ico l u) ∧ (∀ i, S.upper t ω i ∈ Icc l u) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).lower i = some k → S.lower t ω k ≤ S.upper t ω i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k → S.upper t ω i ≤ S.lower t ω k) :=
  S.physical.mono fun _ h t =>
    ⟨(h t).2.1,(h t).2.2.2,(h t).2.2.1,InterlacingWallIndices.equal_weak_incidence (h t).1⟩

end SuppliedFiniteMixedTransformedSystem
end InterlacingDiffusions.Stochastic.TwoRegularJointStage
