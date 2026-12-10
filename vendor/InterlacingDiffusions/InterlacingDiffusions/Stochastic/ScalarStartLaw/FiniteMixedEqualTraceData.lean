module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualRawPrefix
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationFaces
public import InterlacingDiffusions.Stochastic.ActualTwoLevelChartStops

/-! Actual linear-trace data on the original finite mixed stochastic
array, with exact original coordinates through a genuine chart stop. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

namespace LinearTraceOccupation

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ι → ℝ → ℝ} {lo hi : ι → Ω → C(ℝ≥0,ℝ)} {ρ : Ω → ℝ≥0}

/-- Use the canonical drift, noise and original individual regulators
from each reflected prefix. The auxiliary semimartingale continuation
agrees with each physical coordinate through the original prefix clock. -/
def Data.of_reflectedPrefixes
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) (σ i) (b i) (lo i) (hi i) ρ)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t → IndepFun
      (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P) :
    Data (ι := ι) m P where
  B := B
  hB := hB
  filtration := ℱ
  hBa := hBa
  hind := hind
  hcross := hcross
  hjoint := hjoint
  X := fun t ω i => (S i).auxiliaryPath t ω
  a := fun t ω i => (S i).drift t ω
  K := fun t ω i => (S i).noise t ω
  hXa := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((S i).auxiliaryPath_adapted t).measurable).stronglyMeasurable
  hXc := by
    filter_upwards [ae_all_iff.mpr fun i => (S i).auxiliaryPath_continuous] with ω hω
    exact continuous_pi hω
  ha := fun i => (S i).drift_integrable
  hKa := fun i => (S i).noise_adapted
  hKc := fun i => (S i).noise_continuous
  kL := fun i => (S i).lowerPush
  kU := fun i => (S i).upperPush
  hkL := fun i => (S i).continuous_lower
  hkU := fun i => (S i).continuous_upper
  hkL0 := fun i => (S i).lower_zero
  hkU0 := fun i => (S i).upper_zero
  hRa := fun i => (S i).regulator_adapted
  hXI := by
    intro i T
    let E := S i
    filter_upwards [E.auxiliaryPath_zero,(adaptedTimePrimitive_spec P E.drift E.drift_continuous).1]
      with ω h₀ hA
    change E.auxiliaryPath T ω-E.auxiliaryPath 0 ω -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), E.drift r.toNNReal ω) -
      (E.lowerPush ω T-E.upperPush ω T) = _
    rw [h₀]
    dsimp only [ReflectedPrefixEquation.auxiliaryPath]
    rw [hA T]
    ring

/-- The trace continuation uses the same paths and coefficients through
any earlier bound on the actual prefix. -/
theorem Data.of_reflectedPrefixes_eq_of_le
    (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) (σ i) (b i) (lo i) (hi i) ρ)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t → IndepFun
      (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (q : Ω → ℝ≥0) (hq : ∀ᵐ ω ∂P, q ω ≤ ρ ω) :
    let D := Data.of_reflectedPrefixes S hcross hjoint
    ∀ᵐ ω ∂P, ∀ t ≤ q ω, ∀ i,
      D.X t ω i = (S i).path t ω ∧
      D.K t ω i = σ i ((S i).path t ω) ∧ D.a t ω i = b i ((S i).path t ω) := by
  intro D
  filter_upwards [hq,ae_all_iff.mpr fun i => (S i).auxiliaryPath_prefix,
    ae_all_iff.mpr fun i => (S i).noise_prefix,ae_all_iff.mpr fun i => (S i).drift_prefix]
    with ω hq hx hk hd t ht i
  exact ⟨hx i t (ht.trans hq),hk i t (ht.trans hq),hd i t (ht.trans hq)⟩

end LinearTraceOccupation

namespace FiniteMixedEqualRawPrefixData

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ}
  {Z : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → Fin (n+1) → ℝ} {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0}
  (C : FiniteMixedEqualRawPrefixData P ℱ B hB hBa hind a b d l u Z pL pU κ τ)

local notation "J" => Fin (n+1) ⊕ Fin (n+1)
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)

variable
  (hcross : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → IndepFun
    (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
  (hjoint : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω)) inferInstance) (ℱ s) P)

/-- Linear trace data for a common raw stage. In particular the lower
coordinate uses its original reflected equation, with the genuine left push. -/
def traceData (j : ℕ) (T : ℝ≥0) : LinearTraceOccupation.Data (ι := J) m P :=
  LinearTraceOccupation.Data.of_reflectedPrefixes (C.equation j T) hcross hjoint

include C hcross hjoint in
/-- Raw chart-stopped trace data has the literal position, volatility, and
drift readout through any earlier clock. -/
theorem traceData_eq_through (j : ℕ) (T : ℝ≥0) (q : Ω → ℝ≥0)
    (hq : ∀ᵐ ω ∂P, q ω ≤ min T (κ j ω)) :
    let D := C.traceData hcross hjoint j T
    ∀ᵐ ω ∂P, ∀ t ≤ q ω, ∀ i,
      let z := Sum.elim (Z t ω).1 (Z t ω).2 i
      D.X t ω i = z ∧ D.K t ω i = Real.sqrt (2*a z) ∧
        D.a t ω i = Sum.elim (fun _ => b) (fun _ => d) i z := by
  intro D
  filter_upwards [hq,C.path_eq,LinearTraceOccupation.Data.of_reflectedPrefixes_eq_of_le
    (C.equation j T) hcross hjoint q hq] with ω hbound hP hE t ht i
  have h := hE t ht i
  rw [hP j T t (ht.trans hbound) i] at h
  exact h

end FiniteMixedEqualRawPrefixData
end InterlacingDiffusions.Stochastic
