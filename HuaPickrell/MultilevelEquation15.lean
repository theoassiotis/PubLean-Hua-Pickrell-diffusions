module

public import HuaPickrell.MultilevelExistenceTopLaw
public import HuaPickrell.MultilevelExistenceJointEdges
public import HuaPickrell.MultilevelRawContactCanonicalWindow

/-! The one-sided occupation characterization of the original contact
regulators in arXiv:1703.01813v3, §6.1, equation (15). -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw
open HuaPickrell.ContactLocalTime

namespace HuaPickrell.Multilevel

/-- The occupied side of each incident face gives its usual one-sided
local time by the normalized bracket occupation of `[0, ε)`. The upper
orientation is reversed, so it reads `(-ε, 0]` for the source's signed gap.
The original regulators occur with coefficient `1/2` in (15). -/
structure HasHPContactLocalTimes {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : ℕ)
    (X LP UP : ∀ n, Time → Ω → GTPhysicalRow n) : Prop where
  bottom_zero : ∀ᵐ ω ∂μ, ∀ t, LP 0 t ω = 0 ∧ UP 0 t ω = 0
  exterior_zero : ∀ n < N, ∀ i : Fin (n+2), ∀ lower : Bool,
    (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = none →
    ∀ᵐ ω ∂μ, ∀ t, (if lower then LP (n+1) t ω i else UP (n+1) t ω i) = 0
  occupation : ∀ n < N, ∀ (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool),
    (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k →
    ∀ T : Time, TendstoInMeasure μ
      (rawRightOccupation (fun t ω => (X (n+1) t ω, X n t ω)) (fun _ => T) i k lower)
      (𝓝[>] (0 : ℝ)) (fun ω => 2 * (if lower then LP (n+1) T ω i else UP (n+1) T ω i))

/-- The standard occupation limit determines the continuous contact
process up to indistinguishability on the original probability space. -/
theorem contactPush_eq_half_of_localTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {X LP UP : ∀ n, Time → Ω → GTPhysicalRow n}
    (h : HasHPContactLocalTimes μ N X LP UP) (n : ℕ) (hn : n < N)
    (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k)
    (L : Time → Ω → ℝ) (hLc : ∀ᵐ ω ∂μ, Continuous (fun t => L t ω))
    (hPc : ∀ᵐ ω ∂μ, Continuous (fun t => if lower then LP (n+1) t ω i else UP (n+1) t ω i))
    (hL : ∀ T : Time, TendstoInMeasure μ
      (rawRightOccupation (fun t ω => (X (n+1) t ω, X n t ω)) (fun _ => T) i k lower)
      (𝓝[>] (0 : ℝ)) (L T)) :
    ∀ᵐ ω ∂μ, ∀ T : Time,
      (if lower then LP (n+1) T ω i else UP (n+1) T ω i) = (1/2 : ℝ) * L T ω := by
  apply LaguerreGeneral.Internal.continuous_process_indistinguishable
    (fun t ω => if lower then LP (n+1) t ω i else UP (n+1) t ω i)
    (fun t ω => (1/2 : ℝ) * L t ω) hPc (hLc.mono fun _ hc => continuous_const.mul hc)
  intro T
  filter_upwards [tendstoInMeasure_ae_unique (h.occupation n hn i k lower hw T) (hL T)] with ω he
  linarith only [he]

/-- The exact occupation property follows the original paths and original
individual pushes under all-time, same-basis equality. -/
theorem HasHPContactLocalTimes.congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {X X' LP LP' UP UP' : ∀ n, Time → Ω → GTPhysicalRow n}
    (h : HasHPContactLocalTimes μ N X LP UP)
    (he : ∀ᵐ ω ∂μ, ∀ t, ∀ n ≤ N,
      X n t ω = X' n t ω ∧ LP n t ω = LP' n t ω ∧ UP n t ω = UP' n t ω) :
    HasHPContactLocalTimes μ N X' LP' UP' := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.bottom_zero, he] with ω hz he t
    rw [← (he t 0 (Nat.zero_le N)).2.1, ← (he t 0 (Nat.zero_le N)).2.2]
    exact hz t
  · intro n hn i lower hw
    filter_upwards [h.exterior_zero n hn i lower hw, he] with ω hz he t
    rw [← (he t (n+1) (Nat.succ_le_of_lt hn)).2.1, ← (he t (n+1) (Nat.succ_le_of_lt hn)).2.2]
    exact hz t
  · intro n hn i k lower hw T
    apply (h.occupation n hn i k lower hw T).congr
    · intro ε
      filter_upwards [he] with ω he
      unfold rawRightOccupation rightOccupation windowMass
      apply congrArg (fun u : ℝ => u / ε)
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      simp only [(he r.toNNReal (n+1) (Nat.succ_le_of_lt hn)).1,
        (he r.toNNReal n hn.le).1]
    · filter_upwards [he] with ω he
      rw [(he T (n+1) (Nat.succ_le_of_lt hn)).2.1, (he T (n+1) (Nat.succ_le_of_lt hn)).2.2]

end HuaPickrell.Multilevel
