module

public import InterlacingDiffusions.Stochastic.KilledProgressiveObservation
public import InterlacingDiffusions.Stochastic.KilledRandomInitialDensityMartingale

/-! A progressive version of the original killed Doob density, identical
at every time on one full event and with the same terminal tilts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {S : Set E}
  {ℱ : Filtration ℝ≥0 mΩ}

theorem isStronglyProgressive_killedDoobDensity
    (hS : MeasurableSet S) (z₀ : S) (X : ℝ≥0 → Ω → E) (hX : IsProgressive ℱ X)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (h : S → ℝ≥0∞) (hh : Measurable h) (η : ℝ≥0 → ℝ≥0∞) (hη : Measurable η) :
    IsStronglyProgressive ℱ (nnrealKilledRandomInitialDoobDensity z₀ X τ h η) := by
  refine IsProgressive.isStronglyProgressive ?_
  intro T
  letI : MeasurableSpace Ω := ℱ T
  let read (e : E) := liveCarrierPath z₀ (fun _ x => x) 0 e
  have hRead : Measurable (read : E → S) :=
    liveCarrierPath_measurable hS z₀ (fun _ x => x) (fun _ => measurable_id) 0
  have hXT (p : Iic T × Ω) : liveCarrierPath z₀ X p.1.val p.2 = read (X p.1.val p.2) := by
    classical
    unfold read liveCarrierPath
    rw [Real.toNNReal_coe]
  have hX0 (ω : Ω) : liveCarrierPath z₀ X 0 ω = read (X 0 ω) := by
    classical
    unfold read liveCarrierPath
    rw [Real.toNNReal_zero]
  have hNow : Measurable (fun p : Iic T × Ω => h (read (X p.1.val p.2))) :=
    hh.comp (hRead.comp (hX T))
  have hInitial : Measurable (fun p : Iic T × Ω => h (read (X 0 p.2))) :=
    (hh.comp (hRead.comp ((hX.adapted 0).mono (ℱ.mono bot_le) le_rfl))).comp measurable_snd
  have hEta : Measurable (fun p : Iic T × Ω => η p.1.val) :=
    hη.comp (measurable_subtype_coe.comp measurable_fst)
  have hFull := ((((hEta.inv.div hInitial).mul hNow).indicator
    (stoppingTime_survival_measurableSet hτ T))).ennreal_toReal
  convert hFull using 1
  funext p
  by_cases hp : (p.1.val : WithTop ℝ≥0) < τ p.2
  · rw [nnrealKilledRandomInitialDoobDensity,indicator_of_mem (show p.2 ∈ {ω | (p.1.val : WithTop ℝ≥0) < τ ω} from hp),
      indicator_of_mem (show p ∈ {q : Iic T × Ω | (q.1.val : WithTop ℝ≥0) < τ q.2} from hp),hXT,hX0]
    rfl
  · rw [nnrealKilledRandomInitialDoobDensity,indicator_of_notMem (show p.2 ∉ {ω | (p.1.val : WithTop ℝ≥0) < τ ω} from hp),
      indicator_of_notMem (show p ∉ {q : Iic T × Ω | (q.1.val : WithTop ℝ≥0) < τ q.2} from hp)]

/-- Replacing the killed observation by an indistinguishable live version
preserves the whole density process, all martingale identities and all
terminal laws. -/
theorem exists_progressive_killedDoobDensity
    (P : Measure Ω) (hS : MeasurableSet S) (z₀ : S)
    (Z : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (hAlive : ∀ᵐ ω ∂P, 0 < τ ω)
    (h : S → ℝ≥0∞) (hh : Measurable h) (η : ℝ≥0 → ℝ≥0∞) (hη : Measurable η)
    (hMart : Martingale (nnrealKilledRandomInitialDoobDensity z₀ Z τ h η) ℱ P)
    (X : ℝ≥0 → Ω → E) (hX : IsProgressive ℱ X)
    (hEq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → X t ω = Z t ω) :
    ∃ D : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ D ∧ Martingale D ℱ P ∧
      (∀ᵐ ω ∂P, ∀ t, D t ω = nnrealKilledRandomInitialDoobDensity z₀ Z τ h η t ω) ∧
      ∀ T, P.withDensity (fun ω => ENNReal.ofReal (D T ω)) =
        P.withDensity (fun ω => ENNReal.ofReal (nnrealKilledRandomInitialDoobDensity z₀ Z τ h η T ω)) := by
  let D := nnrealKilledRandomInitialDoobDensity z₀ X τ h η
  have hProg := isStronglyProgressive_killedDoobDensity hS z₀ X hX τ hτ h hh η hη
  have hD : ∀ᵐ ω ∂P, ∀ t, D t ω = nnrealKilledRandomInitialDoobDensity z₀ Z τ h η t ω := by
    filter_upwards [hAlive,hEq] with ω hω hRead t
    by_cases ht : (t : WithTop ℝ≥0) < τ ω
    · have hF (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < τ ω) :
          liveCarrierPath z₀ X s ω = liveCarrierPath z₀ Z s ω := by
        classical
        unfold liveCarrierPath
        rw [Real.toNNReal_coe]
        exact congrArg (fun z : E => if hz : z ∈ S then ⟨z,hz⟩ else z₀) (hRead s hs)
      have hZero : liveCarrierPath z₀ X 0 ω = liveCarrierPath z₀ Z 0 ω := by
        have h₀ : ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω := by simpa only [WithTop.coe_zero] using hω
        simpa only [NNReal.coe_zero] using hF 0 h₀
      change nnrealKilledRandomInitialDoobDensity z₀ X τ h η t ω = _
      have hm : ω ∈ {w | (t : WithTop ℝ≥0) < τ w} := ht
      simp only [nnrealKilledRandomInitialDoobDensity,indicator_of_mem hm,hF t ht,hZero]
    · change nnrealKilledRandomInitialDoobDensity z₀ X τ h η t ω = _
      simp only [nnrealKilledRandomInitialDoobDensity,
        Set.indicator_of_notMem (show ω ∉ {u | (t : WithTop ℝ≥0) < τ u} from ht)]
  have hFixed (t : ℝ≥0) : D t =ᵐ[P] nnrealKilledRandomInitialDoobDensity z₀ Z τ h η t :=
    hD.mono fun _ he => he t
  refine ⟨D,hProg,⟨hProg.stronglyAdapted,?_⟩,hD,?_⟩
  · intro s t hst
    exact (condExp_congr_ae (hFixed t)).trans ((hMart.2 s t hst).trans (hFixed s).symm)
  · intro T
    exact withDensity_congr_ae ((hFixed T).mono fun _ he => congrArg ENNReal.ofReal he)

end InterlacingDiffusions.Stochastic
