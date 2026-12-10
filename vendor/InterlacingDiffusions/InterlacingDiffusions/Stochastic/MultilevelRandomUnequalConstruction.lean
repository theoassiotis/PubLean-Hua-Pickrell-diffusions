module

public import InterlacingDiffusions.Stochastic.MultilevelRandomUnequalLifetime
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedDualLifetime
public import InterlacingDiffusions.Stochastic.DualInterlacingNestedCharts

/-! Strong pre-killing construction from an actual random initial dual
row, with the original coefficients, Brownian drivers, and regulators. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω-YB j s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
  {y : Ω → Fin (n+1) → ℝ}
  (G : ∀ i : Fin (n+1), RandomInitialInteriorFamily P (YB i) (hYB i) ℱ (hYBa i) (hindY i)
    a (fun r => deriv a r-b r) E (fun ω => y ω i))
  (w : InterlacingWallIndices ι (Fin (n+1))) (x : ι → Ω → ℝ)
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G

/-- Compatible local reflected equations driven by the original noises,
and their regulator and lifetime identification. -/
structure InteriorStageConstruction where
  inner : ScalarInteriorExhaustion I c₀
  outer : ScalarInteriorExhaustion I c₀
  prefixes : ∀ j, CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun r => Real.sqrt (2*a r)) b (outer.lower j) (outer.upper j) (scalarInteriorHorizon j)
    (lower F w outer j) (upper F w outer j) x
  padded : ∀ j, outer.lower j < inner.lower j ∧ inner.upper j < outer.upper j
  y_inside : ∀ j, Icc (E.lower j) (E.upper j) ⊆ Ioo (inner.lower j) (inner.upper j)
  x_inside : ∀ j ω i, x i ω ∈ Ioo (inner.lower j) (inner.upper j)
  clock_mono : ∀ᵐ ω ∂P, Monotone (fun j => clock F w x outer inner prefixes j ω)
  patch : ∀ᵐ ω ∂P, ∀ j t, t ≤ clock F w x outer inner prefixes j ω → ∀ i,
    rawX F w x outer prefixes j t ω i = path F w x outer prefixes t ω i ∧
      ((prefixes j).equation i).lowerPush ω t = lowerPush F w x outer prefixes t ω i ∧
      ((prefixes j).equation i).upperPush ω t = upperPush F w x outer prefixes t ω i

/-- Assemble the actual reflected prefixes and the common pre-killing
solution from an autonomous dual row on the same Brownian basis. -/
theorem exists_interiorStageConstruction
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hy : ∀ ω, StrictMono (y ω))
    (hx : ∀ i, StronglyMeasurable[ℱ 0] (x i))
    {l₀ u₀ : ℝ} (hl₀ : l₀ ∈ I) (hu₀ : u₀ ∈ I)
    (hInitial : ∀ i ω, x i ω ∈ Icc l₀ u₀)
    (hInitL : ∀ ω i j, w.lower i = some j → y ω j ≤ x i ω)
    (hInitU : ∀ ω i j, w.upper i = some j → x i ω ≤ y ω j) :
    Nonempty (InteriorStageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      G w x) := by
  obtain ⟨inner,outer,hPad,hYInAll,hXIn⟩ :=
    DualInterlacingClock.exists_nested_stage_charts
      (y := fun _ : Fin (n+1) => c₀) (fun _ => E)
      (fun i : Fin 2 => if i = 0 then ⟨l₀,hl₀⟩ else ⟨u₀,hu₀⟩)
  have hRandomIn : ∀ j ω i, x i ω ∈ Ioo (inner.lower j) (inner.upper j) := by
    intro j ω i
    have hl := (hXIn j (0 : Fin 2)).1
    have hu := (hXIn j (1 : Fin 2)).2
    simp only [ite_true] at hl
    norm_num at hu
    exact ⟨hl.trans_le (hInitial i ω).1,(hInitial i ω).2.trans_lt hu⟩
  have hYIn (j : ℕ) := hYInAll j (0 : Fin (n+1))
  have hY₀ (j : ℕ) (ω : Ω) (i : Fin (n+1)) := (G i).initial_mem j ω
  obtain ⟨S⟩ := exists_prefixes F w x outer inner hPad hYIn hRandomIn hy hY₀
    R L K hb hρ hnoise XB hXB hXBa hindX hNull hx hInitL hInitU
  have hRaw := (RandomInitialDualClock.path_eq_raw_on_common_prefix G).mono
    (fun _ h j k t hj hk => (h j t hj).symm.trans (h k t hk))
  have hWallMono := RandomInitialDualClock.stageClock_ae_monotone G hy
  have hA := stages_agree F w x outer inner S hy hY₀ hRandomIn hPad hYIn L K hb hρ hnoise hRaw
  have hM := clock_ae_monotone F w x outer inner S hRandomIn
    (hA.mono fun _ h j k t ht => funext fun i => (h j k t ht i).1) hWallMono
  exact ⟨⟨inner,outer,S,hPad,hYIn,hRandomIn,hM,patches_agree F w x outer inner S hM hA⟩⟩

end InterlacingDiffusions.Stochastic.MultilevelRandomUnequalCompactStage
