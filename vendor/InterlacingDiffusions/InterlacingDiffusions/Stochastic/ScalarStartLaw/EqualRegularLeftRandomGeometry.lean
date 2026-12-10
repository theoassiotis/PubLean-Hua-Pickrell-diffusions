module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageSequence
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibrePaste

/-! The regular left wall lies in every one-sided chart. A strict random
initial row therefore needs only a time-zero choice of its gap scale. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage

/-- A deterministic gap sequence available after a sample-dependent
initial index, with no uniform initial-gap premise. -/
def initialGapScale (q : ℕ) : ℝ := 1 / ((q : ℝ)+1)

theorem initialGapScale_pos (q : ℕ) : 0 < initialGapScale q := by
  unfold initialGapScale
  positivity

theorem initialGapScale_antitone : Antitone initialGapScale := by
  intro p q hpq
  have h : (p : ℝ) ≤ q := by exact_mod_cast hpq
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add_left h 1)

theorem initialGapScale_tendsto : Tendsto initialGapScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}

/-- A time-zero measurable countable choice of a gap threshold for the
actual initial fibre sample. -/
structure RandomStageGaps (ℱ : Filtration ℝ≥0 mΩ) (y : Ω → Fin (n+1) → ℝ) where
  index : Ω → ℕ
  measurable_index : Measurable[ℱ 0] index
  initial_safe : ∀ ω (i : Fin n), 2*initialGapScale (index ω) ≤ y ω i.succ-y ω i.castSucc

theorem exists_randomStageGaps {ℱ : Filtration ℝ≥0 mΩ} {y : Ω → Fin (n+1) → ℝ}
    (hY : StronglyMeasurable[ℱ 0] y) (hy : ∀ ω, StrictMono (y ω)) :
    Nonempty (RandomStageGaps ℱ y) := by
  classical
  let Fits (ω : Ω) (q : ℕ) := ∀ i : Fin n, 2*initialGapScale q ≤ y ω i.succ-y ω i.castSucc
  have hFits (ω : Ω) : ∃ q, Fits ω q := by
    obtain ⟨δ,hδ,_,_,hGap⟩ := DualInterlacingClock.exists_gapSequence (hy ω)
    obtain ⟨q,hq⟩ := (initialGapScale_tendsto.eventually (Iio_mem_nhds (hδ 0))).exists
    exact ⟨q,fun i => (mul_le_mul_of_nonneg_left hq.le (by norm_num : (0:ℝ) ≤ 2)).trans (hGap 0 i)⟩
  refine ⟨⟨fun ω => Nat.find (hFits ω),?_,fun ω => Nat.find_spec (hFits ω)⟩⟩
  apply measurable_find hFits
  intro q
  have hm (i : Fin (n+1)) : Measurable[ℱ 0] (fun ω => y ω i) :=
    ((continuous_apply i).comp_stronglyMeasurable hY).measurable
  have he : {ω | Fits ω q} = ⋂ i : Fin n,
      {ω | 2*initialGapScale q ≤ y ω i.succ-y ω i.castSucc} := by
    ext ω
    simp [Fits]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const ((hm i.succ).sub (hm i.castSucc))

namespace RandomStageGaps

variable {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {y : Ω → Fin (n+1) → ℝ} (G : RandomStageGaps ℱ y)

/-- The gap used at one chart. -/
def scale (j : ℕ) (ω : Ω) : ℝ := initialGapScale (G.index ω+j)

theorem positive (j : ℕ) (ω : Ω) : 0 < G.scale j ω := initialGapScale_pos _

theorem antitone (ω : Ω) : Antitone (fun j => G.scale j ω) :=
  fun _ _ h => initialGapScale_antitone (Nat.add_le_add_left h _)

theorem tends_zero (ω : Ω) : Tendsto (fun j => G.scale j ω) atTop (𝓝 0) := by
  apply initialGapScale_tendsto.comp
  exact tendsto_atTop_atTop.mpr fun k => ⟨k,fun j hj => hj.trans (Nat.le_add_left j _)⟩

theorem initial_gap (j : ℕ) (ω : Ω) (i : Fin n) :
    2*G.scale j ω ≤ y ω i.succ-y ω i.castSucc :=
  (mul_le_mul_of_nonneg_left (initialGapScale_antitone (Nat.le_add_right _ _)) (by norm_num)).trans
    (G.initial_safe ω i)

/-- The same gap selection is measurable on the completed joint basis. -/
def enlargeFiltration (hFG : ℱ ≤ 𝒢) : RandomStageGaps 𝒢 y :=
  ⟨G.index,G.measurable_index.mono (hFG 0) le_rfl,G.initial_safe⟩

variable (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (j : ℕ) (yCut : ℝ) (T : ℝ≥0)

/-- First artificial right or gap exit in the chosen compact chart. -/
def lowerStop (ω : Ω) : ℝ≥0 := lowerClock Y (G.scale j ω) yCut T ω

theorem lowerStop_isStoppingTime (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ ω, Continuous (Y · ω)) :
    IsStoppingTime ℱ (fun ω => (G.lowerStop Y j yCut T ω : WithTop ℝ≥0)) :=
  isStoppingTime_initial_nat_select G.index G.measurable_index
    (fun q ω => (lowerClock Y (initialGapScale (q+j)) yCut T ω : WithTop ℝ≥0))
    (fun q => lowerClock_isStoppingTime Y (initialGapScale (q+j)) yCut T ℱ hYa hYc)

theorem lowerStop_pos (hYc : ∀ ω, Continuous (Y · ω)) (hInit : ∀ ω, Y 0 ω=y ω)
    (hY : ∀ ω i, y ω i < yCut) (hT : 0 < T) (ω : Ω) : 0 < G.lowerStop Y j yCut T ω := by
  let V (t : ℝ≥0) (_ : Unit) := Y t ω
  exact lowerClock_pos V (G.scale j ω) yCut T (fun _ => hYc ω) (G.positive j ω) hT
    (fun _ i => by simpa only [V,hInit] using hY ω i)
    (fun _ i => by simpa only [V,hInit] using G.initial_gap j ω i) ()

/-- A continuous stopped lower wall, adapted to its own filtration. -/
def stoppedWall (hYc : ∀ ω, Continuous (Y · ω)) (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  wallPath Y (G.scale j ω) yCut T i ω hYc

theorem stoppedWall_adapted (hYa : StronglyAdapted ℱ Y) (hYc : ∀ ω, Continuous (Y · ω))
    (i : Fin (n+1)) : Adapted ℱ (fun t ω => G.stoppedWall Y j yCut T hYc i ω t) :=
  adapted_initial_nat_select G.index G.measurable_index
    (fun q t ω => wallPath Y (initialGapScale (q+j)) yCut T i ω hYc t)
    (fun q => (wallPath_adapted Y (initialGapScale (q+j)) yCut T ℱ hYa hYc i).adapted)

theorem stoppedWall_strictMono (hYc : ∀ ω, Continuous (Y · ω)) (hInit : ∀ ω, Y 0 ω=y ω)
    (ω : Ω) (t : ℝ≥0) : StrictMono (fun i => G.stoppedWall Y j yCut T hYc i ω t) := by
  let V (t : ℝ≥0) (_ : Unit) := Y t ω
  exact walls_strictMono V (G.scale j ω) yCut T (fun _ => hYc ω) (G.positive j ω)
    (fun _ i => by simpa only [V,hInit] using G.initial_gap j ω i) () t

theorem stoppedWall_apply_eq (hYc : ∀ ω, Continuous (Y · ω)) (ω : Ω)
    {t : ℝ≥0} (ht : t ≤ G.lowerStop Y j yCut T ω) (i : Fin (n+1)) :
    G.stoppedWall Y j yCut T hYc i ω t = Y t ω i :=
  congrFun (walls_eq_raw Y (G.scale j ω) yCut T ω ht) i

theorem stoppedWall_initial (hYc : ∀ ω, Continuous (Y · ω)) (hInit : ∀ ω, Y 0 ω=y ω)
    (i : Fin (n+1)) (ω : Ω) : G.stoppedWall Y j yCut T hYc i ω 0 = y ω i := by
  change Y (min 0 _) ω i = y ω i
  rw [zero_min,hInit]

variable (X : ℝ≥0 → Ω → Fin (n+1) → ℝ) (xCut : ℝ)

/-- Simultaneous chart cutoff, with the physical left wall omitted. -/
def jointStop (ω : Ω) : ℝ≥0 := jointClock Y (G.scale j ω) yCut T X xCut ω

theorem jointStop_eq_min (ω : Ω) : G.jointStop Y j yCut T X xCut ω =
    min (G.lowerStop Y j yCut T ω)
      (boundedClosedExitTime (fun t ω => xCut-X t ω (Fin.last n)) T ω) :=
  jointClock_eq_min Y (G.scale j ω) yCut T X xCut ω

theorem jointStop_isStoppingTime (hYa : StronglyAdapted ℱ Y) (hXa : StronglyAdapted ℱ X)
    (hYc : ∀ ω, Continuous (Y · ω)) (hXc : ∀ ω, Continuous (X · ω)) :
    IsStoppingTime ℱ (fun ω => (G.jointStop Y j yCut T X xCut ω : WithTop ℝ≥0)) := by
  have hXsa : StronglyAdapted ℱ (fun t ω => xCut-X t ω (Fin.last n)) := by
    intro t
    exact stronglyMeasurable_const.sub ((continuous_apply (Fin.last n)).comp_stronglyMeasurable (hXa t))
  have hXsc (ω : Ω) : Continuous (fun t => xCut-X t ω (Fin.last n)) :=
    continuous_const.sub ((continuous_apply (Fin.last n)).comp (hXc ω))
  simp only [G.jointStop_eq_min Y j yCut T X xCut]
  exact (G.lowerStop_isStoppingTime Y j yCut T hYa hYc).min
    (boundedClosedExitTime_isStoppingTime_of_continuous ℱ _ hXsa hXsc T)

end RandomStageGaps
end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
