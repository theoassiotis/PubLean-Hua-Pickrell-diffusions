module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStageGeometry
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallReflectedProductPaths
public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits

/-! Independent original-coefficient lower coordinates on a compact
chart for (20). Only the first physical regulator survives the ranked
prefix, and every artificial upper regulator is inactive there. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.EqualRegularLeftStage
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B i t sample-B i s sample) inferInstance) (ℱ s) P}

/-- Autonomous compact lower equations before the common ranked stop.
The whole coordinate paths capped at the deterministic horizon are
independent. The two-wall producers serve only to construct these prefixes. -/
structure LowerPrefix (σ d : ℝ → ℝ) (wall yCut : ℝ) (T : ℝ≥0)
    (y : Fin (n+1) → ℝ) where
  equation : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ d
    (fun _ => ContinuousMap.const _ wall) (fun _ => ContinuousMap.const _ yCut) (fun _ => T)
  initial : ∀ i ω, (equation i).path 0 ω = y i
  continuous : ∀ i ω, Continuous ((equation i).path · ω)
  domain : ∀ i ω t, (equation i).path t ω ∈ Icc wall yCut
  indep_capped : iIndepFun (fun i ω t => (equation i).path (min t T) ω) P

/-- The existing fixed-wall Picard prefixes, run on separately independent
drivers, give exactly the literal regular-endpoint coefficients. -/
theorem exists_lowerPrefix_of_bcPlus [P.IsComplete]
    {a d : ℝ → ℝ} {I : Set ℝ} {wall yCut : ℝ} {T : ℝ≥0} {y : Fin (n+1) → ℝ}
    (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)
    (hChart : Icc wall yCut \ {wall} ⊆ I) (hCut : wall < yCut)
    (L : ℝ≥0) (hd : LipschitzOnWith L d I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ z ∈ I, x ≠ z →
      (Real.sqrt (a x)-Real.sqrt (a z))^2 ≤ ρ |x-z|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P) (hy : ∀ i, y i ∈ Icc wall yCut) :
    Nonempty (LowerPrefix (P := P) (B := B) (hB := hB) (ℱ := ℱ) (hBa := hBa) (hind := hind)
      (fun x => Real.sqrt (2*a x)) d wall yCut T y) := by
  let σ (x : ℝ) := Real.sqrt (2*a x)
  obtain ⟨Lσ,hσ⟩ := D.exists_lipschitzOn_sqrt_two_compact R true hCut hChart
  have hd' : LipschitzOnWith L d (Icc wall yCut) :=
    (D.compact_coefficients R true hCut hChart L hd hρ hNoise).1
  let σe := retractCoefficient σ wall yCut hCut.le
  let de := retractCoefficient d wall yCut hCut.le
  obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ wall yCut hCut.le Lσ hσ
  obtain ⟨Cd,hde,hdeq,hdb⟩ := bounded_lipschitz_drift_extension_Icc d wall yCut hCut.le L hd'
  let Z (i : Fin (n+1)) : FixedWallPicardPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
      σe de hσe.continuous wall yCut T (fun _ => y i) :=
    (exists_fixedWallPicardPrefix (hB := hB i) (hBa := hBa i) (hind := hind i)
      hNull σe de Lσ L Cσ Cd hσe hde hσb hdb wall yCut hCut T
      (fun _ => y i) stronglyMeasurable_const (fun _ => hy i)).some
  let Q (i : Fin (n+1)) : ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i) σ d
      (fun _ => ContinuousMap.const _ wall) (fun _ => ContinuousMap.const _ yCut) (fun _ => T) :=
    { (Z i).solution with
      noise_prefix := by
        filter_upwards [(Z i).solution.noise_prefix] with ω h t ht
        exact (h t ht).trans (hσeq _ ((Z i).path_mem ω t))
      drift_prefix := by
        filter_upwards [(Z i).solution.drift_prefix] with ω h t ht
        exact (h t ht).trans (hdeq _ ((Z i).path_mem ω t)) }
  exact ⟨⟨Q,fun i => (Z i).initial,fun i => (Z i).continuous_path,
    fun i => (Z i).path_mem,fixedWallPicardPrefixes_iIndepFun Z hde.continuous hCut hPaths⟩⟩

namespace LowerPrefix

variable {σ d : ℝ → ℝ} {wall yCut : ℝ} {T : ℝ≥0} {y : Fin (n+1) → ℝ}
  (L : LowerPrefix (P := P) (B := B) (hB := hB) (ℱ := ℱ) (hBa := hBa) (hind := hind)
    σ d wall yCut T y) (δ : ℝ)

def raw (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (L.equation i).path t ω

theorem raw_initial (ω : Ω) : L.raw 0 ω = y := funext fun i => L.initial i ω

theorem raw_continuous (ω : Ω) : Continuous (fun t => L.raw t ω) :=
  continuous_pi fun i => L.continuous i ω

theorem raw_adapted : StronglyAdapted ℱ L.raw := fun t => by
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun i => ((L.equation i).adapted t).measurable).stronglyMeasurable

def stoppedWall (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  wallPath L.raw δ yCut T i ω L.raw_continuous

theorem stoppedWall_adapted (i : Fin (n+1)) : Adapted ℱ (fun t ω => stoppedWall L δ i ω t) :=
  (wallPath_adapted L.raw δ yCut T ℱ L.raw_adapted L.raw_continuous i).adapted

theorem stoppedWall_domain (i : Fin (n+1)) (ω : Ω) (t : ℝ≥0) :
    stoppedWall L δ i ω t ∈ Icc wall yCut := L.domain i ω _

theorem stoppedWall_initial (i : Fin (n+1)) (ω : Ω) : stoppedWall L δ i ω 0 = y i := by
  change L.raw (min 0 _) ω i = y i
  rw [zero_min,L.raw_initial]

theorem stoppedWall_strictMono (hδ : 0 < δ) (hGap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (ω : Ω) (t : ℝ≥0) : StrictMono (fun i => stoppedWall L δ i ω t) :=
  walls_strictMono L.raw δ yCut T L.raw_continuous hδ (fun ω i => by rw [L.raw_initial]; exact hGap i) ω t

theorem raw_strictMono (hδ : 0 < δ) (hGap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (ω : Ω) {t : ℝ≥0} (ht : t ≤ lowerClock L.raw δ yCut T ω) :
    StrictMono (L.raw t ω) := by
  rw [← walls_eq_raw L.raw δ yCut T ω ht]
  exact L.stoppedWall_strictMono δ hδ hGap ω t

/-- The exact source lower regulators on the closed common prefix.
The higher Y coordinates solve ordinary autonomous interior equations there. -/
theorem inactive_pushes (hδ : 0 < δ) (hGap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc) :
    ∀ᵐ ω ∂P, ∀ i t, t ≤ lowerClock L.raw δ yCut T ω →
      (L.equation i).upperPush ω t = 0 ∧
      (i ≠ 0 → (L.equation i).lowerPush ω t = 0) := by
  have hEU := ae_all_iff.mpr fun i => (L.equation i).upper_contact
  have hEL := ae_all_iff.mpr fun i => (L.equation i).lower_contact
  have hCU := ae_all_iff.mpr fun i => (L.equation i).continuous_upper
  have hCL := ae_all_iff.mpr fun i => (L.equation i).continuous_lower
  have hZU := ae_all_iff.mpr fun i => (L.equation i).upper_zero
  have hZL := ae_all_iff.mpr fun i => (L.equation i).lower_zero
  filter_upwards [hEU,hEL,hCU,hCL,hZU,hZL] with ω hEU hEL hCU hCL hZU hZL i t ht
  have htT := ht.trans (lowerClock_le_horizon L.raw δ yCut T ω)
  constructor
  · apply regulator_zero_through_of_no_contact ((L.equation i).upperPush ω) (hCU i) (hZU i) htT
      (hEU i)
    intro s hs hc
    have hsp := boundedClosedExitTime_before (fun t ω => yCut-L.raw t ω i) T ω s
      (hs.trans_le (ht.trans (lowerClock_le_right L.raw δ yCut T ω i)))
    change L.raw s ω i = yCut at hc
    change 0 < yCut-L.raw s ω i at hsp
    rw [hc,sub_self] at hsp
    exact (lt_irrefl 0) hsp
  · intro hi
    apply regulator_zero_through_of_no_contact ((L.equation i).lowerPush ω) (hCL i) (hZL i) htT
      (hEL i)
    intro s hs hc
    change L.raw s ω i = wall at hc
    have h0 : (0 : Fin (n+1)) < i := lt_of_le_of_ne (Fin.zero_le i) hi.symm
    have hS : L.raw s ω 0 < L.raw s ω i := L.raw_strictMono δ hδ hGap ω (hs.le.trans ht) h0
    rw [hc] at hS
    exact (not_lt_of_ge (L.domain 0 ω s).1) hS

end LowerPrefix

end InterlacingDiffusions.Stochastic.EqualRegularLeftStage
