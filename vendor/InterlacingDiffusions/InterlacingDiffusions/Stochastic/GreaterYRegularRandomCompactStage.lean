module

public import InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomLowerBasis

/-! Actual compact stages for a random initial lower row on a uniform
positive-gap chart. The lower coordinates reflect at both physical
walls and the upper coordinates reflect only at adjacent lower paths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.GreaterYRegularRandomCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {T : ℝ≥0} {y : Ω → Fin (n+1) → ℝ}

local notation "σ" => fun z : ℝ => Real.sqrt (2*a z)
local notation "J" => Icc l u

/-- The genuine fixed-wall lower equations on this horizon. -/
abbrev LowerPrefixes
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a d : ℝ → ℝ) (l u : ℝ) (T : ℝ≥0) (y : Ω → Fin (n+1) → ℝ) :=
  ∀ i, EqualRegularLeftStage.RandomFixedWallPrefix P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun z => Real.sqrt (2*a z)) d l u T (fun ω => y ω i)

variable (Y : LowerPrefixes P B hB ℱ hBa hind a d l u T y)

def lowerPath (s : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (Y i).equation.path s ω

theorem lowerPath_initial (ω : Ω) : lowerPath Y 0 ω = y ω :=
  funext fun i => (Y i).initial ω

theorem lowerPath_continuous (ω : Ω) : Continuous (fun s => lowerPath Y s ω) :=
  continuous_pi fun i => (Y i).continuous ω

theorem lowerPath_adapted : StronglyAdapted ℱ (lowerPath Y) := fun s => by
  let : MeasurableSpace Ω := ℱ s
  exact (Measurable.of_eval fun i => ((Y i).equation.adapted s).measurable).stronglyMeasurable

/-- Both upper walls stop at the same positive lower-gap cutoff. -/
def stoppedWall (δ : ℝ) (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun s => stoppedInterlacingWalls δ (lowerPath Y) T s ω i,
    (continuous_apply i).comp ((lowerPath_continuous Y ω).comp (continuous_id.min continuous_const))⟩

theorem stoppedWall_adapted (δ : ℝ) (i : Fin (n+1)) :
    Adapted ℱ (fun s ω => stoppedWall Y δ i ω s) := by
  let τ (ω : Ω) := (interlacingGapExit δ (lowerPath Y) T ω : WithTop ℝ≥0)
  have hτ : IsStoppingTime ℱ τ := interlacingGapExit_isStoppingTime ℱ δ
    (lowerPath Y) (lowerPath_adapted Y) (lowerPath_continuous Y) T
  have hS := (lowerPath_adapted Y).stoppedProcess (lowerPath_continuous Y) hτ
  intro s
  have he : (fun ω => stoppedWall Y δ i ω s) = fun ω => stoppedProcess (lowerPath Y) τ s ω i := by
    funext ω
    simp only [stoppedProcess,τ,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
    rfl
  change Measurable[ℱ s] (fun ω => stoppedWall Y δ i ω s)
  rw [he]
  exact ((continuous_apply i).comp_stronglyMeasurable (hS s)).measurable

theorem stoppedWall_initial (δ : ℝ) (i : Fin (n+1)) (ω : Ω) :
    stoppedWall Y δ i ω 0 = y ω i := by
  simpa only [stoppedWall,stoppedInterlacingWalls,ContinuousMap.coe_mk,zero_min] using
    congrFun (lowerPath_initial Y ω) i

theorem stoppedWall_domain (δ : ℝ) (i : Fin (n+1)) (ω : Ω) (s : ℝ≥0) :
    stoppedWall Y δ i ω s ∈ J := (Y i).domain ω _

theorem stoppedWalls_separated {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ ω (i : Fin n), 2*δ ≤ y ω i.succ-y ω i.castSucc)
    (i : Fin n) (ω : Ω) (s : ℝ≥0) :
    stoppedWall Y δ i.castSucc ω s < stoppedWall Y δ i.succ ω s := by
  have h := interlacingGapExit_gaps δ hδ (lowerPath Y) (lowerPath_continuous Y)
    (fun ω i => by rw [lowerPath_initial]; exact hgap ω i) T ω _ (min_le_right s _) i
  exact sub_pos.mp (hδ.trans_le h)

omit Y in
/-- Construct the actual random reflected lower coordinates and the
adjacent moving upper equations on the original drivers. The uniform
gap is a local condition on the initial chart. -/
theorem exists_randomCompactStage
    (E : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (hlu : l < u) (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb Ld : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hd : LipschitzOnWith Ld E.dualDrift (Ioo l u))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hY : Measurable[ℱ 0] y) (hYJ : ∀ ω i, y ω i ∈ J)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ ω (i : Fin n), 2*δ ≤ y ω i.succ-y ω i.castSucc)
    (x : Fin n → ℝ) (hxy : ∀ ω, greaterYInterlaces x (y ω))
    (XB : Fin n → ℝ≥0 → Ω → ℝ) (hXB : ∀ i, IsBrownianReal (XB i) P)
    (hXBa : ∀ i, StronglyAdapted ℱ (XB i))
    (hindX : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P) :
    ∃ Y : LowerPrefixes P B hB ℱ hBa hind a E.dualDrift l u T y,
      Nonempty (CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX σ b l u T
        (fun i => stoppedWall Y δ i.castSucc) (fun i => stoppedWall Y δ i.succ) (fun i _ => x i)) := by
  obtain ⟨Lσ,hNoiseLip⟩ := EqualFiniteMixedRandomStage.exists_compact_noise_lipschitz E
  have hDc := EqualFiniteMixedRandomStage.dual_lipschitzOn_Icc E hlu Ld hd
  let : MeasurableSpace Ω := ℱ 0
  have hYi (i : Fin (n+1)) := EqualRegularLeftStage.exists_randomFixedWallPrefix_of_lipschitzOn
    (hB := hB i) (hBa := hBa i) (hind := hind i) hNull σ E.dualDrift l u hlu Lσ Ld hNoiseLip hDc
    T (fun ω => y ω i) (((measurable_pi_apply i).comp hY).stronglyMeasurable) (fun ω => hYJ ω i)
  let Y : LowerPrefixes P B hB ℱ hBa hind a E.dualDrift l u T y := fun i => (hYi i).some
  obtain ⟨K,hBc,hσ,hN⟩ := TwoRegularJointStage.exists_closed_coefficients
    R hlu Dₗ Dᵤ Lb hb
  refine ⟨Y,?_⟩
  exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull b σ l u hlu.le
    Lb hBc hσ scalarLinearYWModulus K (fun z hz v hv _ => hN z hz v hv)
    (fun i _ => x i) (fun _ => stronglyMeasurable_const)
    (fun i => stoppedWall Y δ i.castSucc) (fun i => stoppedWall Y δ i.succ)
    (fun i => stoppedWall_adapted Y δ i.castSucc) (fun i => stoppedWall_adapted Y δ i.succ) T
    (fun i ω s _ => stoppedWalls_separated Y hδ hgap i ω s)
    (fun i ω => by simpa only [stoppedWall_initial] using (hxy ω i).1)
    (fun i ω => by simpa only [stoppedWall_initial] using (hxy ω i).2)
    (fun i ω s _ => ⟨(stoppedWall_domain Y δ i.castSucc ω s).1,
      (stoppedWall_domain Y δ i.succ ω s).2⟩)

end InterlacingDiffusions.Stochastic.GreaterYRegularRandomCompactStage
