module

public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperExhaustion

/-! The autonomous lower row for the greater-Y absorbing-right problem.
The right physical wall belongs to the reflected coordinate state, and
the left nonarrival removes every coordinate lifetime from the killing event. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 240000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open GreaterYOneRegularRightStage

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {W : ScalarOneWallExhaustion I false wall}
  (V : ∀ i, OneWallLifetimeKernelFamily a d W (hB i) ℱ (hBa i) (hind i))
  (x : interiorStrictChamber (insert wall I) (n+1))

local notation "initialLower" => (fun i => (⟨x.val i,x.property.2 i⟩ : ↑(insert wall I : Set ℝ)))
local notation "lawPath" => oneWallUpperVectorPath V initialLower

variable (R : ScalarDiffusionRegularOn a b I) (Rd : ScalarDiffusionRegularOn a d I)
  (Dd : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (q₀ : I)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "kDualPos" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "hSigma" => regularAbsorbing_oneWall_dual_oppositeSigma
  (isLower := false) R Rd hd hc hk q₀ hN

include R Rd Dd hd hc hk hN in
/-- The actual dual coordinate families have infinite lifetimes on the
original basis by the primal left nonentrance condition. -/
theorem regularAbsorbingRight_lowerCoordinate_lifetime_eq_top_ae (i : Fin (n+1)) :
    ∀ᵐ ω ∂P, ((V i).actual (initialLower i)).lifetime ω = ⊤ :=
  ((V i).actual (initialLower i)).lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top
    Rd Dd hc kDualPos q₀.property hSigma

include R Rd Dd hd hc hk hN in
/-- A common stage exhaustion selected to cover a given initial row
has the same actual scalar paths as the families used in the Borel source
kernel. Equality holds on the same Brownian basis and simultaneously in
time, by the common chart recovery and opposite-end nonarrival. -/
theorem ae_regularAbsorbingRight_stageLowerPaths_eq
    (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → (Real.sqrt (a r) - Real.sqrt (a s))^2 ≤ ρ |r-s|)
    {Wstage : ScalarOneWallExhaustion I false wall}
    (F : ∀ i, ScalarOneWallFamily P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun r => Real.sqrt (2*a r)) d Wstage (fun _ => x.val i)) :
    ∀ᵐ ω ∂P, ∀ t i, (F i).path t ω = lawPath t ω i := by
  have hEach (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t, (F i).path t ω = lawPath t ω i := by
    have hStage := oneWallLifetimeChart_recovers_source (V i).charts Rd Dd L hbd hρ hNoise (F i)
    have hActual := oneWallLifetimeChart_recovers_source (V i).charts Rd Dd L hbd hρ hNoise
      ((V i).actual (initialLower i))
    filter_upwards [hStage,hActual,regularAbsorbingRight_lowerCoordinate_lifetime_eq_top_ae
      V x R Rd Dd hd hc hk q₀ hN i] with ω hs ha ht t
    have hSup : (t : WithTop ℝ≥0) < ⨆ j, (oneWallLifetimeChartClock
        (V i).charts j (x.val i) ω : WithTop ℝ≥0) := by
      rw [ha.1,ht]
      exact WithTop.coe_lt_top _
    obtain ⟨j,hj⟩ := lt_iSup_iff.mp hSup
    have hclock := (WithTop.coe_lt_coe.mp hj).le
    exact (hs.2 j t hclock).symm.trans (ha.2 j t hclock)
  exact (ae_all_iff.mpr hEach).mono fun _ h t i => h i t

variable (Y : LowerRow ℱ n I wall (fun (_ : Ω) => x.val))
  (hY : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin (n+1)),
    Y.path t ω i = ((V i).actual ⟨x.val i,x.property.2 i⟩).path t ω)

include V hY R Rd Dd hd hc hk hN in
/-- Survival through a deterministic observation includes equality in the
first-collision killing convention. This holds simultaneously in time. -/
theorem regularAbsorbingRight_lowerSurvival_ae :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < Y.collisionTime ω ↔
      ω ∈ oneWallUpperSurvival V initialLower t := by
  filter_upwards [hY,ae_all_iff.mpr (regularAbsorbingRight_lowerCoordinate_lifetime_eq_top_ae
    V x R Rd Dd hd hc hk q₀ hN)] with ω hp hLife t
  have hpv (s : ℝ≥0) : Y.path s ω = lawPath s ω := funext (hp s)
  have he : ω ∈ collisionEvent Y.path t ↔ ω ∈ collisionEvent lawPath t := by
    constructor
    · rintro ⟨s,hs,hc⟩
      exact ⟨s,hs,by rwa [← hpv s]⟩
    · rintro ⟨s,hs,hc⟩
      exact ⟨s,hs,by rwa [hpv s]⟩
  rw [Y.lt_collisionTime_iff]
  change (ω ∉ collisionEvent Y.path t) ↔
    (ω ∉ collisionEvent lawPath t) ∧ ∀ i, (t : WithTop ℝ≥0) < ((V i).actual (initialLower i)).lifetime ω
  refine ⟨fun hl => ⟨fun h => hl (he.mpr h),fun i => ?_⟩,fun hr h => hr.1 (he.mp h)⟩
  rw [hLife i]
  exact WithTop.coe_lt_top t

include V hY R Rd Dd hd hc hk hN in
/-- Earlier-event restrictions of the repaired lower row coincide with
the original scalar-family observations on their common live event. -/
theorem map_regularAbsorbingRight_lower_survival_restrict (S : Set Ω) (t : ℝ≥0) :
    Measure.map (Y.path t) (P.restrict (S ∩ {ω | (t : WithTop ℝ≥0) < Y.collisionTime ω})) =
      Measure.map (lawPath t) (P.restrict (S ∩ oneWallUpperSurvival V initialLower t)) := by
  have he : (S ∩ {ω | (t : WithTop ℝ≥0) < Y.collisionTime ω}) =ᵐ[P]
      S ∩ oneWallUpperSurvival V initialLower t := by
    filter_upwards [regularAbsorbingRight_lowerSurvival_ae V x R Rd Dd hd hc hk q₀ hN Y hY]
      with ω ht
    exact propext (and_congr_right fun _ => ht t)
  rw [Measure.restrict_congr_set he]
  exact Measure.map_congr (ae_restrict_of_ae (hY.mono fun ω hp => funext (hp t)))

include V hY R Rd Dd hd hc hk hN in
/-- At a fixed positive time, none of the reflected lower coordinates
has mass at the physical wall, even for a wall start. -/
theorem ae_regularAbsorbingRight_lowerPath_mem_interior {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, ∀ i, Y.path t ω i ∈ I := by
  apply ae_all_iff.mpr
  intro i
  let U := (V i).actual (initialLower i)
  have hAbsMeas : Measurable (U.absorbedPath t) :=
    U.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := t))
  have hAtom : (Measure.map (U.absorbedPath t) P) {(wall : EReal)} = 0 :=
    U.absorbedLaw_singleton_of_mem Rd Dd ht (mem_insert wall I)
  rw [Measure.map_apply hAbsMeas (measurableSet_singleton _)] at hAtom
  have hNoWall : ∀ᵐ ω ∂P, U.absorbedPath t ω ≠ (wall : EReal) := by
    rw [ae_iff]
    simpa only [not_not,preimage,mem_singleton_iff] using hAtom
  filter_upwards [hY,hNoWall,regularAbsorbingRight_lowerCoordinate_lifetime_eq_top_ae
    V x R Rd Dd hd hc hk q₀ hN i] with ω hp hn hTop
  have hLive : (t : WithTop ℝ≥0) < U.lifetime ω := by
    rw [show U.lifetime ω = ⊤ from hTop]
    exact WithTop.coe_lt_top t
  have hPath : U.absorbedPath t ω = (Y.path t ω i : EReal) := by
    rw [ScalarOneWallFamily.absorbedPath,ite_eq_left hLive,hp t i]
  exact (mem_insert_iff.mp (Y.domain ω t i)).resolve_left fun he =>
    hn (hPath.trans (congrArg Real.toEReal he))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
