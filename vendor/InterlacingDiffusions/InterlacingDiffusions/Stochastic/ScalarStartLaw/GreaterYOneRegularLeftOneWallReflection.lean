module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftCoefficients
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftDriverReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeSemigroup
public import InterlacingDiffusions.Stochastic.OneWallAbsorbedLaw

/-! Spatial reflection of the original one-wall scalar lifetime, including
the actual path, fixed-end regulator and surviving scalar marginal. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*}

/-- Reflecting and exchanging the two ends preserves the opposite
artificial first hit, with its original cap. -/
theorem compactScalarOneWallExit_reflectSpace
    (isLower : Bool) (l u : ℝ) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    compactScalarOneWallExit (!isLower) (-u) (-l) (fun t ω => -X t ω) T =
      compactScalarOneWallExit isLower l u X T := by
  have hl : halfLineSensor false (-l) (fun t ω => -X t ω) = halfLineSensor true l X := by
    funext t ω
    change -l - -X t ω = X t ω - l
    ring
  have hu : halfLineSensor true (-u) (fun t ω => -X t ω) = halfLineSensor false u X := by
    funext t ω
    change -X t ω - -u = u - X t ω
    ring
  cases isLower <;> simp [compactScalarOneWallExit,halfLineExitClock,hl,hu]

private theorem compactScalarOneWall_reflectSpace (isLower : Bool) (l u : ℝ) :
    (fun ω : Ω => -compactScalarOneWall isLower l u ω) =
      compactScalarOneWall (!isLower) (-u) (-l) := by
  funext ω
  ext t
  cases isLower <;> rfl

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

local notation "han" => (fun t => (hBa t).neg)
local notation "hn" => indep_brownianIncrement_neg ℱ hind

variable {σ b : ℝ → ℝ} {isLower : Bool} {wallPath : Ω → C(ℝ≥0,ℝ)} {cutoff : Ω → ℝ≥0}

/-- The single genuine regulator is unchanged under state and driver
negation, while its contribution to the scalar equation changes sign. -/
def OneWallPrefixEquation.reflectSpace
    (S : OneWallPrefixEquation P B hB ℱ hBa hind σ b isLower wallPath cutoff) :
    OneWallPrefixEquation P (-B) hB.neg ℱ han hn
      (fun z => σ (-z)) (fun z => -b (-z)) (!isLower) (fun ω => -wallPath ω) cutoff where
  path t ω := -S.path t ω
  noise := S.noise
  drift t ω := -S.drift t ω
  push := S.push
  adapted t := (S.adapted t).neg
  continuous_path := S.continuous_path.mono fun _ h => h.neg
  continuous_push := S.continuous_push
  push_zero := S.push_zero
  push_adapted := S.push_adapted
  wall_bound := by
    filter_upwards [S.wall_bound] with ω h t ht
    cases isLower <;> exact neg_le_neg (h t ht)
  contact := S.contact.mono fun _ h => h.mono fun _ ht => congrArg Neg.neg ht
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted t := (S.drift_adapted t).neg
  drift_continuous := S.drift_continuous.mono fun _ h => h.neg
  drift_integrable := S.drift_integrable.mono fun _ h s t => (h s t).neg
  noise_prefix := by
    filter_upwards [S.noise_prefix] with ω h t ht
    simpa only [neg_neg] using h t ht
  drift_prefix := by
    filter_upwards [S.drift_prefix] with ω h t ht
    simpa only [neg_neg] using congrArg Neg.neg (h t ht)
  integral_equation := by
    have h := continuousLocalIto_neg_driver hB ℱ hBa hind S.noise S.noise_adapted S.noise_continuous
    filter_upwards [S.integral_equation,h] with ω hOrig hRef T hT
    rw [integral_neg,hRef T]
    have hh := hOrig T hT
    cases isLower <;> (simp at hh ⊢; linarith only [hh])

variable {l u : ℝ} {ξ : Ω → ℝ}

/-- The actual compact one-wall capsule transports its path, regulator
and every original-coefficient prefix certificate. -/
def CompactScalarOneWallSolution.reflectSpace
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u ξ) :
    CompactScalarOneWallSolution P (-B) hB.neg ℱ han hn
      (fun z => σ (-z)) (fun z => -b (-z)) (!isLower) (-u) (-l) (fun ω => -ξ ω) where
  path ω := -S.path ω
  push := S.push
  adapted t := (S.adapted t).neg
  initial ω := congrArg Neg.neg (S.initial ω)
  push_adapted := S.push_adapted
  push_continuous := S.push_continuous
  push_zero := S.push_zero
  wall_bound := by
    filter_upwards [S.wall_bound] with ω h t
    cases isLower <;> exact neg_le_neg (h t)
  contact := by
    filter_upwards [S.contact] with ω h
    filter_upwards [h] with t ht
    cases isLower <;> exact congrArg Neg.neg ht
  prefix_equation T := by
    simp only [ContinuousMap.neg_apply]
    rw [compactScalarOneWallExit_reflectSpace,← compactScalarOneWall_reflectSpace]
    obtain ⟨Q,hQ,hK⟩ := S.prefix_equation T
    refine ⟨Q.reflectSpace,?_,hK⟩
    funext t ω
    exact congrArg (fun f : ℝ≥0 → Ω → ℝ => -f t ω) hQ

variable {I : Set ℝ} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
local notation "F" => ScalarOneWallFamily P B hB ℱ hBa hind σ b W ξ

@[simp] theorem reflectedExhaustion_lower (W : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    W.reflectSpace.lower n = -W.upper n := by
  cases isLower <;> rfl

@[simp] theorem reflectedExhaustion_upper (W : ScalarOneWallExhaustion I isLower wall) (n : ℕ) :
    W.reflectSpace.upper n = -W.lower n := by
  cases isLower <;> rfl

private theorem scalarOneWallClock_reflectSpace (X : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    scalarOneWallClock W.reflectSpace n (fun t ω => -X t ω) = scalarOneWallClock W n X := by
  unfold scalarOneWallClock
  rw [reflectedExhaustion_lower,reflectedExhaustion_upper]
  exact compactScalarOneWallExit_reflectSpace _ _ _ _ _

/-- The maximal one-wall scalar construction transports all its
actual cutoffs and all its increasing pushes. -/
def ScalarOneWallFamily.reflectSpace (S : F) :
    ScalarOneWallFamily P (-B) hB.neg ℱ han hn (fun z => σ (-z)) (fun z => -b (-z))
      W.reflectSpace (fun ω => -ξ ω) where
  initial_mem n ω := by
    rw [reflectedExhaustion_lower,reflectedExhaustion_upper]
    exact ⟨neg_le_neg (S.initial_mem n ω).2,neg_le_neg (S.initial_mem n ω).1⟩
  initial_gap n ω := by
    cases isLower <;> exact neg_lt_neg (S.initial_gap n ω)
  compact n := (reflectedExhaustion_lower W n).symm ▸
    (reflectedExhaustion_upper W n).symm ▸ (S.compact n).reflectSpace
  consistent n m hnm := by
    have hx (i : ℕ) (ω : Ω) : ((reflectedExhaustion_lower W i).symm ▸
        (reflectedExhaustion_upper W i).symm ▸ (S.compact i).reflectSpace :
        CompactScalarOneWallSolution P (-B) hB.neg ℱ han hn
          (fun z => σ (-z)) (fun z => -b (-z)) (!isLower)
          (W.reflectSpace.lower i) (W.reflectSpace.upper i) (fun ω => -ξ ω)).path ω =
        -(S.compact i).path ω := by
      cases isLower <;> rfl
    have hk (i : ℕ) (ω : Ω) : ((reflectedExhaustion_lower W i).symm ▸
        (reflectedExhaustion_upper W i).symm ▸ (S.compact i).reflectSpace :
        CompactScalarOneWallSolution P (-B) hB.neg ℱ han hn
          (fun z => σ (-z)) (fun z => -b (-z)) (!isLower)
          (W.reflectSpace.lower i) (W.reflectSpace.upper i) (fun ω => -ξ ω)).push ω =
        (S.compact i).push ω := by
      cases isLower <;> rfl
    simp only [hx,hk,ContinuousMap.neg_apply,scalarOneWallClock_reflectSpace]
    filter_upwards [S.consistent n m hnm] with ω h
    exact ⟨h.1,fun t ht => ⟨congrArg Neg.neg (h.2 t ht).1,(h.2 t ht).2⟩⟩

@[simp] theorem ScalarOneWallFamily.reflectSpace_compact_path (S : F) (n : ℕ) (ω : Ω) :
    (S.reflectSpace.compact n).path ω = -(S.compact n).path ω := by
  cases isLower <;> rfl

@[simp] theorem ScalarOneWallFamily.reflectSpace_compact_push (S : F) (n : ℕ) (ω : Ω) :
    (S.reflectSpace.compact n).push ω = (S.compact n).push ω := by
  cases isLower <;> rfl

@[simp] theorem ScalarOneWallFamily.reflectSpace_clock (S : F) (n : ℕ) :
    S.reflectSpace.clock n = S.clock n := by
  simp only [ScalarOneWallFamily.clock,ScalarOneWallFamily.reflectSpace_compact_path,
    ContinuousMap.neg_apply,scalarOneWallClock_reflectSpace]

@[simp] theorem ScalarOneWallFamily.reflectSpace_lifetime (S : F) (ω : Ω) :
    S.reflectSpace.lifetime ω = S.lifetime ω := by
  simp only [ScalarOneWallFamily.lifetime,ScalarOneWallFamily.reflectSpace_clock]

theorem ScalarOneWallFamily.reflectSpace_path_push_before_lifetime (S : F) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      S.reflectSpace.path t ω = -S.path t ω ∧ S.reflectSpace.push t ω = S.push t ω := by
  filter_upwards [S.path_push_prefix,S.reflectSpace.path_push_prefix] with ω hS hR t ht
  obtain ⟨n,hClock⟩ := (S.clock_lt_lifetime_coverage ω t).mp ht
  have hn' : t ≤ S.reflectSpace.clock n ω := by
    simpa only [ScalarOneWallFamily.reflectSpace_clock] using hClock.le
  rw [(hR n t hn').1,(hR n t hn').2,(hS n t hClock.le).1,(hS n t hClock.le).2]
  simp only [ScalarOneWallFamily.reflectSpace_compact_path,ScalarOneWallFamily.reflectSpace_compact_push,
    ContinuousMap.neg_apply,and_self]

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "dᵣ" => fun z : ℝ => -d (-z)
local notation "han" => (fun t => (hBa t).neg)
local notation "hn" => indep_brownianIncrement_neg ℱ hind

/-- A start in the half-closed physical interval reflects to the physical
interval of the opposite orientation. -/
def reflectedOneWallStart (x : ↑(insert wall I : Set ℝ)) : ↑(insert (-wall) Iᵣ : Set ℝ) :=
  ⟨-x.val,by
    rcases mem_insert_iff.mp x.property with hx | hx
    · exact mem_insert_iff.mpr (Or.inl (congrArg Neg.neg hx))
    · exact mem_insert_iff.mpr (Or.inr (by simpa only [mem_preimage,neg_neg] using hx))⟩

/-- Actual one-wall transition laws in opposite orientations are related
by spatial negation, even from the physical reflecting wall. -/
theorem law_eq_map_reflectSpace
    (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
    {Wᵣ : ScalarOneWallExhaustion Iᵣ (!isLower) (-wall)}
    (Yᵣ : OneWallLifetimeKernelFamily aᵣ dᵣ Wᵣ hB.neg ℱ han hn)
    (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) :
    Yᵣ.law (reflectedOneWallStart x) t = (Y.law x t).map (fun z => -z) := by
  let S := Y.actual x
  rw [Yᵣ.law_eq_of_same_basis R.reflectSpace (ScalarRegularEndpointLimits.reflectSpace R D)
    L (lipschitzOnWith_reflectSpace hb) hρ (scalarNoiseBound_reflectSpace hNoise)
    (reflectedOneWallStart x) t S.reflectSpace,OneWallLifetimeKernelFamily.law]
  have hA : MeasurableSet {ω | (t : WithTop ℝ≥0) < S.lifetime ω} :=
    measurableSet_lt measurable_const S.lifetime_isStoppingTime.measurable'
  have hm : Measurable (S.path t) := ((S.path_adapted t).mono (ℱ.le t)).measurable
  change Measure.map (S.reflectSpace.path t) _ =
    (Measure.map (S.path t) (P.restrict {ω | (t : WithTop ℝ≥0) < S.lifetime ω})).map (fun z => -z)
  rw [Measure.map_map measurable_neg hm]
  simp only [ScalarOneWallFamily.reflectSpace_lifetime]
  apply Measure.map_congr
  apply (ae_restrict_iff' hA).mpr
  filter_upwards [S.reflectSpace_path_push_before_lifetime] with ω hω hAlive
  exact (hω t hAlive).1

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
