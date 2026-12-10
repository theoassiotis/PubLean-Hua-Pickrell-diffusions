module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftCoefficients
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftDriverReflection
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeUniqueness
public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw

/-! Reflection of the actual stopped and exhausted scalar interior
lifetime, retaining the source driver and strict killing convention
after the deterministic sign change. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Spatial reflection preserves the exact capped first exit through the
two swapped endpoints. -/
theorem scalarInteriorExit_reflectSpace {Ω : Type*}
    (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0) :
    scalarInteriorExit (fun t ω => -X t ω) (-u) (-l) T =
      scalarInteriorExit X l u T := by
  unfold scalarInteriorExit scalarInteriorSensor
  congr 1
  funext t ω
  simp only [neg_sub_neg, min_comm]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

local notation "han" => (fun t => (hBa t).neg)
local notation "hn" => indep_brownianIncrement_neg ℱ hind

variable {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}

/-- Reflect the actual stopped SDE with the negative Brownian driver.
The predictable volatility stays the same process. -/
def ScalarStoppedPrefixSDE.reflectSpace
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T) :
    ScalarStoppedPrefixSDE P (-B) hB.neg ℱ han hn
      (fun z => σ (-z)) (fun z => -b (-z)) (-u) (-l) (-x) T where
  path t ω := -S.path t ω
  noise := S.noise
  drift t ω := -S.drift t ω
  integral t ω := -S.integral t ω
  adapted t := (S.adapted t).neg
  continuous_path ω := (S.continuous_path ω).neg
  initial ω := congrArg Neg.neg (S.initial ω)
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted t := (S.drift_adapted t).neg
  drift_continuous := S.drift_continuous.mono fun _ h => h.neg
  noise_prefix := by
    rw [scalarInteriorExit_reflectSpace]
    simpa only [neg_neg] using S.noise_prefix
  drift_prefix := by
    rw [scalarInteriorExit_reflectSpace]
    filter_upwards [S.drift_prefix] with ω h t ht
    simpa only [neg_neg] using congrArg Neg.neg (h t ht)
  integral_adapted t := (S.integral_adapted t).neg
  integral_martingale := S.integral_martingale.neg
  integral_continuous := S.integral_continuous.mono fun _ h => h.neg
  integral_memLp t := (S.integral_memLp t).neg
  integral_terminal t := by
    obtain ⟨H,hH,hInt⟩ := S.integral_terminal t
    refine ⟨H,hH,?_⟩
    rw [itoTerminalIsometry_neg_driver hB ℱ hBa hind H]
    filter_upwards [hInt,Lp.coeFn_neg (itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)]
      with ω hI hIneg
    rw [hIneg]
    exact congrArg Neg.neg hI
  equation := by
    rw [scalarInteriorExit_reflectSpace]
    filter_upwards [S.equation] with ω h t ht
    rw [integral_neg]
    linarith only [h t ht]

@[simp] theorem ScalarStoppedPrefixSDE.reflectSpace_path
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T) (t : ℝ≥0) (ω : Ω) :
    S.reflectSpace.path t ω = -S.path t ω := rfl

variable {a : ℝ → ℝ} {I : Set ℝ} {E : ScalarInteriorExhaustion I x}
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "S" => ScalarInteriorFamily P B hB ℱ hBa hind a b E

/-- The transformed compact prefixes give the actual reflected-space
exhausted interior family on the negated Brownian basis. -/
def ScalarInteriorFamily.reflectSpace (F : S) :
    ScalarInteriorFamily P (-B) hB.neg ℱ han hn aᵣ bᵣ E.reflectSpace where
  prefix_data n := (F.prefix_data n).reflectSpace
  noise_cap := F.noise_cap
  noise_bound := F.noise_bound
  consistent n m hnm := by
    have he (i : ℕ) : scalarInteriorExit (F.prefix_data i).reflectSpace.path
        (E.reflectSpace.lower i) (E.reflectSpace.upper i) (scalarInteriorHorizon i) =
        scalarInteriorExit (F.prefix_data i).path (E.lower i) (E.upper i) (scalarInteriorHorizon i) :=
      scalarInteriorExit_reflectSpace _ _ _ _
    rw [he n,he m]
    filter_upwards [F.consistent n m hnm] with ω hw
    exact ⟨hw.1,fun t ht => congrArg Neg.neg (hw.2 t ht)⟩

@[simp] theorem ScalarInteriorFamily.reflectSpace_clock (F : S) (n : ℕ) :
    F.reflectSpace.clock n = F.clock n :=
  scalarInteriorExit_reflectSpace _ _ _ _

@[simp] theorem ScalarInteriorFamily.reflectSpace_lifetime (F : S) (ω : Ω) :
    F.reflectSpace.lifetime ω = F.lifetime ω := by
  simp only [ScalarInteriorFamily.lifetime,ScalarInteriorFamily.reflectSpace_clock]

/-- Both actual pasted paths agree with sign change throughout the
strictly surviving lifetime. -/
theorem ScalarInteriorFamily.reflectSpace_path_before_lifetime (F : S) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < F.lifetime ω →
      F.reflectSpace.path t ω = -F.path t ω := by
  filter_upwards [F.path_prefix,F.reflectSpace.path_prefix] with ω hF hR t ht
  obtain ⟨n,hClock⟩ := (F.clock_lt_lifetime_coverage ω t).mp ht
  have hn' : t ≤ F.reflectSpace.clock n ω := by
    simpa only [ScalarInteriorFamily.reflectSpace_clock] using hClock.le
  rw [hR n t hn',hF n t hClock.le]
  rfl

/-- The literal killed scalar marginal is transported by spatial negation,
including its strict survival mass. -/
theorem ScalarInteriorFamily.killedLaw_reflectSpace (F : S) (t : ℝ≥0) :
    F.reflectSpace.killedLaw t = (F.killedLaw t).map (fun z => -z) := by
  let A : Set Ω := {ω | (t : WithTop ℝ≥0) < F.lifetime ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const F.lifetime_isStoppingTime.measurable'
  have hm : Measurable (F.path t) := ((F.path_adapted t).mono (ℱ.le t)).measurable
  unfold ScalarInteriorFamily.killedLaw
  simp only [ScalarInteriorFamily.reflectSpace_lifetime]
  rw [Measure.map_map measurable_neg hm]
  apply Measure.map_congr
  apply (ae_restrict_iff' hA).mpr
  filter_upwards [F.reflectSpace_path_before_lifetime] with ω hw hAlive
  exact hw t hAlive

variable {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-x)}
local notation "Sᵣ" => ScalarInteriorFamily P (-B) hB.neg ℱ han hn aᵣ bᵣ Eᵣ

/-- Every actual scalar construction on the negated Brownian basis has
the reflected original killed law, regardless of its compact exhaustion. -/
theorem ScalarInteriorFamily.killedLaw_eq_map_reflectSpace (F : S) (G : Sᵣ)
    (R : ScalarDiffusionRegularOn a b I) (t : ℝ≥0) :
    G.killedLaw t = (F.killedLaw t).map (fun z => -z) :=
  (ScalarInteriorFamily.killedLaw_eq_on_same_basis R.reflectSpace G F.reflectSpace t).trans
    (F.killedLaw_reflectSpace t)

/-- The full absorbed law reflects with the endpoint mass at exact
death. The finite hit value follows from the actual continuous trace. -/
theorem ScalarInteriorFamily.absorbedLaw_eq_map_reflectSpace (F : S) (G : Sᵣ)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) : G.absorbedLaw t = (F.absorbedLaw t).map (fun z => -z) := by
  have hF := F.absorbedPath_continuous_ae hNull R
  have hG := G.absorbedPath_continuous_ae hNull R.reflectSpace
  have hSame := ScalarInteriorFamily.lifetime_path_unique_of_regular R.reflectSpace F.reflectSpace G
  have hm : Measurable (F.absorbedPath t) :=
    F.absorbedPath_jointlyMeasurable.comp (measurable_prodMk_left (x := t))
  unfold ScalarInteriorFamily.absorbedLaw
  rw [Measure.map_map measurable_neg hm]
  apply Measure.map_congr
  filter_upwards [hF,hG,hSame,F.reflectSpace_path_before_lifetime] with ω hFc hGc hSame hPaths
  have hLifetime : G.lifetime ω = F.lifetime ω := hSame.1.symm.trans (F.reflectSpace_lifetime ω)
  have hPre (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < F.lifetime ω) :
      G.absorbedPath s ω = -(F.absorbedPath s ω) := by
    have hGlt : (s : WithTop ℝ≥0) < G.lifetime ω := hLifetime.symm ▸ hs
    have hFlt : (s : WithTop ℝ≥0) < F.reflectSpace.lifetime ω := (F.reflectSpace_lifetime ω).symm ▸ hs
    simp only [ScalarInteriorFamily.absorbedPath,ite_eq_left hGlt,ite_eq_left hs]
    rw [← hSame.2 s hFlt,hPaths s hs,EReal.coe_neg]
  change G.absorbedPath t ω = -(F.absorbedPath t ω)
  by_cases ht : (t : WithTop ℝ≥0) < F.lifetime ω
  · exact hPre t ht
  · have hFinite : F.lifetime ω ≠ ⊤ := by
      intro htop
      exact ht (by rw [htop]; exact WithTop.coe_lt_top t)
    obtain ⟨T,hT⟩ := WithTop.ne_top_iff_exists.mp hFinite
    have hPos : 0 < T := by
      have hp := F.lifetime_pos ω
      rwa [← hT,← WithTop.coe_zero,WithTop.coe_lt_coe] at hp
    let : NeBot (𝓝[<] T) := nhdsLT_neBot_of_exists_lt ⟨0,hPos⟩
    have hEq : (fun s => G.absorbedPath s ω) =ᶠ[𝓝[<] T] (fun s => -(F.absorbedPath s ω)) := by
      filter_upwards [self_mem_nhdsWithin (s := Iio T)] with s hs
      exact hPre s (hT ▸ WithTop.coe_lt_coe.mpr hs)
    have hEnd := tendsto_nhds_unique (hGc.continuousWithinAt.tendsto.congr' hEq)
      ((continuous_neg.comp hFc).continuousWithinAt (s := Iio T)).tendsto
    have hTg : ¬(T : WithTop ℝ≥0) < G.lifetime ω := by rw [hLifetime,← hT]; exact lt_irrefl _
    have hTf : ¬(T : WithTop ℝ≥0) < F.lifetime ω := by rw [← hT]; exact lt_irrefl _
    simp only [Function.comp_apply,ScalarInteriorFamily.absorbedPath,ite_eq_right hTg,ite_eq_right hTf] at hEnd
    have htg : ¬(t : WithTop ℝ≥0) < G.lifetime ω := hLifetime.symm ▸ ht
    simpa only [ScalarInteriorFamily.absorbedPath,ite_eq_right htg,ite_eq_right ht] using hEnd

end InterlacingDiffusions.Stochastic
