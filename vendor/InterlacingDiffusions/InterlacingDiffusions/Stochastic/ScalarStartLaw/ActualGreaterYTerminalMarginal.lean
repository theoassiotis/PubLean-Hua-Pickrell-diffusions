module

public import InterlacingDiffusions.Analysis.GreaterYBlockProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualAbsorbedTerminalMarginal

/-! The nonregular opposite unequal-size block projects to the actual
dual collision-killed kernel through compact terminal X gaps. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (hv : v ∈ I)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k


private theorem integral_primitive_on_Icc
    {f F₀ : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u)
    (hCont : ContinuousOn f (Icc l u)) (hDeriv : ∀ r ∈ Icc l u, HasDerivAt F₀ (f r) r) :
    IntegrableOn f (Icc l u) ∧ (∫ r in Icc l u, f r) = F₀ u-F₀ l := by
  have hi : IntegrableOn f (Icc l u) volume := hCont.integrableOn_compact isCompact_Icc
  have hF : ContinuousOn F₀ (Icc l u) :=
    fun r hr => (hDeriv r hr).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu hF
    (fun r hr => hDeriv r (Ioo_subset_Icc_self hr))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hlu).mpr hi)
  rw [intervalIntegral.integral_of_le hlu,← integral_Icc_eq_integral_Ioc] at h
  exact ⟨hi,h⟩

variable {n : ℕ}
local notation "weak" => {w : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces w.1 w.2}
local notation "q" => fun t x xp y z => diffusionBlockDensity (greaterYRankStep n)
  (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y z

include hv in
theorem integral_actual_absorbedGreaterYDensity_terminal
    (hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin n → ℝ) (y z : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hz : ∀ i, z i ∈ I) (hOrder : Monotone z) :
    IntegrableOn (fun xp => q t x xp y z) (fibre z) ∧
    (∫ xp in fibre z, q t x xp y z) = determinantKernel (phat t) y z := by
  have hBox (j : Fin n) : Icc (z j.castSucc) (z j.succ) ⊆ I :=
    R.ordConnected.out (hz j.castSucc) (hz j.succ)
  have hP (i j : Fin n) := integral_primitive_on_Icc (hOrder j.castSucc_lt_succ.le)
    ((actualLifetimeRegularDensity_continuousOn_terminal F R hNull hc hk ht ⟨x i,hx i⟩).mono (hBox j))
    (fun u hu => actual_absorbedCDF_terminal_deriv F R hNull hc hk ht ⟨x i,hx i⟩ ⟨u,hBox j hu⟩)
  have hC (i : Fin (n+1)) (j : Fin n) := integral_primitive_on_Icc (hOrder j.castSucc_lt_succ.le)
    ((actual_diffusionTerminalC_continuousOn F R hNull hc hk ht ⟨y i,hy i⟩).mono (hBox j))
    (fun u hu => actual_diffusionTerminalPrimitive_hasDerivAt_of_nonregular F G R hNull hc hk hv hL hU
      ht ⟨y i,hy i⟩ ⟨u,hBox j hu⟩)
  exact integral_diffusionGreaterYDensity_terminal_of_primitives (p t) (F.absorbedRealCDF t) (phat t) mhat
    x y z (fun i j => (hP i j).1) (fun i j => (hC i j).1)
    (fun i j => (hP i j).2) (fun i j => (hC i j).2) (fun i j =>
      diffusionTerminalPrimitive_speed (F.absorbedRealCDF t) (phat t) mhat _ _
        (scalarScaleDensity_pos a b c hk _).ne'
        (actual_absorbedCDF_start_deriv_of_nonregular F G R hNull hc hk hv hL hU
          ht ⟨y i,hy i⟩ ⟨z j,hz j⟩).deriv
        (actual_dual_density_source_speed_symmetry G R hNull hc hk ht ⟨z j,hz j⟩ ⟨y i,hy i⟩))

include hv in
/-- The actual opposite unequal-size block has the collision-killed dual
marginal, nonnegative terminal density and mass at most one. -/
theorem actual_absorbedGreaterYDensity_terminal_marginal_of_nonregular
    (hL : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤ ∨ scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : Fin n → ℝ) (y : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hStart : greaterYInterlaces x y) :
    let μ := terminalInterlacingVolume weak I
    let d := fun z => q t x z.1 y z.2
    let law := actualLifetimeRegularKMMeasure G R.dual hNull hc kd_pos t y
    Measure.map Prod.snd (μ.withDensity (fun z => ENNReal.ofReal (d z))) = law ∧
      Integrable d μ ∧ (∫ z, d z ∂μ) = law.real univ ∧ (∫ z, d z ∂μ) ≤ 1 := by
  let law := actualLifetimeRegularKMMeasure G R.dual hNull hc kd_pos t y
  obtain ⟨hMass,hSupport⟩ := actualLifetimeRegularKMMeasure_properties G R.dual hNull hc kd_pos
    y hy (monotone_greaterYInterlaces_Y hStart) t ht
  have hMeas := measurable_actual_absorbedBlockDensity_terminal_indicator F G R hNull hc hk
    weak (isClosed_greaterYInterlacing n) (greaterYRankStep n) ht x y hx hy
  have hRank : (fun i j => flowRankShift (fun k => ((greaterYFlowRankEquiv n).symm k).val)
      (.inl i) (.inr j)) = greaterYRankStep n :=
    funext fun i => funext fun j => greaterYFlowRankShift_upperRight i j
  apply terminal_block_projects_collisionKilled I R.isOpen weak (isClosed_greaterYInterlacing n)
    fibre (fun _ => measurableSet_Icc) (fun xp z => by
      change greaterYInterlaces xp z ↔ (lower z ≤ xp ∧ xp ≤ upper z)
      exact forall_and) (fun z => q t x z.1 y z.2)
    (phat t) y law rfl hSupport hMass hMeas
  · intro z hz
    let μ := (Measure.pi fun _ : Fin n => volume.restrict I).restrict (fibre z)
    have hNe : ∀ᵐ xp ∂μ, ∀ i j, xp i ≠ z j := by
      apply ae_restrict_of_ae
      exact ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => Measure.ae_eval_ne
        (fun _ : Fin n => volume.restrict I) i (z j))
    filter_upwards [ae_restrict_mem (μ := Measure.pi fun _ : Fin n => volume.restrict I)
      (measurableSet_Icc (a := lower z) (b := upper z)),
      ae_coordinates_mem_terminal_interior R.isOpen.measurableSet (fibre z),hNe] with xp hf hxp hn
    have hStrict := strictMono_greaterYFlowRankEquiv xp z (fun i =>
      ⟨lt_of_le_of_ne ((hf.1) i) (hn i i.castSucc).symm,lt_of_le_of_ne ((hf.2) i) (hn i i.succ)⟩)
    rw [← hRank]
    exact actual_absorbedBlockDensity_nonneg_weak_start F G R hNull hc hk hv hL hU
      (greaterYFlowRankEquiv n) ht x xp y z hx hxp hy hz.2 (monotone_greaterYFlowRankEquiv hStart) hStrict
  · intro z hz
    have hSubset : fibre z ⊆ scalarInteriorProduct I n :=
      fun xp hxp i => R.ordConnected.out (hz.2 i.castSucc) (hz.2 i.succ) ⟨hxp.1 i,hxp.2 i⟩
    have hRestrict : (Measure.pi fun _ : Fin n => volume.restrict I).restrict (fibre z) =
        (volume : Measure (Fin n → ℝ)).restrict (fibre z) := by
      rw [← Measure.restrict_pi_pi,← volume_pi,← scalarInteriorProduct_eq_pi,
        Measure.restrict_restrict_of_subset hSubset]
    simpa only [IntegrableOn,hRestrict] using
      integral_actual_absorbedGreaterYDensity_terminal F G R hNull hc hk hv hL hU ht x y z hx hy hz.2 hz.1.monotone

end InterlacingDiffusions.Stochastic.ScalarStartLaw
