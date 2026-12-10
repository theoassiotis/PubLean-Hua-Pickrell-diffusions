module

public import InterlacingDiffusions.Stochastic.PositiveTimeAnchoredGridSeries
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedOscillation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining

/-! For the actual finite mixed scalar law, the terminal-weighted
surviving anchored window exit is majorized by a Borel function of the
start with the integrated fourth-moment bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open Analysis PositiveTimePathLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {E : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hnoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hnoise
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1
local notation "X" => ↑(insert wall (Ioo l u))

include G hWall hlu hNull R D L hb hρ hnoise in
set_option maxHeartbeats 1200000 in
/-- The actual mixed scalar path survives through the terminal weight
observation. Its strict anchored exit payoff is bounded by a Borel
majorant, including at the reflecting-wall start. The majorant has
the integrated fourth-moment rate in the original physical speed. -/
theorem OneWallLifetimeKernelFamily.exists_mixed_alive_weighted_anchored_exit_borel_bound :
    ∃ C : ℝ≥0, ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (w : ℝ → ℝ≥0∞), Measurable w →
      ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ x : X,
        let U := F.actual x
        (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < U.lifetime ω ∧
          ∃ v ≤ T, ε < |U.path v ω-U.path 0 ω|}, w (U.path T ω) ∂P) ≤ g x.val) ∧
      (∫⁻ x, g x ∂ν) ≤ ((C : ℝ≥0∞)*(T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4)) * ∫⁻ x, w x ∂ν := by
  obtain ⟨C,hC⟩ := F.exists_mixed_alive_weighted_increment_bound G hWall hlu hNull R D L hb hρ hnoise
  refine ⟨65536*C,?_⟩
  intro T ε hε w hw
  let J := Σ n : ℕ, Fin (32^n+1)
  let q (j : J) := anchoredGridEnd T j.1 j.2.val
  let s (j : J) := anchoredGridStart T j.1 j.2.val
  let t (j : J) := anchoredGridDuration T j.1 j.2.val
  let r (j : J) := T - q j
  let δ (j : J) := anchoredGridThreshold ε j.1
  have hsq (j : J) : s j ≤ q j := anchoredGridStart_le_end _ _ _
  have hqT (j : J) : q j ≤ T := anchoredGridEnd_le (Nat.le_of_lt_succ j.2.isLt)
  have hst (j : J) : s j+t j = q j := add_tsub_cancel_of_le (hsq j)
  have hT (j : J) : s j+t j+r j = T := by
    rw [hst]
    exact add_tsub_cancel_of_le (hqT j)
  have hδ (j : J) : 0 < δ j := by
    dsimp [δ,anchoredGridThreshold]
    positivity
  let inc (j : J) (x : ℝ) :=
    ∫⁻ y, ∫⁻ z in {z | δ j ≤ |z-y|}, (∫⁻ v, w v ∂κ (r j) z) ∂κ (t j) y ∂κ (s j) x
  have hInc (j : J) : Measurable (inc j) := by
    let v (z : ℝ) := ∫⁻ v, w v ∂κ (r j) z
    have hv : Measurable v := hw.lintegral_kernel
    exact (measurable_kernel_weighted_displacement (κ (t j)) v hv (δ j)).lintegral_kernel
  have hEq (j : J) (x : X) :
      let U := F.actual x
      inc j x.val = ∫⁻ ω in {ω | δ j ≤ |U.path (q j) ω-U.path (s j) ω| ∧
        (T : WithTop ℝ≥0) < U.lifetime ω}, w (U.path T ω) ∂P := by
    intro U
    have hRow : κ (s j) x.val = F.law x (s j) :=
      F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x.val,s j) x.property
    dsimp only [inc]
    rw [hRow]
    have he := F.mixed_killed_weighted_increment_eq hNull R D L hb hρ hnoise
      x (s j) (t j) (r j) (δ j) w hw
    dsimp only at he
    rw [hT j,hst j] at he
    exact he.symm
  refine ⟨fun x => ∑' j, inc j x,Measurable.tsum hInc,?_,?_⟩
  · intro x U
    have hxC : x.val ∈ Icc l u := by
      rcases Set.mem_insert_iff.mp x.property with hx | hx
      · rw [hx,hWall]
        cases isLower
        · exact ⟨hlu.le,le_rfl⟩
        · exact ⟨le_rfl,hlu.le⟩
      · exact Ioo_subset_Icc_self hx
    let xc : Icc l u := ⟨x.val,hxC⟩
    let Z := G.reflected xc
    let Q (j : J) : Set Ω := {ω | δ j ≤ |U.path (q j) ω-U.path (s j) ω| ∧
      (T : WithTop ℝ≥0) < U.lifetime ω}
    have hPath := U.ae_lifetime_and_absorbedPath_eq_finiteMixed A Z hWall hlu (fun N _ => hNull N)
    have hReg := Z.path_regular A.regular (mem_univ _) (by linarith : l-1 < l) hlu
      (by linarith : u < u+1) (subset_univ _)
    have hCover : {ω | (T : WithTop ℝ≥0) < U.lifetime ω ∧
        ∃ v ≤ T, ε < |U.path v ω-U.path 0 ω|} ≤ᵐ[P] ⋃ j, Q j := by
      filter_upwards [hPath,hReg] with ω hEqPath hR hω
      obtain ⟨hAlive,v,hv,hExit⟩ := hω
      let p : C(ℝ≥0,ℝ) := ⟨(fun d => Z.path d ω),hR.1⟩
      have hPrefix (d : ℝ≥0) (hd : d ≤ T) : p d = U.path d ω :=
        (hEqPath.2.1 d ((WithTop.coe_le_coe.mpr hd).trans_lt hAlive)).symm
      have hExit' : p ∈ anchoredElapsedExit (ContinuousMap.id ℝ) ε T := by
        refine ⟨v,hv,?_⟩
        simpa only [ContinuousMap.id_apply,Real.dist_eq,hPrefix v hv,hPrefix 0 bot_le] using hExit
      obtain ⟨n,k,hk⟩ := exists_anchoredGrid_increment_of_exit (ContinuousMap.id ℝ) p hε.le hExit'
      let j : J := ⟨n,k⟩
      have hj : δ j < |p (q j)-p (s j)| := by
        simpa only [ContinuousMap.id_apply,Real.dist_eq] using hk
      rw [hPrefix _ (hqT j),hPrefix _ ((hsq j).trans (hqT j))] at hj
      exact mem_iUnion.mpr ⟨j,hj.le,hAlive⟩
    calc
      _ ≤ ∫⁻ ω in ⋃ j, Q j, w (U.path T ω) ∂P :=
        lintegral_mono' (Measure.restrict_mono_ae hCover) le_rfl
      _ ≤ ∑' j, ∫⁻ ω in Q j, w (U.path T ω) ∂P := lintegral_iUnion_le Q _
      _ = _ := tsum_congr fun j => (hEq j x).symm
  · rw [lintegral_tsum (fun j => (hInc j).aemeasurable)]
    have hBound (j : J) : (∫⁻ x, inc j x ∂ν) ≤
        ((C : ℝ≥0∞) * (t j : ℝ≥0∞)^2 / ENNReal.ofReal ((δ j)^4)) * ∫⁻ x, w x ∂ν := by
      have hSpeed : ∀ᵐ x ∂ν, x ∈ Ioo l u :=
        ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := (l+u)/2) (k := 1) R)
      have he := hC (s j) (t j) (r j) (δ j) (hδ j) w hw
      rw [hT j,hst j] at he
      apply le_trans _ he
      apply le_of_eq
      apply lintegral_congr_ae
      filter_upwards [hSpeed] with x hx
      have hx' : x ∈ insert wall (Ioo l u) := Or.inr hx
      rw [dite_eq_left hx']
      exact hEq j ⟨x,hx'⟩
    refine (ENNReal.tsum_le_tsum hBound).trans ?_
    rw [ENNReal.tsum_mul_right,ENNReal.coe_mul,ENNReal.coe_ofNat]
    apply mul_le_mul_left
    exact anchoredGrid_fourthMoment_series_le C T ε hε

include G hWall hlu hNull R D L hb hρ hnoise in
/-- The original speed-weighted surviving path exit has a uniform
fourth-moment bound for every physical window. -/
theorem OneWallLifetimeKernelFamily.exists_mixed_alive_weighted_anchored_exit_bound :
    ∃ C : ℝ≥0, ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (w : ℝ → ℝ≥0∞), Measurable w →
      (∫⁻ x, if hx : x ∈ insert wall (Ioo l u) then
        let U := F.actual ⟨x,hx⟩
        ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < U.lifetime ω ∧
          ∃ v ≤ T, ε < |U.path v ω-U.path 0 ω|}, w (U.path T ω) ∂P
        else 0 ∂ν) ≤
      ((C : ℝ≥0∞)*(T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4)) * ∫⁻ x, w x ∂ν := by
  obtain ⟨C,hC⟩ := F.exists_mixed_alive_weighted_anchored_exit_borel_bound
    G hWall hlu hNull R D L hb hρ hnoise
  refine ⟨C,?_⟩
  intro T ε hε w hw
  obtain ⟨g,_,hMaj,hBound⟩ := hC T ε hε w hw
  refine (lintegral_mono fun x => ?_).trans hBound
  split_ifs with hx
  · exact hMaj ⟨x,hx⟩
  · exact zero_le

/-- The literal dual speed of the normalized fibre has compatible scale
multiplier `1 / a c`. On the original interval it is `a c` times the
dual speed computed with unit scale multiplier. -/
theorem actualPhysicalDualSpeedMeasure_eq_smul_unitSpeed
    {a₀ b₀ d : ℝ → ℝ} {I : Set ℝ} (R₀ : ScalarDiffusionRegularOn a₀ b₀ I)
    (hd : EqOn d (fun z => deriv a₀ z-b₀ z) I) {c : ℝ} (hc : c ∈ I) :
    volume.withDensity (actualPhysicalDualSpeed I a₀ b₀ c 1) =
      ENNReal.ofReal (a₀ c) • scalarSpeedMeasure a₀ d I c 1 := by
  have hAc := R₀.positive c hc
  rw [scalarSpeedMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg (fun f : ℝ → ℝ≥0∞ => volume.withDensity f)
  funext x
  simp only [actualPhysicalDualSpeed,scalarSpeedWeight,Pi.smul_apply,smul_eq_mul]
  by_cases hx : x ∈ I
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul hAc.le]
    apply congrArg ENNReal.ofReal
    have hInt : (∫ z in c..x, d z / a₀ z) =
        ∫ z in c..x, (deriv a₀ z-b₀ z) / a₀ z := by
      apply intervalIntegral.integral_congr
      intro z hz
      change d z / a₀ z = (deriv a₀ z-b₀ z) / a₀ z
      rw [hd (R₀.ordConnected.uIcc_subset hc hx hz)]
    have hDual := R₀.dual_speedDensity hc hx one_pos
    rw [← hDual]
    simp only [scalarSpeedDensity,scalarScaleDensity,hInt,mul_one]
    field_simp [(R₀.positive x hx).ne',hAc.ne',Real.exp_ne_zero]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    simp

/-- On the actual lower dual scalar family, the Borel anchored-exit
majorant uses the literal physical dual speed measure in the fibre. -/
theorem exists_finiteMixedDual_alive_weighted_anchored_exit_borel_bound
    {a₀ b₀ : ℝ → ℝ} {A₀ : ScalarTwoRegularExtension a₀ b₀ l u}
    {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
    (Y : OneWallLifetimeKernelFamily a₀ A₀.dualDrift E₂ hB ℱ hBa hind)
    (hlu₀ : l < u)
    (Dₗ : ScalarRegularEndpointLimits a₀ b₀ (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a₀ b₀ (Ioo l u) u)
    (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A₀.swap Dₗ Dᵤ hlu₀))
    (hNull₀ : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (R₀ : ScalarDiffusionRegularOn a₀ b₀ (Ioo l u))
    (RY : ScalarDiffusionRegularOn a₀ A₀.dualDrift (Ioo l u))
    (DY : ScalarRegularEndpointLimits a₀ A₀.dualDrift (Ioo l u) l)
    (LY : ℝ≥0) (hbY : LipschitzOnWith LY A₀.dualDrift (Ioo l u))
    {ρY : ℝ → ℝ} (hρY : YWModulusData ρY)
    (hNoiseY : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
      (Real.sqrt (a₀ x) - Real.sqrt (a₀ y))^2 ≤ ρY |x-y|) :
    let νY : Measure ℝ := volume.withDensity (actualPhysicalDualSpeed (Ioo l u) a₀ b₀ ((l+u)/2) 1)
    ∃ C : ℝ≥0, ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (w : ℝ → ℝ≥0∞), Measurable w →
      ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ x : ↑(insert l (Ioo l u)),
        let U := Y.actual x
        (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < U.lifetime ω ∧
          ∃ v ≤ T, ε < |U.path v ω-U.path 0 ω|}, w (U.path T ω) ∂P) ≤ g x.val) ∧
      (∫⁻ x, g x ∂νY) ≤ ((C : ℝ≥0∞)*(T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4)) * ∫⁻ x, w x ∂νY := by
  intro νY
  have hc : (l+u)/2 ∈ Ioo l u := ⟨by linarith,by linarith⟩
  have hνY : νY = ENNReal.ofReal (a₀ ((l+u)/2)) • scalarSpeedMeasure a₀ A₀.dualDrift (Ioo l u) ((l+u)/2) 1 :=
    actualPhysicalDualSpeedMeasure_eq_smul_unitSpeed R₀ A₀.dual_drift_eq hc
  obtain ⟨C,hC⟩ := Y.exists_mixed_alive_weighted_anchored_exit_borel_bound Y₀
    rfl hlu₀ hNull₀ RY DY LY hbY hρY hNoiseY
  refine ⟨C,?_⟩
  intro T ε hε w hw
  obtain ⟨g,hg,hMaj,hBound⟩ := hC T ε hε w hw
  refine ⟨g,hg,hMaj,?_⟩
  rw [hνY,lintegral_smul_measure,lintegral_smul_measure]
  simp only [smul_eq_mul]
  rw [mul_left_comm (↑C * ↑T^2 / ENNReal.ofReal (ε^4))]
  exact mul_le_mul_right hBound _

end InterlacingDiffusions.Stochastic.ScalarStartLaw
