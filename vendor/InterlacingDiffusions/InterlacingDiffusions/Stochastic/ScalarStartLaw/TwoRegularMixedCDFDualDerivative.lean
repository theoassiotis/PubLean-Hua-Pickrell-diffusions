module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedLebesgueDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedCDF
public import InterlacingDiffusions.Analysis.ScalarCDFDerivative

/-! A derivative of the full mixed cumulative from actual scalar duality. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology InnerProductSpace
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "mid" => (l+u)/2
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) mid 1


local notation "finiteSpeed" => (ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A)

local notation "bound" =>
  (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose
local notation "bound_spec" =>
  (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose_spec
local notation "q" => (letI : IsFiniteMeasure ν := finiteSpeed; F.dominatedRieszRow R D hNull L hb hρ hNoise bound bound_spec)
local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "hc" => (show mid ∈ Ioo l u from ⟨by linarith,by linarith⟩)

include G hWall hlu in
/-- The actual Lebesgue density has a continuous physical terminal trace. -/
theorem actualFiniteMixedDensity_continuousOn_terminal {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    ContinuousOn (F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise t x) (Icc l u) := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  let w := scalarSpeedDensity A.diffusion A.drift mid 1
  have hw : Continuous w :=
    continuousOn_univ.mp (A.regular.speedDensity_continuousOn (mem_univ mid) one_pos)
  obtain ⟨v,hv,hV,_,_,_⟩ := F.actualFiniteMixedRelativeDensity_exists_neumann
    G hWall hlu hNull R D L hb hρ hNoise (NNReal.coe_pos.mpr ht) x
  have hv' := hv.continuousOn.mono (show Icc l u ⊆ Ioo (l-1) (u+1) by
    intro y hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  apply (hw.continuousOn.mul hv').congr
  intro y hy
  have hSym : d t x y = d t y x := halfTimeRieszDensity_symm ν (q (t/2)) x y
  have hVal : d t y x = v y := by simpa only [Real.toNNReal_coe] using hV hy
  have hci : mid ∈ Icc l u := Ioo_subset_Icc_self (hc : mid ∈ Ioo l u)
  have hwEq : w y = scalarSpeedDensity a b mid 1 y := by
    rw [show w y = scalarSpeedDensity A.diffusion A.drift mid 1 y from rfl,
      scalarSpeedDensity,scalarSpeedDensity,A.diffusion_eq hy,A.scaleDensity_eq hci hy 1]
  rw [actualFiniteMixedDensity,Pi.mul_apply,hSym,hVal,hwEq]

include G hWall hlu in
theorem actualFiniteMixedDensity_nonneg {t : ℝ≥0} (ht : 0 < t) (x : ℝ) {y : ℝ} (hy : y ∈ Ioo l u) :
    0 ≤ F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise t x y := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  exact mul_nonneg (R.speedDensity_pos (show (0:ℝ) < 1 by norm_num) hy).le
    (F.dominatedRelativeDensity_nonneg R D hNull L hb hρ hNoise hc one_pos bound bound_spec ht x y)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "Q" => X.actualFiniteMixedFullCDF hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise

include F Dₗ hlu in
/-- The physical mixed primal CDF has start derivative minus the actual
left-reflecting dual Lebesgue density at every interior start. The full
right-inclusive dual tail retains its absorbed mass at the upper wall. -/
theorem actualMixedFullCDF_start_hasDerivAt {t : ℝ≥0} (ht : 0 < t) (x y : Ioo l u) :
    HasDerivAt (fun z => Q t z y) (-pY t y.val x.val) x.val := by
  let yw : ↥(insert l (Ioo l u)) := ⟨y.val,mem_insert_of_mem l y.property⟩
  let yc : Icc l u := ⟨y.val,Ioo_subset_Icc_self y.property⟩
  let V := F.dual yc
  let Z := V.mixedPath true t
  let μ := P.map Z
  have hV := V.mixedPath_aemeasurable_of_regular A.regular.dual (mem_univ _) hlu
    (mem_univ _) (mem_univ _) true t
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hV).mpr inferInstance
  have hYAbs : (Y.actual yw).absorbedLaw t = Measure.map (fun ω => (Z ω : EReal)) P :=
    Measure.map_congr (((Y.actual yw).ae_lifetime_and_absorbedPath_eq_finiteMixed
      (A.swap Dₗ Dᵤ hlu) V rfl hlu (fun s _ hs => hNull s hs)).mono fun _ h => h.2.2 t)
  have hTail : EqOn (fun z => Q t z y) (fun z => μ.real (Ici z)) (Ioo l u) := by
    intro z hz
    change Q t z y = μ.real (Ici z)
    rw [X.actualFiniteMixedFullCDF_eq_absorbedRealCDF hNull R Dᵤ L hb hρ hNoise
      (mem_insert_of_mem u hz) t y,
      F.actualRightReflecting_absorbedCDF_eq_dualTail X Y hlu Dₗ Dᵤ
        (fun s _ hs => hNull s hs) ⟨z,hz⟩ y t]
    change ((Y.actual yw).absorbedLaw t).real (Ici (z : EReal)) = _
    rw [hYAbs,map_toEReal_real_Ici hV]
  have hμ : μ.restrict (insert l (Ioo l u)) = Y.law yw t :=
    (Y.actual yw).map_finiteMixedPath_restrict_eq_lifetimeLaw
      (A.swap Dₗ Dᵤ hlu) V rfl hlu (fun s _ hs => hNull s hs) t
  have hRow : Y.realTimeKernel hNull RY DY LY hbY hρ hNoise t y.val = Y.law yw t :=
    Y.realStartKernel_apply_of_mem hNull RY DY LY hbY hρ hNoise (y.val,t) yw.property
  have hK := Y.realTimeKernel_eq_withDensity_actualFiniteMixedDensity
    Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise ht y.val
  have hMeasure : μ.restrict (Ioo l u) =
      (volume.restrict (Ioo l u)).withDensity (fun z => ENNReal.ofReal (pY t y.val z)) := by
    rw [← Measure.restrict_restrict_of_subset (subset_insert l (Ioo l u)), hμ, ← hRow,
      hK, restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_self]
  apply hasDerivAt_of_eqOn_full_tail μ (Ioo l u) isOpen_Ioo (pY t y.val) _ hMeasure
    ((Y.actualFiniteMixedDensity_continuousOn_terminal Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
      ht y.val).mono Ioo_subset_Icc_self) _ hTail x.property
  exact fun _ hz => Y.actualFiniteMixedDensity_nonneg Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise ht y.val hz

variable (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

include F Dₗ hlu X₀ in
/-- The same start derivative holds physically all the way to either wall.
The derivative is taken within the closed starting interval. -/
theorem actualMixedFullCDF_start_hasDerivWithinAt_closed {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Icc l u) (y : Ioo l u) :
    HasDerivWithinAt (fun z => Q t z y) (-pY t y.val x) (Icc l u) x := by
  obtain ⟨v,hv,hEq,_,_,_⟩ := X.actualFiniteMixedFullCDF_exists_neumann
    X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise (NNReal.coe_pos.mpr ht) y
  have hVeq : EqOn (fun z => Q t z y) v (Icc l u) := by simpa only [Real.toNNReal_coe] using hEq
  have hBig : Icc l u ⊆ Ioo (l-1) (u+1) := fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hVderiv : ContinuousOn (deriv v) (Icc l u) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
      (show ContDiffOn ℝ (1+1) v (Ioo (l-1) (u+1)) from hv)).2.2.continuousOn).mono hBig
  have hInterior : EqOn (deriv v) (fun z => -pY t y.val z) (Ioo l u) := by
    intro z hz
    have he : (fun z => Q t z y) =ᶠ[𝓝 z] v := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      exact hVeq (Ioo_subset_Icc_self hw)
    exact he.deriv_eq.symm.trans (F.actualMixedFullCDF_start_hasDerivAt X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise ht ⟨z,hz⟩ y).deriv
  have hClosed : EqOn (deriv v) (fun z => -pY t y.val z) (Icc l u) :=
    hInterior.of_subset_closure hVderiv
      (Y.actualFiniteMixedDensity_continuousOn_terminal Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise ht y.val).neg
      Ioo_subset_Icc_self (by rw [closure_Ioo hlu.ne])
  have hDiff := (hv.contDiffAt (isOpen_Ioo.mem_nhds (hBig hx))).differentiableAt (by norm_num)
  have hDer := hDiff.hasDerivAt.hasDerivWithinAt.congr_of_mem hVeq hx
  have hPoint : deriv v x = -pY t y.val x := hClosed hx
  rwa [hPoint] at hDer

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
