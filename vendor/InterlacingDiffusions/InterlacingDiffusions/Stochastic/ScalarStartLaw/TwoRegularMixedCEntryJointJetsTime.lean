module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedCEntryTrace

/-! The oriented flux primitive of the actual mixed C entry has a time
derivative on the physical compact interval. Differentiating the
primal relative density through a positive semigroup split supplies
the dual backward equation, including the physical endpoint drift. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval InnerProductSpace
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

local notation "mid" => (l+u)/2
local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "hc" => (show mid ∈ Ioo l u from ⟨by linarith,by linarith⟩)

local notation "J" => Icc l u
local notation "s'" => scalarScaleDensity a b mid 1
local notation "m" => scalarSpeedDensity a b mid 1
local notation "pt" => fun (t x y : ℝ) => deriv (fun s : ℝ => d s.toNNReal x y) t
local notation "ptt" => fun (t x y : ℝ) => deriv (fun s : ℝ => pt s x y) t

local notation "ν" => scalarSpeedMeasure a b (Ioo l u) mid 1
local notation "H" => Lp ℂ 2 ν
local notation "bound" => (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose
local notation "bound_spec" => (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose_spec
local notation "T" => (fun s : ℝ => F.l2Operator hNull R D L hb hρ hNoise (c := mid) hc one_pos s.toNNReal)
local notation "finiteSpeed" => (ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A)
local notation "q" => (letI : IsFiniteMeasure ν := finiteSpeed;
  F.dominatedRieszRow R D hNull L hb hρ hNoise bound bound_spec)
local notation "Act" => (letI : IsFiniteMeasure ν := finiteSpeed;
  F.dominatedKernelL2Action R D hNull L hb hρ hNoise bound bound_spec)
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "C" => F.actualFiniteMixedCEntry G hWall hlu hNull R D L hb hρ hNoise

include G hWall hlu in
/-- The first time jet of the actual relative density is differentiable. -/
theorem actualFiniteMixedRelativeDensity_timeJet_hasDerivAt {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => pt s x y) (ptt t x y) t := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  let r := (t/4).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrt : (r : ℝ)+(r : ℝ) < t := by
    rw [Real.coe_toNNReal (t/4) (by positivity)]
    linarith
  exact (F.dominatedRelativeDensity_hasDerivAt_timeDeriv R D hNull L hb hρ hNoise
    hc one_pos bound bound_spec hr hrt x y).differentiableAt.hasDerivAt

include G hWall hlu in
/-- Differentiating the positive-time middle semigroup factor preserves the
physical mixed backward boundary conditions. -/
theorem actualFiniteMixedRelativeDensity_timeJet_exists_neumann {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
      EqOn (fun x => pt t x y) v J ∧ HasDerivAt v 0 wall ∧ v (if isLower then u else l) = 0 ∧
      ∀ x ∈ J, HasDerivAt (fun s => pt s x y) (scalarDiffusionGenerator a b v x) t := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  let r := (t/5).toNNReal
  let k := (r : ℝ)+(r : ℝ)
  let f := deriv T (r : ℝ) (q r y)
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrR : (r : ℝ) = t/5 := Real.coe_toNNReal _ (by positivity)
  have hk : k+(r : ℝ) < t := by simp only [k,hrR]; linarith
  have hEq (s : ℝ) (hs : k+(r : ℝ) < s) (x : ℝ) :
      pt s x y = (∫ z, f z ∂κ (s-k).toNNReal x).re := by
    have hks : k < s := (le_add_of_nonneg_right r.coe_nonneg).trans_lt hs
    have hs' : (r : ℝ) ≤ s-k := by linarith
    have hS : 0 ≤ s-k-(r : ℝ) := sub_nonneg.mpr hs'
    have hOp := F.l2Operator_deriv_add_left R D hNull L hb hρ hNoise hc one_pos
      hS (NNReal.coe_pos.mpr hr)
    rw [show s-k-(r : ℝ)+(r : ℝ) = s-k by ring] at hOp
    have hRow := (F.dominatedRelativeDensity_hasDerivAt_time R D hNull L hb hρ hNoise
      hc one_pos bound bound_spec hr hks x y).deriv
    have hA := F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hNoise
      hc one_pos bound bound_spec hr hs' x f
    have hEval := F.dominatedRieszRow_eval R D hNull L hb hρ hNoise
      bound bound_spec (Real.toNNReal_pos.mpr (sub_pos.mpr hks)) x f
    rw [← hEval]
    change pt s x y = (Act (s-k) x f).re
    exact hRow.trans (by
      rw [hA,hOp,mul_apply_eq_comp]
      simp only [dominatedKernelL2Action,Real.toNNReal_coe,f,k])
  have ht' : 0 < t-k := by
    have hkr : k ≤ k+(r : ℝ) := le_add_of_nonneg_right r.coe_nonneg
    exact sub_pos.mpr (hkr.trans_lt hk)
  obtain ⟨v,hv,hMatch,hNeu,hAbs,hBack⟩ :=
    F.mixed_realTimeKernel_l2Action_real_exists_neumann G hWall hlu hNull R D L hb hρ hNoise f ht'
  refine ⟨v,hv,fun x hx => (hEq t hk x).trans (hMatch x hx),hNeu,hAbs,?_⟩
  intro x hx
  have hShift := (hBack x hx).scomp_of_eq t ((hasDerivAt_id t).sub_const k) rfl
  simp only [one_smul] at hShift
  apply hShift.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hk] with s hs using hEq s hs x

private theorem mixedC_time_of_weighted_integral
    {l u w x y t : ℝ} {m₀ : ℝ → ℝ} {V Vt : ℝ → ℝ → ℝ → ℝ}
    (ht : 0 < t) (hw : w ∈ Icc l u) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (hm : ContinuousOn m₀ (Icc l u))
    (hV : ContinuousOn (fun z : ℝ × ℝ × ℝ => V z.1 z.2.1 z.2.2)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Icc l u)))
    (hVt : ContinuousOn (fun z : ℝ × ℝ × ℝ => Vt z.1 z.2.1 z.2.2)
      (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Icc l u)))
    (hDt : ∀ s > 0, ∀ z ∈ Icc l u, HasDerivAt (fun r => V r z y) (Vt s z y) s) :
    HasDerivAt (fun s => ∫ z in w..x, m₀ z * V s z y) (∫ z in w..x, m₀ z * Vt t z y) t := by
  let K := uIcc w x
  let f (z s : ℝ) := m₀ z * V s z y
  let g (z s : ℝ) := m₀ z * Vt s z y
  have hK : K ⊆ Icc l u := uIcc_subset_Icc hw hx
  let e (z : ℝ × ℝ) : ℝ × ℝ × ℝ := (z.2,z.1,y)
  have he : Continuous e := continuous_snd.prodMk (continuous_fst.prodMk continuous_const)
  have hM : MapsTo e (K ×ˢ Ioi (0 : ℝ)) (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Icc l u)) :=
    fun _ hz => ⟨hz.2,hK hz.1,hy⟩
  have hmK : ContinuousOn (fun z : ℝ × ℝ => m₀ z.1) (K ×ˢ Ioi (0 : ℝ)) :=
    hm.comp continuous_fst.continuousOn (fun _ hz => hK hz.1)
  have hf : ContinuousOn (uncurry f) (K ×ˢ Ioi (0 : ℝ)) := hmK.mul (hV.comp he.continuousOn hM)
  have hg : ContinuousOn (uncurry g) (K ×ˢ Ioi (0 : ℝ)) := hmK.mul (hVt.comp he.continuousOn hM)
  have hd (z : ℝ) (hz : z ∈ K) (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt (f z) (g z s) s :=
    (hDt s hs z (hK hz)).const_mul (m₀ z)
  change HasDerivAt (fun s => ∫ z in w..x, f z s) (∫ z in w..x, g z t) t
  rcases le_total w x with h | h
  · rw [show K = Icc w x from uIcc_of_le h] at hf hg hd
    exact hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi h ht hf hg hd
  · rw [show K = Icc x w from uIcc_of_ge h] at hf hg hd
    have hn := (hasDerivAt_intervalIntegral_parameter_of_le isOpen_Ioi h ht hf hg hd).neg
    rw [← intervalIntegral.integral_symm] at hn
    exact hn.congr_of_eventuallyEq (Eventually.of_forall fun s => intervalIntegral.integral_symm x w)

include G hWall hlu in
set_option backward.isDefEq.respectTransparency true in
/-- Differentiate the compact physical flux primitive of C in time. -/
theorem actualFiniteMixedCEntry_hasDerivAt_time {t x y : ℝ} (ht : 0 < t) (hx : x ∈ J) (hy : y ∈ J) :
    HasDerivAt (fun s : ℝ => C s x y) ((-m y) * (∫ z in wall..x, m z * ptt t z y)) t := by
  have hw : wall ∈ J := by rw [hWall]; cases isLower <;> simp [hlu.le]
  have hcJ : mid ∈ J := Ioo_subset_Icc_self (hc : mid ∈ Ioo l u)
  have hm : ContinuousOn m J :=
    ((A.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)).congr
      (fun z hz => by simp only [scalarSpeedDensity,A.diffusion_eq hz,A.scaleDensity_eq hcJ hz])
  have hD := F.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn G hWall hlu hNull R D L hb hρ hNoise
  have hDer : HasDerivAt (fun s : ℝ => ∫ z in wall..x, m z * pt s z y)
      (∫ z in wall..x, m z * ptt t z y) t :=
    mixedC_time_of_weighted_integral (V := pt) (Vt := ptt) ht hw hx hy hm hD.2.1 hD.2.2
      (fun s hs z _ => F.actualFiniteMixedRelativeDensity_timeJet_hasDerivAt
        G hWall hlu hNull R D L hb hρ hNoise hs z y)
  refine (hDer.const_mul (-m y)).congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro s
  rfl

local notation "M'" => fun x => -(A.dualDrift x / a x) * m x
local notation "ptx" => fun (t x y : ℝ) => s' x * ∫ z in wall..x, m z * ptt t z y
local notation "Cx" => fun (t x y : ℝ) => -m y * (m x * pt t x y)
local notation "Ct" => fun (t x y : ℝ) => -m y * ∫ z in wall..x, m z * ptt t z y
local notation "Cxx" => fun (t x y : ℝ) => -m y * (M' x * pt t x y + m x * ptx t x y)

include G hWall hlu in
/-- The differentiated relative density's spatial flux, with the same
reflecting anchor and the actual second time derivative as forcing. -/
theorem actualFiniteMixedRelativeDensity_timeJet_start_hasDerivWithinAt {t x y : ℝ}
    (ht : 0 < t) (hx : x ∈ J) :
    HasDerivWithinAt (fun z => pt t z y) (ptx t x y) J x := by
  obtain ⟨v,hv,hV,hVwall,_,hBack⟩ := F.actualFiniteMixedRelativeDensity_timeJet_exists_neumann
    G hWall hlu hNull R D L hb hρ hNoise ht y
  let O := Ioo (l-1) (u+1)
  have hJO : J ⊆ O := fun _ hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hcJ : mid ∈ J := Ioo_subset_Icc_self (hc : mid ∈ Ioo l u)
  have hw : wall ∈ J := by rw [hWall]; cases isLower <;> simp [hlu.le]
  let S : ScalarDiffusionRegularOn A.diffusion A.drift O :=
    ⟨isOpen_Ioo,ordConnected_Ioo,A.regular.diffusion.mono (subset_univ _),
      fun z _ => A.regular.positive z (mem_univ _), A.regular.drift.mono (subset_univ _)⟩
  have hv₁ : ContDiffOn ℝ 1 (deriv v) O := hv.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hv₂ : ContDiffOn ℝ 0 (deriv (deriv v)) O := hv₁.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hGen (z : ℝ) (hz : z ∈ J) : scalarDiffusionGenerator A.diffusion A.drift v z = ptt t z y :=
    (A.source_generator_eq hz v).trans (hBack z hz).deriv.symm
  have hGen₀ : ContinuousOn (scalarDiffusionGenerator A.diffusion A.drift v) O := by
    unfold scalarDiffusionGenerator
    exact (S.diffusion.continuousOn.mul hv₂.continuousOn).add (S.drift.mul hv₁.continuousOn)
  have hPt : ContinuousOn (fun z => ptt t z y) J := (hGen₀.mono hJO).congr (fun z hz => (hGen z hz).symm)
  have hScale (z : ℝ) (hz : z ∈ J) :
      scalarScaleDensity A.diffusion A.drift mid 1 z = s' z := A.scaleDensity_eq hcJ hz 1
  have hSpeed (z : ℝ) (hz : z ∈ J) : scalarSpeedDensity A.diffusion A.drift mid 1 z = m z := by
    simp only [scalarSpeedDensity,A.diffusion_eq hz,hScale z hz]
  have hSub : uIcc wall x ⊆ J := uIcc_subset_Icc hw hx
  have hDeriv (z : ℝ) (hz : z ∈ uIcc wall x) :
      HasDerivAt (scalarScaleFlux A.diffusion A.drift mid 1 v)
        (scalarSpeedDensity A.diffusion A.drift mid 1 z * ptt t z y) z := by
    rw [← hGen z (hSub hz)]
    exact S.hasDerivAt_scaleFlux hv (hJO hcJ) one_pos (hJO (hSub hz))
  have hInt : IntervalIntegrable
      (fun z => scalarSpeedDensity A.diffusion A.drift mid 1 z * ptt t z y) volume wall x :=
    ((((S.speedDensity_continuousOn (hJO hcJ) one_pos).mono hJO).mul hPt).mono hSub).intervalIntegrable
  have hFlux := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt
  have hw0 : scalarScaleFlux A.diffusion A.drift mid 1 v wall = 0 := by
    simp only [scalarScaleFlux,hVwall.deriv,zero_div]
  rw [hw0,sub_zero] at hFlux
  have hIe : (∫ z in wall..x, m z * ptt t z y) =
      ∫ z in wall..x, scalarSpeedDensity A.diffusion A.drift mid 1 z * ptt t z y := by
    apply intervalIntegral.integral_congr
    intro z hz
    change m z * ptt t z y = scalarSpeedDensity A.diffusion A.drift mid 1 z * ptt t z y
    rw [hSpeed z (hSub hz)]
  have hPoint : deriv v x = ptx t x y := by
    change deriv v x = s' x * ∫ z in wall..x, m z * ptt t z y
    rw [hIe,hFlux,scalarScaleFlux,hScale x hx]
    field_simp [(scalarScaleDensity_pos a b mid one_pos x).ne']
  have hAt := (hv.contDiffAt (isOpen_Ioo.mem_nhds (hJO hx))).differentiableAt (by norm_num)
  rw [← hPoint]
  exact hAt.hasDerivAt.hasDerivWithinAt.congr_of_mem hV hx

private theorem mixedC_dual_generator_identity {α β σ mx my v K : ℝ}
    (hα : α ≠ 0) (hM : α * mx * σ = 1) :
    -my * K = α * (-my * (-(β/α)*mx*v + mx*(σ*K))) + β*(-my*(mx*v)) := by
  calc
    -my * K = -my * ((α*mx*σ)*K) := by rw [hM,one_mul]
    _ = _ := by
      field_simp [hα]
      ring

include G hWall hlu in
set_option backward.isDefEq.respectTransparency true in
/-- The mixed C continuation carries the dual backward equation on the
closed physical interval, with the physical limiting dual drift. -/
theorem actualFiniteMixedCEntry_closed_backward {t x y : ℝ} (ht : 0 < t) (hx : x ∈ J) (hy : y ∈ J) :
    HasDerivWithinAt (derivWithin (fun z => C t z y) J) (Cxx t x y) J x ∧
      HasDerivAt (fun s => C s x y) (a x * Cxx t x y + A.dualDrift x * Cx t x y) t := by
  have hMd : HasDerivWithinAt m (M' x) J x := by
    have hcJ : mid ∈ J := Ioo_subset_Icc_self (hc : mid ∈ Ioo l u)
    have hmEq (z : ℝ) (hz : z ∈ J) : m z = scalarSpeedDensity A.diffusion A.drift mid 1 z := by
      simp only [scalarSpeedDensity,A.diffusion_eq hz,A.scaleDensity_eq hcJ hz]
    have h := A.regular.hasDerivAt_speedDensity (mem_univ mid) (mem_univ x) one_pos
    have he : (-( (deriv A.diffusion x - A.drift x) / A.diffusion x) *
      scalarSpeedDensity A.diffusion A.drift mid 1 x) = M' x := by
      rw [A.diffusion_eq hx,← hmEq x hx]
      rfl
    exact (h.congr_deriv he).hasDerivWithinAt.congr_of_mem hmEq hx
  have hPtd := F.actualFiniteMixedRelativeDensity_timeJet_start_hasDerivWithinAt
    G hWall hlu hNull R D L hb hρ hNoise (y := y) ht hx
  have hGrad := ((hMd.mul hPtd).const_mul (-m y))
  have hEq (z : ℝ) (hz : z ∈ J) : derivWithin (fun r => C t r y) J z = Cx t z y :=
    (F.actualFiniteMixedCEntry_hasDerivWithinAt G hWall hlu hNull R D L hb hρ hNoise
      (y := y) ht hz).derivWithin (uniqueDiffOn_Icc hlu z hz)
  refine ⟨hGrad.congr_of_mem hEq hx,?_⟩
  have ha : a x ≠ 0 := by
    rw [← A.diffusion_eq hx]
    exact (A.regular.positive x (mem_univ x)).ne'
  have hmS : a x * m x * s' x = 1 := by
    unfold scalarSpeedDensity
    field_simp [ha,(scalarScaleDensity_pos a b mid one_pos x).ne']
  have hT := F.actualFiniteMixedCEntry_hasDerivAt_time G hWall hlu hNull R D L hb hρ hNoise ht hx hy
  exact hT.congr_deriv (mixedC_dual_generator_identity ha hmS)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
