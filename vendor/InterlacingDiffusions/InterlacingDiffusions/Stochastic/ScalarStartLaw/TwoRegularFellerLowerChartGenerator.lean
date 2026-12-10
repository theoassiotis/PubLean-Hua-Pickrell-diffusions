module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallFellerLowerChartGenerator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularKilledChartDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRandomInitialProduct


/-! Interior generator identification for the actual lower Feller
eigenfunction of the unequal coupling with two regular walls. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis InterlacingDiffusions.Reflection LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ScalarTwoRegularSiegmundFamily
open OneWallRegularTwoLevelStage (initialUnitWeightGenerator_eq_zero_of_unreflected)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {left right : ℝ} {W : ScalarTwoRegularExtension a b left right}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind W) (hInterval : left < right)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo left right))
  (R : ScalarDiffusionRegularOn a b (Ioo left right))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo left right) left)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo left right) right)
  {c : ℝ} {E : ScalarInteriorExhaustion (Ioo left right) c}
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB ℱ hBa hind) (hc : c ∈ Ioo left right)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo left right, ∀ y ∈ Ioo left right, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {n : ℕ}

local notation "I" => Ioo left right
local notation "J" => (Fin (n+2) ⊕ Fin (n+1))
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Live" => twoRegularUnequalBlockLiveSet left right (n+1)
local notation "Rd" => (dualInteriorRegular (E := W))
local notation "kd" => one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos)
local notation "Kdual" => actualFellerKMKernel (n := n+1) G Rd hNull hc kd
local notation "K" => F.actualTwoRegularUnequalSemigroupKernel (n := n+1) hInterval hNull L hb R G hc
local notation "ϕ" => scalarLampertiPrimitive a c
local notation "dualDrift" => (fun r => deriv a r-b r)

include F hInterval L hb R Dₗ Dᵤ hρ hNoise in
/-- Recover the physical pointwise generator on an interior chart from
the actual all-time killed lower eigenrelation. The argument uses only
the autonomous lower coordinates, stopped on the original joint basis. -/
theorem actualTwoRegularLowerChartGenerator_eq_eigen_of_killed_eigenrelation
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly dualDrift I)
    (rate : ℝ) (h : Y → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (hEigen : ∀ d y, ∫⁻ z, h z ∂Kdual d y = fellerDoobEigenvalue rate d * h y)
    (z₀ : Live)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (O : Set (Fin (n+1) → ℝ)) (hO : IsOpen O)
    (hRep : ∀ y : Y, y.val ∈ O → (h y).toReal = H y.val)
    {l u : ℝ} (hlu : l ≤ u) (hSeg : Icc l u ⊆ I)
    (hBox : ∀ z : Fin (n+1) → ℝ, (∀ i, z i ∈ Icc l u) → z ∈ O)
    (y₀ : Y) (hy₀ : ∀ i, y₀.val i ∈ Ioo l u) :
    (∑ i, (a (y₀.val i)*vectorSecondPartial H i i y₀.val +
      (deriv a (y₀.val i)-b (y₀.val i))*vectorPartial H i y₀.val)) = rate*H y₀.val := by
  let l' := (l+y₀.val 0)/2
  let u' := (u+y₀.val (Fin.last n))/2
  have hl' : l < l' := by dsimp [l']; linarith only [(hy₀ 0).1]
  have hu' : u' < u := by dsimp [u']; linarith only [(hy₀ (Fin.last n)).2]
  have hy' (i : Fin (n+1)) : y₀.val i ∈ Ioo l' u' := by
    refine ⟨lt_of_lt_of_le ?_ (y₀.property.1.monotone (Fin.zero_le i)),
      lt_of_le_of_lt (y₀.property.1.monotone (Fin.le_last i)) ?_⟩
    · dsimp [l']; linarith only [(hy₀ 0).1]
    · dsimp [u']; linarith only [(hy₀ (Fin.last n)).2]
  have hInner : Icc l' u' ⊆ Ioo l u :=
    fun _ hx => ⟨hl'.trans_le hx.1,hx.2.trans_lt hu'⟩
  let yi : interiorStrictChamber (Ioo l u) (n+1) := ⟨y₀.val,y₀.property.1,hy₀⟩
  obtain ⟨xi,hx⟩ := exists_strictUnequalFibre_of_lower_in_chart hInner yi hy'
  let x : interiorStrictChamber I (n+2) := ⟨xi.val,xi.property.1,
    fun i => hSeg (Ioo_subset_Icc_self (xi.property.2 i))⟩
  let point : StrictUnequalInitialFibre x := ⟨y₀.val,hx⟩
  let μ := Measure.dirac point
  let P := constructedBrownianDriverMeasure J
  let B := constructedBrownianDriver J
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability J
  let : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let Pj := (μ.prod P).completion
  let : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let hBm := constructedCouplingDriver_measurable J
  let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
  have hBrown := (constructedBrownianDrivers_contract J).1
  have hIndep := constructedBrownianDrivers_iIndepFun_paths J
  obtain ⟨C,hB,hBa,hInd,κ,hCharts⟩ := exists_twoRegularUnequalProductCouplingBasis_withInteriorCharts F hInterval hNull L hb R
      Dₗ Dᵤ G hc P B hBrown hBm hIndep x μ hρ hNoise Ly hyb
  obtain ⟨A⟩ := hCharts hSeg xi.property.2 (T := 1) zero_lt_one
  obtain ⟨_,_,_,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ P B hBrown hBm hIndep
  have hNullJ (N : Set (InitialProductSpace μ P)) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hDirac : ∀ᵐ p ∂μ, p = point := by simp [μ,ae_dirac_eq]
  have hLaw := initialProductCompleteFiltration_initial_hasLaw μ P
  have hInitialFibre : ∀ᵐ ω : InitialProductSpace μ P ∂Pj, ω.1 = point :=
    ae_of_ae_map hLaw.aemeasurable (hLaw.map_eq.symm ▸ hDirac)
  have hInit : ∀ᵐ ω ∂Pj, (C.observation 0 ω).2 = y₀.val := by
    filter_upwards [hInitialFibre] with ω hω
    rw [C.initial ω,hω]
  let _ (t : ℝ≥0) : IsFiniteKernel (K t) :=
    F.actualTwoRegularUnequalSemigroupKernel_isFinite hInterval hNull L hb R G hc t
  have hPair (t : ℝ≥0) (z : Live) : (∫⁻ q, h (liveYProjection q) ∂K t z) =
      fellerDoobEigenvalue rate t * h (liveYProjection z) :=
    eigen_comp_projection measurable_liveYProjection (K t) (Kdual t)
      (F.actualTwoRegularUnequalSemigroupKernel_project_y hInterval hNull L hb R G hc t) hh (hEigen t) z
  let density := nnrealKilledRandomInitialDoobDensity z₀ C.observation C.lifetime
    (fun z : Live => h (liveYProjection z)) (fellerDoobEigenvalue rate)
  obtain ⟨hD,hD0,hProb⟩ := C.lowerDoobDensity_martingale z₀ rate h hh hPosFin hPair
  have hDC := C.lowerDoobDensity_continuousAt_of_chart z₀ rate h O hO H hH.continuous.continuousOn hRep
  obtain ⟨j,hClockPos⟩ : ∃ j, 0 < Pj {ω | 0 < A.clock j ω} := by
    by_contra! hZero
    have hEach (j : ℕ) : ∀ᵐ ω ∂Pj, ¬ 0 < A.clock j ω :=
      ae_iff.mpr (by simpa only [not_not] using le_antisymm (hZero j) bot_le)
    have hFalse : ∀ᵐ _ ∂Pj, False := by
      filter_upwards [A.clock_eventually_pos,ae_all_iff.mpr hEach] with ω hp hn
      obtain ⟨j,hj⟩ := hp.exists
      exact hn j hj
    have hUniv : Pj univ = 0 := by simpa using ae_iff.mp hFalse
    rw [measure_univ] at hUniv
    exact one_ne_zero hUniv
  obtain ⟨g,hg,_,hgEq⟩ := R.exists_lampertiInverse_C2_extension hc hlu hSeg
  choose S hPush using fun i => A.exists_lowerLampertiPrefix R hc hlu hSeg (fun N _ => hNullJ N) j i
  let J₀ := Fin 0 ⊕ Fin (n+1)
  let idx : J₀ → J := Sum.elim Fin.elim0 Sum.inr
  let BJ (i : J₀) (t : ℝ≥0) (ω : InitialProductSpace μ P) := B (idx i) t ω.2
  let X (t : ℝ≥0) (ω : InitialProductSpace μ P) : J₀ → ℝ :=
    Sum.elim Fin.elim0 (fun i => (S i).path t ω)
  let β (t : ℝ≥0) (ω : InitialProductSpace μ P) : J₀ → ℝ :=
    Sum.elim Fin.elim0 (fun i => (S i).drift t ω)
  have hIdx : Function.Injective idx := by
    intro i k hik
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases k with
      | inl k => exact Fin.elim0 k
      | inr k => exact congrArg Sum.inr (Sum.inr.inj hik)
  have hXa : StronglyAdapted ℱj X := by
    intro t
    let : MeasurableSpace (InitialProductSpace μ P) := ℱj t
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval fun i => by
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => exact ((S i).path_adapted t).measurable
  have hβa : StronglyAdapted ℱj β := by
    intro t
    let : MeasurableSpace (InitialProductSpace μ P) := ℱj t
    apply Measurable.stronglyMeasurable
    exact Measurable.of_eval fun i => by
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => exact ((S i).drift_adapted t).measurable
  have hXc (ω : InitialProductSpace μ P) : Continuous (fun t => X t ω) :=
    continuous_pi fun i => Sum.rec (fun i => Fin.elim0 i) (fun i => (S i).path_continuous ω) i
  have hβc (ω : InitialProductSpace μ P) : Continuous (fun t => β t ω) :=
    continuous_pi fun i => Sum.rec (fun i => Fin.elim0 i) (fun i => (S i).drift_continuous ω) i
  have hXI : ∀ᵐ ω ∂Pj, ∀ t ≤ A.clock j ω, ∀ i, X t ω i-X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), β r.toNNReal ω i) = BJ i t ω-BJ i 0 ω := by
    filter_upwards [ae_all_iff.mpr (fun i => (S i).equation),ae_all_iff.mpr hPush]
      with ω he hp t ht i
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i =>
      simpa [X,β,BJ,idx,(hp i t ht).1,(hp i t ht).2] using he i t ht
  have hPath : ∀ᵐ ω ∂Pj, ∀ t ≤ A.clock j ω, ∀ i,
      X t ω (.inr i) = ϕ ((C.observation t ω).2 i) := by
    filter_upwards [ae_all_iff.mpr (fun i => (S i).physical_path),A.lower_eq] with ω hp he t ht i
    change (S i).path t ω = _
    exact (hp i t ht).trans (congrArg ϕ (he j t ht i))
  have hDrift : ∀ᵐ ω ∂Pj, ∀ t ≤ A.clock j ω, ∀ i,
      β t ω (.inr i) = scalarDiffusionGenerator a dualDrift ϕ ((C.observation t ω).2 i) := by
    filter_upwards [ae_all_iff.mpr (fun i => (S i).physical_drift),A.lower_eq] with ω hp he t ht i
    change (S i).drift t ω = _
    exact (hp i t ht).trans (congrArg (scalarDiffusionGenerator a dualDrift ϕ) (he j t ht i))
  let weight := lowerDiscountWeight (X := Fin 0) g H rate (h y₀).toReal
  have hWeight := contDiff_lowerDiscountWeight (X := Fin 0) hg hH rate (h y₀).toReal
  have hLiveThrough : ∀ᵐ ω ∂Pj, ∀ t ≤ A.clock j ω, (t : WithTop ℝ≥0) < C.lifetime ω :=
    A.clock_live.mono fun ω hs t ht => (WithTop.coe_le_coe.mpr ht).trans_lt (hs j)
  have hDAt : ∀ᵐ ω ∂Pj, ∀ t ≤ A.clock j ω, ContinuousAt (fun s => density s ω) t := by
    filter_upwards [hDC,hLiveThrough,A.range] with ω hd hl hr t ht
    exact hd t (hl t ht) (hBox _ (hr j t ht).2)
  have hDRep : ∀ᵐ ω ∂Pj, ∀ t ≤ A.clock j ω,
      density t ω = weight (timeSpaceState X t ω) := by
    filter_upwards [hPath,hInit,hLiveThrough,A.range,C.live] with ω hp hi hl hr hLive t ht
    have h0 := hLive 0 (hl 0 bot_le)
    have hNow := hLive t (hl t ht)
    have hInitPoint : (⟨(C.observation 0 ω).2,h0.2.1,h0.2.2.2⟩ : Y) = y₀ :=
      Subtype.ext hi
    have hG : (fun i => g (X t ω (.inr i))) = (C.observation t ω).2 := by
      funext i
      rw [hp t ht i]
      have hi' := (hr j t ht).2 i
      exact (hgEq _ hi').self_of_nhds.trans (R.lampertiInverse_lamperti hc (hSeg hi'))
    change _ = (Real.exp (-rate*(t:ℝ)) / (h y₀).toReal)*H (fun i => g (X t ω (.inr i)))
    dsimp only [density]
    rw [C.lowerDoobDensity_eq_of_live z₀ rate h (hl t ht) h0 hNow,hInitPoint,hG,
      hRep _ (hBox _ (hr j t ht).2),div_mul_eq_mul_div]
  obtain ⟨M,hM⟩ := exists_unitTimeSpace_partial_bound_on_box weight hWeight 1 (ϕ l) (ϕ u)
  have hm := R.lampertiPrimitive_strictMonoOn hc
  have hBound : ∀ᵐ ω ∂Pj, ∀ t ≤ A.clock j ω, ∀ i,
      ‖vectorPartial weight (Sum.inr i) (timeSpaceState X t ω)‖ ≤ (M : ℝ) := by
    filter_upwards [hPath,A.range] with ω hp hr t ht i
    apply hM _ ⟨t.coe_nonneg,show (t:ℝ) ≤ 1 from by exact_mod_cast ht.trans (A.clock_le j ω).2⟩
    intro q
    cases q with
    | inl q => exact Fin.elim0 q
    | inr q =>
      change X t ω (.inr q) ∈ _
      rw [hp t ht q]
      have hi := (hr j t ht).2 q
      exact ⟨hm.monotoneOn (hSeg ⟨le_rfl,hlu⟩) (hSeg hi) hi.1,
        hm.monotoneOn (hSeg hi) (hSeg ⟨hlu,le_rfl⟩) hi.2⟩
  let residual := (∑ i, (a (y₀.val i)*vectorSecondPartial H i i y₀.val +
    dualDrift (y₀.val i)*vectorPartial H i y₀.val)) - rate*H y₀.val
  have hInitialGenerator : ∀ᵐ ω ∂Pj, unitItoGenerator (β 0 ω) weight (timeSpaceState X 0 ω) =
      residual / (h y₀).toReal := by
    filter_upwards [hPath,hDrift,hInit] with ω hp hd hi
    have hv (i : Fin (n+1)) : timeSpaceState X 0 ω (Sum.inr (Sum.inr i)) = ϕ (y₀.val i) := by
      change X 0 ω (.inr i) = _
      rw [hp 0 bot_le i,hi]
    have hβ (i : Fin (n+1)) : β 0 ω (.inr i) = scalarDiffusionGenerator a dualDrift ϕ (y₀.val i) := by
      rw [hd 0 bot_le i,hi]
    rw [lowerDiscountWeight_unitItoGenerator_eq_physical R.dual hc hg hH rate (h y₀).toReal
      (timeSpaceState X 0 ω) y₀.val y₀.property.2 hv (fun i => hgEq _ (Ioo_subset_Icc_self (hy₀ i)))
      (β 0 ω) hβ]
    change Real.exp (-rate*(↑(0:ℝ≥0) : ℝ)) / (h y₀).toReal * residual = _
    simp only [NNReal.coe_zero,mul_zero,Real.exp_zero,div_eq_mul_inv,mul_comm,mul_one]
  have hZero := initialUnitWeightGenerator_eq_zero_of_unreflected hNullJ BJ
    (fun i => hB (idx i)) (fun i => hBa (idx i)) (fun i => hInd (idx i))
    (fun i k hik => hCross (idx i) (idx k) (hIdx.ne hik))
    (fun i k hik => hJoint (idx i) (idx k) (hIdx.ne hik))
    (A.clock j) (A.clock_isStoppingTime j) hClockPos X β hXa hβa hXc hβc hXI weight hWeight M hBound
    1 zero_lt_one density hD hD0
    (Eventually.of_forall fun ω => nnrealKilledRandomInitialDoobDensity_nonneg
      z₀ C.observation C.lifetime (fun z : Live => h (liveYProjection z)) (fellerDoobEigenvalue rate) 1 ω)
    (hProb 1) hDAt hDRep _ hInitialGenerator
  have hNonzero : (h y₀).toReal ≠ 0 := (ENNReal.toReal_pos (hPosFin y₀).1.ne' (hPosFin y₀).2.ne).ne'
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hZero).resolve_right hNonzero)

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
