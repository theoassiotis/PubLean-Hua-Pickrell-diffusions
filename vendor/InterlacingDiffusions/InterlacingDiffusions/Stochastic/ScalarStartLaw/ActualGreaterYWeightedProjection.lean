module

public import InterlacingDiffusions.Analysis.GreaterYBlockProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYEndpointTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYTerminalMarginal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwining

/-! Weighting the opposite unequal-size source fibre requires exhausting
both exterior Y intervals. All their traces are the actual scalar ones. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- The source initial Y fibre with the full two exterior intervals. -/
def greaterYInitialFibre {n : ℕ} (I : Set ℝ) (x : Fin n → ℝ) : Set (Fin (n+1) → ℝ) :=
  {y | greaterYInterlaces x y ∧ ∀ i, y i ∈ I}

theorem measurableSet_greaterYInitialFibre {n : ℕ} {I : Set ℝ}
    (hI : MeasurableSet I) (x : Fin n → ℝ) : MeasurableSet (greaterYInitialFibre I x) := by
  change MeasurableSet ((fun y : Fin (n+1) → ℝ => (x,y)) ⁻¹'
    {z | greaterYInterlaces z.1 z.2} ∩ scalarInteriorProduct I (n+1))
  exact ((isClosed_greaterYInterlacing n).measurableSet.preimage
    (measurable_const.prodMk measurable_id)).inter (measurableSet_scalarInteriorProduct hI (n+1))

/-- Exhaust the full initial fibre once the two exterior primitive traces
and the finite interval identities have been proved for the scalar model. -/
theorem integral_weighted_greaterYDensity_of_exhaustion {n : ℕ} {I : Set ℝ} {c : ℝ}
    (E : ScalarInteriorExhaustion I c) (hI : IsOpen I) (hOrdI : OrdConnected I)
    (p cdf phat : ℝ → ℝ → ℝ) (speed : ℝ → ℝ)
    (x xp : Fin (n+1) → ℝ) (yp : Fin (n+2) → ℝ)
    (hx : ∀ i, x i ∈ I) (hOrder : Monotone x)
    (hLocal : ∀ lo hi : Fin (n+2) → ℝ, (∀ i, lo i ≤ hi i) →
      (∀ i, Icc (lo i) (hi i) ⊆ I) → DiffusionProjectionLocalData p cdf phat speed xp yp lo hi)
    (hPTrace : ∀ j, Tendsto (fun m => p (E.lower m) (xp j)) atTop (𝓝 0) ∧
      Tendsto (fun m => p (E.upper m) (xp j)) atTop (𝓝 0))
    (hCDFTrace : ∀ j, Tendsto (fun m => cdf (E.lower m) (yp j)) atTop (𝓝 1) ∧
      Tendsto (fun m => cdf (E.upper m) (yp j)) atTop (𝓝 0))
    (hNonneg : ∀ᵐ y ∂volume.restrict (greaterYInitialFibre I x), 0 ≤ (∏ i, speed (y i)) *
      diffusionBlockDensity (greaterYRankStep (n+1)) p cdf phat speed x xp y yp) :
    let d := fun y : Fin (n+2) → ℝ => (∏ i, speed (y i)) *
      diffusionBlockDensity (greaterYRankStep (n+1)) p cdf phat speed x xp y yp
    IntegrableOn d (greaterYInitialFibre I x) ∧
      (∫ y in greaterYInitialFibre I x, d y) =
        (∏ j, speed (yp j)) * determinantKernel p x xp := by
  intro d
  let J := greaterYInitialFibre I x
  let μ : Measure (Fin (n+2) → ℝ) := volume.restrict J
  let lo (m : ℕ) : Fin (n+2) → ℝ := Fin.cons (min (E.lower m) (x 0)) x
  let hi (m : ℕ) : Fin (n+2) → ℝ := Fin.snoc x (max (E.upper m) (x (Fin.last n)))
  let K (m : ℕ) : Set (Fin (n+2) → ℝ) := Icc (lo m) (hi m)
  have hHiLast (m : ℕ) : hi m (Fin.last (n+1)) = max (E.upper m) (x (Fin.last n)) :=
    Fin.snoc_last _ _
  have hHiCast (m : ℕ) (j : Fin (n+1)) : hi m j.castSucc = x j :=
    Fin.snoc_castSucc _ _ _
  have hLowerMem (m : ℕ) : E.lower m ∈ I :=
    E.inside m (left_mem_Icc.mpr ((E.lower_initial m).trans (E.upper_initial m)).le)
  have hUpperMem (m : ℕ) : E.upper m ∈ I :=
    E.inside m (right_mem_Icc.mpr ((E.lower_initial m).trans (E.upper_initial m)).le)
  have hLoMem (m : ℕ) (i : Fin (n+2)) : lo m i ∈ I := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change min (E.lower m) (x 0) ∈ I
      rcases le_total (E.lower m) (x 0) with h | h
      · rw [min_eq_left h]; exact hLowerMem m
      · rw [min_eq_right h]; exact hx 0
    · exact hx j
  have hHiMem (m : ℕ) (i : Fin (n+2)) : hi m i ∈ I := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hHiLast]
      rcases le_total (E.upper m) (x (Fin.last n)) with h | h
      · rw [max_eq_right h]; exact hx _
      · rw [max_eq_left h]; exact hUpperMem m
    · simpa only [hHiCast] using hx j
  have hOrderK (m : ℕ) (i : Fin (n+2)) : lo m i ≤ hi m i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · change min (E.lower m) (x 0) ≤ hi m (0 : Fin (n+2))
      have h0 : hi m (0 : Fin (n+2)) = x 0 := hHiCast m 0
      rw [h0]
      exact min_le_right _ _
    · rw [show lo m i.succ = x i from rfl]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last,hHiLast]
        exact le_max_right _ _
      · rw [show j.castSucc.succ = j.succ.castSucc by apply Fin.ext; rfl,hHiCast]
        exact hOrder j.castSucc_lt_succ.le
  have hSub (m : ℕ) : K m ⊆ J := by
    intro y hy
    change lo m ≤ y ∧ y ≤ hi m at hy
    refine ⟨fun i => ⟨?_,hy.1 i.succ⟩,fun i => hOrdI.out (hLoMem m i) (hHiMem m i)
      ⟨hy.1 i,hy.2 i⟩⟩
    simpa only [hHiCast] using hy.2 i.castSucc
  have hRestr (m : ℕ) : μ.restrict (K m) = volume.restrict (K m) :=
    Measure.restrict_restrict_of_subset (hSub m)
  have hCover : AECover μ atTop K := by
    refine ⟨(ae_restrict_mem (measurableSet_greaterYInitialFibre hI.measurableSet x)).mono
      (fun y hy => ?_),fun _ => measurableSet_Icc⟩
    obtain ⟨l,hl⟩ := E.covers (y 0) (hy.2 0)
    obtain ⟨u,hu⟩ := E.covers (y (Fin.last (n+1))) (hy.2 (Fin.last (n+1)))
    filter_upwards [eventually_ge_atTop l,eventually_ge_atTop u] with m hlm hum
    change lo m ≤ y ∧ y ≤ hi m
    constructor
    · intro i
      refine Fin.cases ?_ (fun i => (hy.1 i).2) i
      exact (min_le_left _ _).trans ((E.lower_antitone hlm).trans hl.1.le)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [hHiLast]
        exact hu.2.le.trans ((E.upper_monotone hum).trans (le_max_left _ _))
      · rw [hHiCast]
        exact (hy.1 i).1
  let rank := greaterYRankStep (n+1)
  let hData (m : ℕ) := hLocal (lo m) (hi m) (hOrderK m)
    (fun i => hOrdI.out (hLoMem m i) (hHiMem m i))
  have hFin (m : ℕ) : IntegrableOn d (K m) μ := by
    rw [IntegrableOn,hRestr m]
    exact integrableOn_weighted_diffusionBlockDensity_rectangle rank p cdf
      phat speed x xp yp (lo m) (hi m) (hData m).integrable_lowerRows
  have hLoEvent : ∀ᶠ m in atTop, lo m 0 = E.lower m := by
    obtain ⟨m,hm⟩ := E.covers (x 0) (hx 0)
    filter_upwards [eventually_ge_atTop m] with j hj
    exact min_eq_left ((E.lower_antitone hj).trans hm.1.le)
  have hHiEvent : ∀ᶠ m in atTop, hi m (Fin.last (n+1)) = E.upper m := by
    obtain ⟨m,hm⟩ := E.covers (x (Fin.last n)) (hx (Fin.last n))
    filter_upwards [eventually_ge_atTop m] with j hj
    rw [hHiLast]
    exact max_eq_left (hm.2.le.trans (E.upper_monotone hj))
  have hLoLimit (f : ℝ → ℝ) (v₀ : ℝ)
      (h : Tendsto (fun m => f (E.lower m)) atTop (𝓝 v₀)) (i : Fin (n+2)) :
      Tendsto (fun m => f (lo m i)) atTop (𝓝 ((@Fin.cons (n+1) (fun _ => ℝ) v₀ (fun j => f (x j))) i)) := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · simpa only [Fin.cons_zero] using h.congr' (hLoEvent.mono fun _ he => congrArg f he.symm)
    · exact tendsto_const_nhds
  have hHiLimit (f : ℝ → ℝ) (v₀ : ℝ)
      (h : Tendsto (fun m => f (E.upper m)) atTop (𝓝 v₀)) (i : Fin (n+2)) :
      Tendsto (fun m => f (hi m i)) atTop (𝓝 ((@Fin.snoc (n+1) (fun _ => ℝ) (fun j => f (x j)) v₀) i)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using h.congr' (hHiEvent.mono fun _ he => congrArg f he.symm)
    · simpa only [hHiCast,Fin.snoc_castSucc] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => f (x j)) atTop (𝓝 (f (x j))))
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := BlockFormula.A p x xp
  let U : Matrix (Fin (n+1)) (Fin (n+2)) ℝ := fun i j => cdf (x i) (yp j)
  let w : Fin (n+2) → ℝ := fun j => speed (yp j)
  let Bm := (U-rank) * Matrix.diagonal w
  let Ccut (m : ℕ) : Matrix (Fin (n+2)) (Fin (n+1)) ℝ :=
    fun i j => p (lo m i) (xp j) - p (hi m i) (xp j)
  let Dcut (m : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
    fun i j => w j * (cdf (lo m i) (yp j) - cdf (hi m i) (yp j))
  let CLimit := greaterYDifference (n+1) * A
  let DLimit := (greaterYLeftCDFTrace (n+1) + greaterYDifference (n+1) * U) * Matrix.diagonal w
  have hC (i j) : Tendsto (fun m => Ccut m i j) atTop (𝓝 (CLimit i j)) := by
    obtain ⟨hL,hU⟩ := hPTrace j
    rw [show CLimit i j = (greaterYDifference (n+1) * A) i j from rfl,
      greaterYDifference_mul_endpointValues]
    exact (hLoLimit (fun x => p x (xp j)) 0 hL i).sub
      (hHiLimit (fun x => p x (xp j)) 0 hU i)
  have hD (i j) : Tendsto (fun m => Dcut m i j) atTop (𝓝 (DLimit i j)) := by
    obtain ⟨hL,hU⟩ := hCDFTrace j
    dsimp only [DLimit]
    rw [Matrix.mul_diagonal,greaterYLeftCDFTrace_add_mul_endpointValues,mul_comm]
    exact ((hLoLimit (fun x => cdf x (yp j)) 1 hL i).sub
      (hHiLimit (fun x => cdf x (yp j)) 0 hU i)).const_mul (w j)
  have hMat : Tendsto (fun m => Matrix.fromBlocks A Bm (Ccut m) (Dcut m)) atTop
      (𝓝 (Matrix.fromBlocks A Bm CLimit DLimit)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    cases i <;> cases j
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hC _ _
    · exact hD _ _
  have hIntCut : Tendsto (fun m => ∫ y in K m, d y ∂μ) atTop
      (𝓝 ((Matrix.fromBlocks A Bm CLimit DLimit).det)) := by
    apply ((continuous_id.matrix_det).continuousAt.tendsto.comp hMat).congr'
    apply Eventually.of_forall
    intro m
    change (Matrix.fromBlocks A Bm (Ccut m) (Dcut m)).det = ∫ y in K m, d y ∂μ
    rw [hRestr m]
    have hB : Bm = fun i j => speed (yp j) * (cdf (x i) (yp j) - rank i j) := by
      ext i j
      dsimp only [Bm]
      rw [Matrix.mul_diagonal]
      exact mul_comm _ _
    rw [hB]
    exact (integral_weighted_diffusionBlockDensity_rectangle_of_local rank p cdf
      phat speed x xp yp (lo m) (hi m) (hData m)).symm
  have hInt := hCover.integrable_of_integral_tendsto_of_nonneg_ae _ hFin hNonneg hIntCut
  refine ⟨hInt,(hCover.integral_eq_of_tendsto _ hInt hIntCut).trans ?_⟩
  exact det_diffusionBlock_greaterY_initial_rows A U w

namespace Stochastic.ScalarStartLaw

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
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k


variable {n : ℕ}
local notation "X" => Fin (n+1) → ℝ
local notation "Y" => Fin (n+2) → ℝ

/-- The literal weighted projection of the nonregular opposite unequal
block. Conditions (10) and (11) give its two exterior primitive limits. -/
theorem integral_actual_weighted_greaterYDensity
    (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x xp : X) (yp : Y)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x)
    (hTerminal : StrictMono (Sum.elim xp yp ∘ greaterYFlowRankEquiv (n+1))) :
    let d := fun y : Y => (∏ i, mhat (y i)) *
      diffusionBlockDensity (greaterYRankStep (n+1)) (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    IntegrableOn d (greaterYInitialFibre I x) ∧
      (∫ y in greaterYInitialFibre I x, d y) =
        (∏ j, mhat (yp j)) * determinantKernel (p t) x xp := by
  apply integral_weighted_greaterYDensity_of_exhaustion E R.isOpen R.ordConnected
    (p t) (F.absorbedRealCDF t) (phat t) mhat x xp yp hx hOrder
  · intro lo hi hOrd hInside
    exact actual_diffusionProjectionLocalData_of_nonregular F G R hNull hc hk hv
      (Or.inr hLower) (Or.inr hUpper) ht xp yp lo hi hxp hyp hOrd hInside
  · intro j
    exact F.greaterY_density_outer_cutoff_traces R hNull hc hk ⟨v,hv⟩
      ⟨xp j,hxp j⟩ hLower hUpper ht E
  · intro j
    exact F.greaterY_absorbedCDF_outer_cutoff_traces G R hNull hc hk ⟨v,hv⟩
      ⟨yp j,hyp j⟩ hLower hUpper t E
  · filter_upwards [ae_restrict_mem (measurableSet_greaterYInitialFibre R.isOpen.measurableSet x)] with y hy
    have h := actual_absorbedBlockDensity_nonneg_weak_start F G R hNull hc hk hv
      (Or.inr hLower) (Or.inr hUpper) (greaterYFlowRankEquiv (n+1)) ht x xp y yp hx hxp hy.2 hyp
      (monotone_greaterYFlowRankEquiv hy.1) hTerminal
    have hRank : (fun i j => flowRankShift (fun k => ((greaterYFlowRankEquiv (n+1)).symm k).val)
        (.inl i) (.inr j)) = greaterYRankStep (n+1) :=
      funext fun i => funext fun j => greaterYFlowRankShift_upperRight i j
    rw [hRank] at h
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk _).le)) h

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
