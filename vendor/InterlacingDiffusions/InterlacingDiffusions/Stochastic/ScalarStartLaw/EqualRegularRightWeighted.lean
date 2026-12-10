module

public import InterlacingDiffusions.Kernel.HTransform
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RightRegularInitialBoundaryTraces
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwiningMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularWeightedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperKernel

/-! Equal-size weighted fibre integration at a regular reflecting right
endpoint. The left limit uses the actual absorbed cumulative and the
vanishing starting density under the primal Feller N test. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {wall c : ℝ}
  {W : ScalarOneWallExhaustion I false wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

variable (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (v₀ u v : I)
  (huv : u.val < v.val) (hN : scalarFellerLowerN a b I c k v₀.val = ⊤)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

include U G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
set_option maxHeartbeats 1600000 in
/-- The equal-size initial fibre integral of the actual right-regular
block is the upper Karlin–McGregor determinant times terminal speed.
The primal left endpoint is natural or exit and the start is interior. -/
theorem integral_actualRightRegular_weighted_equalDensity {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x xp yp : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I)
    (hOrder : Monotone x)
    (hTerminal : StrictMono (Sum.elim xp yp ∘ equalFlowRankEquiv (n+1))) :
    let d := fun y : Fin (n+1) → ℝ => (∏ i, mhat (y i)) *
      BlockFormula.equalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y yp
    IntegrableOn d (equalInitialFibre I x) volume ∧
      (∫ y in equalInitialFibre I x, d y) =
        (∏ j, mhat (yp j)) * determinantKernel (p t u v) x xp := by
  intro d
  have hTraceP (j : Fin (n+1)) : Tendsto (fun m => p t u v (E.lower m) (xp j)) atTop (𝓝 0) := by
    have h := F.averagedDensity_tendsto_zero_physLower G R D hNull L hb hρ hNoise hc hk
      U v₀ u v huv hN ⟨xp j,hxp j⟩ ht
    have hh := h.comp (scalarInteriorExhaustion_tendsto_lowerStartFilter E)
    simpa only [Function.comp_def] using hh
  have hTraceF (j : Fin (n+1)) : Tendsto (fun m => F.absorbedRealCDF t (E.lower m) (yp j)) atTop (𝓝 1) :=
    F.absorbedRealCDF_startLowerExhaustion_tendsto_one G R D hNull L hb hρ hNoise hc hk
      v₀ ⟨yp j,hyp j⟩ hN t E
  let J := equalInitialFibre I x
  let μ : Measure (Fin (n+1) → ℝ) := volume.restrict J
  let l (m : ℕ) : Fin (n+1) → ℝ :=
    Fin.cons (min (E.lower m) (x 0)) (fun i => x i.castSucc)
  let K (m : ℕ) : Set (Fin (n+1) → ℝ) := Icc (l m) x
  have hLeft (m : ℕ) : E.lower m ∈ I :=
    E.inside m (left_mem_Icc.mpr ((E.lower_initial m).trans (E.upper_initial m)).le)
  have hLI (m : ℕ) (i : Fin (n+1)) : l m i ∈ I := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change min (E.lower m) (x 0) ∈ I
      rcases le_total (E.lower m) (x 0) with h | h
      · rw [min_eq_left h]; exact hLeft m
      · rw [min_eq_right h]; exact hx 0
    · exact hx _
  have hOrderK (m : ℕ) (i : Fin (n+1)) : l m i ≤ x i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact min_le_right _ _
    · exact hOrder j.castSucc_lt_succ.le
  have hSub (m : ℕ) : K m ⊆ J := by
    intro y hy
    change l m ≤ y ∧ y ≤ x at hy
    refine ⟨⟨hy.2,fun i j hij => ?_⟩,fun i => R.ordConnected.out (hLI m i) (hx i)
      ⟨hy.1 i,hy.2 i⟩⟩
    revert hij
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · intro hij
      have hi : i = j.castSucc := Fin.ext (by simpa only [Fin.val_succ,Fin.val_castSucc,Nat.add_right_cancel_iff] using hij)
      rw [hi]
      exact hy.1 j.succ
  have hRestr (m : ℕ) : μ.restrict (K m) = volume.restrict (K m) :=
    Measure.restrict_restrict_of_subset (hSub m)
  have hCover : AECover μ atTop K := by
    refine ⟨(ae_restrict_mem (measurableSet_equalInitialFibre R.isOpen.measurableSet x)).mono
      (fun y hy => ?_),fun m => measurableSet_Icc⟩
    obtain ⟨m,hm⟩ := E.covers (y 0) (hy.2 0)
    filter_upwards [eventually_ge_atTop m] with j hj
    change l j ≤ y ∧ y ≤ x
    refine ⟨?_,hy.1.1⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (min_le_left _ _).trans ((E.lower_antitone hj).trans hm.1.le)
    · exact hy.1.2 i.castSucc i.succ rfl
  let bI : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => if i.val < j.val then 1 else 0
  let hData (m : ℕ) := F.actualOneWallProjectionLocalData G R D hNull hc hk L hb hρ hNoise
    v₀ u v huv (Or.inr hN) ht xp yp (l m) x hxp hyp (hOrderK m)
    (fun i z hz => Or.inr (R.ordConnected.out (hLI m i) (hx i) hz))
    (fun i z hz => R.ordConnected.out (hLI m i) (hx i) (Ioo_subset_Icc_self hz))
  have hPos : ∀ᵐ y ∂μ, 0 ≤ d y := by
    filter_upwards [ae_restrict_mem (measurableSet_equalInitialFibre R.isOpen.measurableSet x)] with y hy
    have hd := F.actualOneWallBlockDensity_nonneg_weak G R D hNull hc hk L hb hρ hNoise
      v₀ u v huv (Or.inr hN) (equalFlowRankEquiv (n+1)) ht x xp y yp
      (fun i => Or.inr (hx i)) hxp hy.2 hyp (monotone_equalFlowRankEquiv hy.1) hTerminal
    have hd' : 0 ≤ BlockFormula.equalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x xp y yp := by
      simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity, equalFlowRankEquiv_symm_val,
        equalFlowRankShift_upperRight] using hd
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk _).le)) hd'
  have hFin (m : ℕ) : IntegrableOn d (K m) μ := by
    rw [IntegrableOn,hRestr m]
    simpa only [IntegrableOn, d, K, bI, BlockFormula.equalDensity_eq_diffusionBlockDensity] using
      integrableOn_weighted_diffusionBlockDensity_rectangle bI (p t u v) (F.absorbedRealCDF t) (phat t)
        mhat x xp yp (l m) x (hData m).integrable_lowerRows
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := BlockFormula.A (p t u v) x xp
  let U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (fun i j => F.absorbedRealCDF t (x i) (yp j))
  let w (j : Fin (n+1)) := mhat (yp j)
  let Bm : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => w j * (U i j - bI i j)
  let Ccut (m : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i j => p t u v (l m i) (xp j) - p t u v (x i) (xp j)
  let Dcut (m : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i j => w j * (F.absorbedRealCDF t (l m i) (yp j) - F.absorbedRealCDF t (x i) (yp j))
  have hEventually : ∀ᶠ m in atTop, l m 0 = E.lower m := by
    obtain ⟨m,hm⟩ := E.covers (x 0) (hx 0)
    filter_upwards [eventually_ge_atTop m] with j hj
    change min (E.lower j) (x 0) = E.lower j
    exact min_eq_left ((E.lower_antitone hj).trans hm.1.le)
  have hC (i j : Fin (n+1)) : Tendsto (fun m => Ccut m i j) atTop (𝓝 (equalInitialProjectionC A i j)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · have h := hTraceP j
      have ht' : Tendsto (fun m => p t u v (l m 0) (xp j)) atTop (𝓝 0) :=
        h.congr' (hEventually.mono fun _ hm => congrArg (fun z => p t u v z (xp j)) hm.symm)
      simpa only [Ccut, equalInitialProjectionC, Matrix.of_apply, Fin.cons_zero,
        A, BlockFormula.A, zero_sub] using
        ht'.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => p t u v (x 0) (xp j)) atTop (𝓝 (p t u v (x 0) (xp j))))
    · exact tendsto_const_nhds
  have hD (i j : Fin (n+1)) : Tendsto (fun m => Dcut m i j) atTop
      (𝓝 (equalInitialProjectionD U w i j)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · have h := hTraceF j
      have ht' : Tendsto (fun m => F.absorbedRealCDF t (l m 0) (yp j)) atTop (𝓝 1) :=
        h.congr' (hEventually.mono fun _ hm => congrArg (fun u => F.absorbedRealCDF t u (yp j)) hm.symm)
      simpa only [Dcut, equalInitialProjectionD, Matrix.of_apply, Fin.cons_zero, U] using
        (ht'.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => F.absorbedRealCDF t (x 0) (yp j))
          atTop (𝓝 (F.absorbedRealCDF t (x 0) (yp j))))).const_mul (w j)
    · exact tendsto_const_nhds
  have hMat : Tendsto (fun m => Matrix.fromBlocks A Bm (Ccut m) (Dcut m)) atTop
      (𝓝 (Matrix.fromBlocks A Bm (equalInitialProjectionC A) (equalInitialProjectionD U w))) := by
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
      (𝓝 ((Matrix.fromBlocks A Bm (equalInitialProjectionC A) (equalInitialProjectionD U w)).det)) := by
    apply ((continuous_id.matrix_det).continuousAt.tendsto.comp hMat).congr'
    apply Eventually.of_forall
    intro m
    change (Matrix.fromBlocks A Bm (Ccut m) (Dcut m)).det = ∫ y in K m, d y ∂μ
    rw [hRestr m]
    simpa only [d, K, A, Bm, U, Ccut, Dcut, w, bI, Matrix.of_apply,
      BlockFormula.equalDensity_eq_diffusionBlockDensity] using
      (integral_weighted_diffusionBlockDensity_rectangle_of_local bI (p t u v) (F.absorbedRealCDF t)
        (phat t) mhat x xp yp (l m) x (hData m)).symm
  have hInt := hCover.integrable_of_integral_tendsto_of_nonneg_ae _ hFin hPos hIntCut
  refine ⟨hInt, (hCover.integral_eq_of_tendsto _ hInt hIntCut).trans ?_⟩
  exact det_diffusionBlock_equal_initial_rows A U w

include U G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
set_option maxHeartbeats 1600000 in
/-- Positive-measure form of (25) for the equal-size literal terminal
reference measure on the weak live carrier. -/
theorem map_snd_actualRightRegular_weightedEqualDensity {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I) (hOrder : Monotone x) :
    let ν := terminalInterlacingVolume {z | equalInterlaces z.1 z.2} I
    let μ : Measure (Fin (n+1) → ℝ) := volume.restrict (equalInitialFibre I x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      BlockFormula.equalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t u v) x z.1)) := by
  intro ν μ q
  let W : Set ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) := {z |
    Sum.elim z.1 z.2 ∘ equalFlowRankEquiv (n+1) ∈ interiorStrictChamber I (2*(n+1))}
  have hRef : volume.restrict W = ν :=
    volume_restrict_strictRanked_eq_terminalInterlacing (equalFlowRankEquiv (n+1)) I
      {z | equalInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalEqual
      (fun _ hz => monotone_equalInterlaces_Y hz)
  rw [← hRef]
  let S := (equalInitialFibre I x) ×ˢ W
  have hY : MeasurableSet (equalInitialFibre I x) := measurableSet_equalInitialFibre R.isOpen.measurableSet x
  have hRank : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) =>
      Sum.elim z.1 z.2 ∘ equalFlowRankEquiv (n+1)) := by
    apply continuous_pi
    intro i
    cases h : equalFlowRankEquiv (n+1) i with
    | inl j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inl] using (continuous_apply j).comp
        (continuous_fst : Continuous (Prod.fst : ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) → _))
    | inr j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inr] using (continuous_apply j).comp
        (continuous_snd : Continuous (Prod.snd : ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) → _))
  have hW := (isOpen_interiorStrictChamber R.isOpen (2*(n+1))).measurableSet.preimage hRank.measurable
  have hS : MeasurableSet S := hY.prod hW
  have hTerm (z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) (hz : z ∈ W) :
      (∀ i, z.1 i ∈ I) ∧ ∀ j, z.2 j ∈ I := by
    have h := hz.2
    exact ⟨fun i => by simpa using h ((equalFlowRankEquiv (n+1)).symm (.inl i)),
      fun i => by simpa using h ((equalFlowRankEquiv (n+1)).symm (.inr i))⟩
  have hCont : ContinuousOn q S := by
    simpa only [q,BlockFormula.equalDensity_eq_diffusionBlockDensity] using
      F.actualOneWallWeightedBlockDensity_continuousOn_initialY_terminal
        G R D hNull hc hk L hb hρ hNoise v₀ u v huv (Or.inr hN)
        (fun i j => if i.val < j.val then 1 else 0) ht x (fun i => Or.inr (hx i)) S
        (fun yz hyz => ⟨hyz.1.2,hTerm _ hyz.2⟩)
  have hQ : Measurable (S.indicator q) := by
    classical
    convert hCont.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hNonneg (z) (hz : z ∈ W) : ∀ᵐ y ∂μ, 0 ≤ q (y,z) := by
    filter_upwards [ae_restrict_mem hY] with y hy
    have h := F.actualOneWallBlockDensity_nonneg_weak G R D hNull hc hk L hb hρ hNoise
      v₀ u v huv (Or.inr hN) (equalFlowRankEquiv (n+1)) ht x z.1 y z.2
      (fun i => Or.inr (hx i)) (hTerm z hz).1 hy.2 (hTerm z hz).2
      (monotone_equalFlowRankEquiv hy.1) hz.1
    have hBlock : 0 ≤ BlockFormula.equalDensity (p t u v) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2 := by
      simpa only [BlockFormula.equalDensity_eq_diffusionBlockDensity,equalFlowRankEquiv_symm_val,
        equalFlowRankShift_upperRight] using h
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk (y i)).le)) hBlock
  change Measure.map Prod.snd (((volume.restrict (equalInitialFibre I x)).prod (volume.restrict W)).withDensity _) = _
  rw [Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S W (fun _ => equalInitialFibre I x)
    hS hW (fun _ _ => hY) (fun _ _ => Iff.rfl) q _ hQ hNonneg
  intro z hz
  exact F.integral_actualRightRegular_weighted_equalDensity G R D hNull L hb hρ hNoise
    hc hk U v₀ u v huv hN ht x z.1 z.2 hx (hTerm z hz).1 (hTerm z hz).2 hOrder hz.1

variable {n : ℕ}
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "weakₙ" => {z : Pair | equalInterlaces z.1 z.2}
local notation "rank" => (fun i j => if i.val < j.val then (1 : ℝ) else 0)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+1)
local notation "U₀" => interiorStrictChamber I (n+1)
local notation "S" => interlacingLiveSet weakₙ (insert wall I) I
local notation "S₀" => interlacingLiveSet weakₙ I I
local notation "w" => actualPhysicalDualSpeed I a b c k
local notation "hw" => isClosed_equalInterlacing (n+1)
local notation "hJ" => R.isOpen.measurableSet.insert wall
local notation "Λ₀" => regularWeightedFibreKernel R.isOpen hJ hw w
local notation "hEnd" => (Or.inr hN)

theorem restrict_regularLiveYFibre_equal_eq (x : Xw) :
    (volume : Measure (Fin (n+1) → ℝ)).restrict (regularLiveYFibre (I := I) (weak := weakₙ) x) =
      volume.restrict (equalInitialFibre I x.val) := by
  apply Measure.restrict_congr_set
  have hInj : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), Function.Injective y := by
    rw [volume_pi]
    exact ae_injective_tuple volume (n+1)
  filter_upwards [hInj] with y hy
  apply propext
  exact ⟨fun h => ⟨h.1,h.2.2.2⟩,fun h =>
    ⟨h.1,(monotone_equalInterlaces_Y h.1).strictMono_of_injective hy,x.property.2,h.2⟩⟩

include G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
set_option maxHeartbeats 1200000 in
/-- The genuine upper determinant is measurable after restriction to
the interior reference chamber. This representative agrees with its
literal signed determinant in every interior terminal row. -/
private theorem measurable_rightRegularUpperDensity_indicator {t : ℝ≥0} (ht : 0 < t) (x : Xw) :
    Measurable ((U₀ : Set (Fin (n+1) → ℝ)).indicator
      (fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z))) := by
  classical
  let d := fun z : Fin (n+1) → ℝ => determinantKernel (p t u v) x.val z
  have hS := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hd : ContinuousOn d (U₀ : Set (Fin (n+1) → ℝ)) := by
    let M := fun z : Fin (n+1) → ℝ => Matrix.of (fun i j => p t u v (x.val i) (z j))
    have hM : ContinuousOn M (U₀ : Set (Fin (n+1) → ℝ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply continuous_matrix
      intro i j
      change Continuous (fun z : U₀ => p t u v (x.val i) (z.val j))
      exact (F.averagedDensity_continuousOn_terminal_insertWall G R D hNull hc hk L hb hρ hNoise
        v₀ u v huv hEnd ht (x.property.2 i)).comp_continuous
        ((continuous_apply j).comp continuous_subtype_val) (fun z => z.property.2 j)
    exact continuous_id.matrix_det.comp_continuousOn hM
  have hm : Measurable ((U₀ : Set (Fin (n+1) → ℝ)).indicator d) := by
    convert hd.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ)) <;> simp [hz]
  convert ENNReal.measurable_ofReal.comp hm using 1
  funext z
  by_cases hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ)) <;> simp [hz,d]

include U G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
set_option maxHeartbeats 2100000 in
/-- Equation (25) at an interior upper start for the actual right-regular
equal-size kernels on their physical carriers. -/
theorem actualEqualRightRegularWeightedKernel_intertwining_pos
    {t : ℝ≥0} (ht : 0 < t) (x : Xw) (hx : ∀ i, x.val i ∈ I) :
    let K := F.actualOneWallUpperKernel G R D hNull hc hk L hb hρ hNoise u v t
    let Q := F.actualEqualRightRegularBlockKernel G R D hNull hc hk L hb hρ hNoise u v ⟨t,ht⟩
    (Λ₀ ∘ₖ K) x = (Q ∘ₖ Λ₀) x := by
  intro K Q
  let ν := terminalInterlacingVolume weakₙ I
  let : SFinite ν := by
    dsimp [ν,terminalInterlacingVolume]
    infer_instance
  have hS := measurableSet_regularWeightedLiveCarrier R.isOpen.measurableSet hJ (IsClosed.measurableSet hw)
  have hS₀ := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hV₀ : ∀ᵐ z ∂ν, z ∈ (S₀ : Set Pair) := ae_restrict_mem hS₀
  let emb : MeasurableEmbedding (Subtype.val : S → Pair) := MeasurableEmbedding.subtype_coe hS
  let dQ := F.actualOneWallBlockTerminalDensity G R D hNull hc hk L hb hρ hNoise u v weakₙ rank ⟨t,ht⟩
  have hmQ := F.measurable_actualOneWallBlockTerminalDensity G R D hNull hc hk L hb hρ hNoise
    v₀ u v huv hEnd weakₙ hw rank ⟨t,ht⟩
  let em : S × Pair → Pair × Pair := fun z => (z.1.val,z.2)
  have hEm : MeasurableEmbedding em := emb.prodMap MeasurableEmbedding.id
  obtain ⟨qbar,hbar,hAgree⟩ := hEm.exists_measurable_extend hmQ (fun _ => ⟨0⟩)
  let q (z z' : Pair) := qbar (z,z')
  have hm : Measurable (Function.uncurry q) := by
    convert hbar using 1
    funext z
    rcases z with ⟨_,_⟩
    rfl
  have hq (z : S) (z' : Pair) : q z.val z' = dQ z z' := congrFun hAgree (z,z')
  let dBlock (z z' : Pair) :=
    diffusionBlockDensity rank (p t u v) (F.absorbedRealCDF t) (phat t) mhat
      z.1 z'.1 z.2 z'.2
  have hLit (z : S) (z' : Pair) (hz' : z' ∈ (S₀ : Set Pair)) :
      q z.val z' = ENNReal.ofReal (dBlock z.val z') := by
    rw [hq]
    simp only [dQ,actualOneWallBlockTerminalDensity,indicator_of_mem hz',dBlock]
  have hRows (z : S) : Measure.map Subtype.val (Q z) = ν.withDensity (q z.val) := by
    rw [show Q = F.actualOneWallBlockKernel G R D hNull hc hk L hb hρ hNoise u v
      weakₙ hw rank ⟨t,ht⟩ from rfl,
      F.map_actualOneWallBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
        v₀ u v huv hEnd weakₙ hw rank ⟨t,ht⟩ z]
    apply withDensity_congr_ae
    filter_upwards [hV₀] with z' hz'
    exact (hLit z z' hz').symm
  apply emb.map_injective
  let μ := (volume : Measure (Fin (n+1) → ℝ)).restrict (regularLiveYFibre (I := I) (weak := weakₙ) x)
  let d₀ := fun z => ENNReal.ofReal (determinantKernel (p t u v) x.val z)
  let d := (U₀ : Set (Fin (n+1) → ℝ)).indicator d₀
  have hX₀ := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  have hmD := F.measurable_rightRegularUpperDensity_indicator G R D hNull L hb hρ hNoise
    hc hk v₀ u v huv hN ht x
  have hd (z : Fin (n+1) → ℝ) (hz : z ∈ (U₀ : Set (Fin (n+1) → ℝ))) : d z = d₀ z :=
    indicator_of_mem hz d₀
  have hP : Measure.map Subtype.val (K x) =
      (volume.restrict (U₀ : Set (Fin (n+1) → ℝ))).withDensity d := by
    rw [show K = F.actualOneWallUpperKernel G R D hNull hc hk L hb hρ hNoise u v t from rfl,
      F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise u v v₀ huv hEnd ht]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hX₀] with z hz
    exact (hd z hz).symm
  have hmW := measurable_actualPhysicalDualSpeed R hc k
  have hFin := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  have hOrder (z : Pair) (hz : z ∈ weakₙ) : Monotone z.1 :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz.2 i.castSucc i.succ rfl).trans (hz.1 i.succ))
  change Measure.map Subtype.val ((Λ₀ ∘ₖ K) x) = Measure.map Subtype.val ((Q ∘ₖ Λ₀) x)
  rw [map_regularWeightedFibre_comp_of_upperDensity R.isOpen hJ hw w hmW hFin K x d hmD
      hP (subset_insert wall I) hOrder,
    map_comp_regularWeightedFibre_of_blockDensity R.isOpen hJ hw w hmW hFin Q q hm hRows x]
  have hMult := fun (u : Fin (n+1) → ℝ) =>
    Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => (scalarScaleDensity_pos a b c hk (u i)).le)
  have hDens : (fun yz => (∏ i, w (yz.1 i)) * q (x.val,yz.1) yz.2) =ᵐ[μ.prod ν]
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) * dBlock (x.val,yz.1) yz.2)) := by
    have hProd : ∀ᵐ yz ∂μ.prod ν, yz ∈ regularLiveYFibre (I := I) (weak := weakₙ) x ×ˢ (S₀ : Set Pair) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem
        ((measurableSet_regularLiveYFibre R.isOpen hJ hw x).prod hS₀)).mpr
        ((ae_restrict_mem (measurableSet_regularLiveYFibre R.isOpen hJ hw x)).mono
          (fun y hy => hV₀.mono (fun z hz => ⟨hy,hz⟩)))
    filter_upwards [hProd] with yz hyz
    let y : S := ⟨(x.val,yz.1),hyz.1⟩
    change (∏ i, w (yz.1 i)) * q y.val yz.2 = _
    rw [prod_actualPhysicalDualSpeed hk _ y.property.2.2.2, hLit y yz.2 hyz.2, ENNReal.ofReal_mul (hMult _)]
  have hProj := F.map_snd_actualRightRegular_weightedEqualDensity G R D hNull L hb hρ hNoise hc hk
    U v₀ u v huv hN ht x.val hx x.property.1.monotone
  rw [withDensity_congr_ae hDens]
  have hμ : μ = volume.restrict (equalInitialFibre I x.val) :=
    restrict_regularLiveYFibre_equal_eq x
  change ν.withDensity (fun z => (∏ i, w (z.2 i)) * d z.1) =
    Measure.map Prod.snd ((μ.prod ν).withDensity
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) * dBlock (x.val,yz.1) yz.2)))
  rw [hμ]
  simp only [dBlock,← BlockFormula.equalDensity_eq_diffusionBlockDensity]
  rw [hProj]
  apply withDensity_congr_ae
  filter_upwards [hV₀,ae_terminalInterlacingVolume_strictUpper R.isOpen hw hOrder] with z hz hx
  rw [hd z.1 hx,prod_actualPhysicalDualSpeed hk _ hz.2.2.2, ENNReal.ofReal_mul (hMult _)]

local notation "Ψ" => liveYProjectionKernel weakₙ (insert wall I) I
local notation "YQ" => actualFellerKMKernel (n := n+1) G R.dual hNull hc hkhat
local notation "XQ" => F.actualOneWallUpperKernel (m := n+1) G R D hNull hc hk L hb hρ hNoise u v
local notation "Qall" => OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel (n := n)
  F G R D hNull hc hk L hb hρ hNoise u v

include G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
/-- The actual block projects to the typed strict dual chamber at all times. -/
theorem actualEqualRightRegularKernel_project_y (t : ℝ≥0) :
    Ψ ∘ₖ Qall t = YQ t ∘ₖ Ψ := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_zero,
      actualFellerKMKernel_zero,Kernel.comp_id,Kernel.id_comp]
  rw [OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_pos
    F G R D hNull hc hk L hb hρ hNoise u v t ht]
  apply liveYProjectionKernel_comp_eq_of_ambient_map R.isOpen
  intro z
  exact (F.map_snd_actualEqualRightRegularBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
    v₀ u v huv hN ⟨t,ht⟩ z).trans
    (actualFellerKMKernel_map G R.dual hNull hc hkhat ht (liveYProjection z)).symm

include U G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
/-- Equation (25) on each interior upper row, including time zero. -/
theorem actualEqualRightRegularWeightedKernel_intertwining
    (t : ℝ≥0) (x : Xw) (hx : ∀ i, x.val i ∈ I) :
    (Λ₀ ∘ₖ XQ t) x = (Qall t ∘ₖ Λ₀) x := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_zero,
      actualOneWallUpperKernel_zero,Kernel.comp_id,Kernel.id_comp]
  rw [OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_pos
    F G R D hNull hc hk L hb hρ hNoise u v t ht]
  exact F.actualEqualRightRegularWeightedKernel_intertwining_pos G R D hNull L hb hρ hNoise
    hc hk U v₀ u v huv hN ht x hx

include U G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
/-- Equation (26) for the actual weighted lower measure on interior upper rows. -/
theorem actualEqualRightRegularWeightedY_intertwining
    (t : ℝ≥0) (x : Xw) (hx : ∀ i, x.val i ∈ I) :
    (((Ψ ∘ₖ Λ₀) ∘ₖ XQ t) x) = ((YQ t ∘ₖ (Ψ ∘ₖ Λ₀)) x) := by
  rw [Kernel.comp_assoc,Kernel.comp_apply,
    F.actualEqualRightRegularWeightedKernel_intertwining G R D hNull L hb hρ hNoise
      hc hk U v₀ u v huv hN t x hx,
    ← Kernel.comp_apply,← Kernel.comp_assoc,
    F.actualEqualRightRegularKernel_project_y G R D hNull L hb hρ hNoise hc hk v₀ u v huv hN t,
    Kernel.comp_assoc]

include U G R D hNull L hb hρ hNoise hc hk v₀ huv hN in
/-- The actual right-regular upper transition preserves the eigenrelation
of the lower eigenfunction integrated over the weighted equal-size fibre. -/
theorem actualEqualRightRegularNormalizer_eigen
    (t : ℝ≥0) (η : ℝ≥0∞) (h : interiorStrictChamber I (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ y, ∫⁻ y', h y' ∂YQ t y = η * h y)
    (x : Xw) (hx : ∀ i, x.val i ∈ I) :
    let H := kernelNormalizer (Ψ ∘ₖ Λ₀) h
    ∫⁻ x', H x' ∂XQ t x = η * H x := by
  intro H
  let Lf := Ψ ∘ₖ Λ₀
  have hLink := F.actualEqualRightRegularWeightedY_intertwining G R D hNull L hb hρ hNoise
    hc hk U v₀ u v huv hN t x hx
  change (Lf ∘ₖ XQ t) x = (YQ t ∘ₖ Lf) x at hLink
  calc
    ∫⁻ x', H x' ∂XQ t x = ∫⁻ y, h y ∂(Lf ∘ₖ XQ t) x :=
      (Kernel.lintegral_comp Lf (XQ t) x hh).symm
    _ = ∫⁻ y, h y ∂(YQ t ∘ₖ Lf) x := by rw [hLink]
    _ = ∫⁻ y, ∫⁻ y', h y' ∂YQ t y ∂Lf x := Kernel.lintegral_comp (YQ t) Lf x hh
    _ = ∫⁻ y, η * h y ∂Lf x := lintegral_congr hEigen
    _ = η * H x := lintegral_const_mul η hh

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
