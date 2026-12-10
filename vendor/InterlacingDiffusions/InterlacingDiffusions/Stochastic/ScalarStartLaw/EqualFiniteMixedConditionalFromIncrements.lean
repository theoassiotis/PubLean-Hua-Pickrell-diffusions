module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedSemigroup
public import InterlacingDiffusions.Kernel.DelayedProductIdentification
public import InterlacingDiffusions.Kernel.RankedTerminalMeasure

/-! The finite mixed conditional transition from the positive-delay
block martingale, including random initial data. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P₀) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind A)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "mid" => (l+u)/2
local notation "mhat" => scalarScaleDensity a b mid 1
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ' : Filtration ℝ≥0 mΩ}

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "ranks" => equalFlowRankEquiv (n+1)
local notation "rank" => (fun i j => flowRankShift equalFlowRank (.inl i) (.inr j))
local notation "O" => rankedInteriorTerminal ranks I
local notation "Live" => finiteMixedEqualLiveCarrier (n+1) l u
local notation "K₊" => finiteMixedEqualAmbientBlockKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "K" => finiteMixedEqualAmbientSemigroupKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "q" => finiteMixedEqualBlockDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

private theorem finiteMixed_terminal_mem_live {w : ι → ℝ} (hw : w ∈ O) :
    w ∈ Live := by
  refine ⟨?_,?_,?_⟩
  · have he := (mem_weakChamber_iff_rankedTerminalEqual (w ∘ ranks)).mp hw.1.monotone
    simpa only [equalInterlaces,rankedTerminalPairEquiv_fst_apply,rankedTerminalPairEquiv_snd_apply,
      Function.comp_apply,Equiv.apply_symm_apply] using he
  · intro i j hij
    have hIdx : (ranks).symm (.inr i) < (ranks).symm (.inr j) := by
      simp only [Fin.lt_def,equalFlowRankEquiv_symm_val,equalFlowRank]
      exact Nat.mul_lt_mul_of_pos_left hij (by decide)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hw.1 hIdx
  · intro i
    cases i with
    | inl i => exact Ioo_subset_Icc_self (rankedInteriorTerminal_mem_coordinates ranks hw (.inl i))
    | inr i => exact Ioo_subset_Ico_self (rankedInteriorTerminal_mem_coordinates ranks hw (.inr i))

include F in
/-- The killed event law from the literal block product increments on the
original filtration. The two state-support premises concern deterministic
observations of the same surviving process. -/
theorem finiteMixed_equal_killedEventLaw_eq_bind_of_product_increments
    {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
    (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (V₀ : LifetimeScalarKernelFamily a A.dualDrift E hB ℱ hBa hind)
    (hAdd : ∀ s t, K (s+t) = K t ∘ₖ K s)
    (hMass : ∀ (r : ℝ≥0), 0 < r → ∀ w, K₊ r w univ ≤ 1)
    (hPos : ∀ (r : ℝ≥0), 0 < r → ∀ w ∈ Live, ∀ z ∈ O, 0 ≤ q r w z)
    (Z : ℝ≥0 → Ω → (ι → ℝ)) (τ : Ω → WithTop ℝ≥0)
    (hZ : StronglyAdapted ℱ' Z) (hτ : IsStoppingTime ℱ' τ)
    (hLive : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, (r : WithTop ℝ≥0) < τ ω → Z r ω ∈ Live)
    (hStrict : ∀ r : ℝ≥0, 0 < r → ∀ᵐ ω ∂P, (r : WithTop ℝ≥0) < τ ω → Z r ω ∈ O)
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀)
    (hInc : ∀ l r : ℝ, l ≤ r → Icc l r ⊆ I →
      ∀ f f' : ι → ℝ → ℝ, (∀ j, Continuous (f j)) →
      (∀ j z, z ∈ Icc l r → HasDerivAt (f j) (f' j z) z) →
      (∀ j, ContinuousOn (f' j) (Icc l r)) → (∀ j, f j l = 0) → (∀ j, f j r = 0) →
      ∀ θ : ℝ, (t : ℝ) < θ →
      let μ := Measure.pi (fun _ : ι => volume.restrict (Icc l r))
      let g (w : ι → ℝ) := ∏ j, f j (w j)
      let V (p : ℝ≥0) (ω : Ω) := if (p : WithTop ℝ≥0) < τ ω then
        Q₀ μ rank g (θ-p) (Z p ω) else 0
      (∫ ω in A₀, V t ω - V s ω ∂P) = 0) :
    let At (p : ℝ≥0) := {ω : Ω | (p : WithTop ℝ≥0) < τ ω}
    (P.restrict (A₀ ∩ At t)).map (Z t) =
      ((P.restrict (A₀ ∩ At s)).map (Z s)).bind (K (t-s)) := by
  classical
  let At (p : ℝ≥0) := {ω : Ω | (p : WithTop ℝ≥0) < τ ω}
  let ε (j : ℕ) : ℝ≥0 := 1/((j:ℝ≥0)+1)
  let δ : ℝ≥0 := t-s
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ : 0 < δ := tsub_pos_of_lt hst
  have hAt (p : ℝ≥0) : MeasurableSet (At p) := ℱ'.le p _ (hτ.measurableSet_gt p)
  have hZ' (p : ℝ≥0) : Measurable (Z p) := ((hZ p).mono (ℱ'.le p)).measurable
  have hO : IsOpen O := isOpen_rankedInteriorTerminal ranks R.isOpen
  have hKPos {r : ℝ≥0} (hr : 0 < r) : K r = K₊ r := by
    simp only [finiteMixedEqualAmbientSemigroupKernel,ite_eq_right hr.ne']
  have hMass' (r : ℝ≥0) (w : ι → ℝ) : K r w univ ≤ 1 := by
    rcases eq_zero_or_pos r with rfl | hr
    · simp [finiteMixedEqualAmbientSemigroupKernel,Kernel.id_apply]
    · rw [hKPos hr]
      exact hMass r hr w
  let _ (r : ℝ≥0) : IsFiniteKernel (K r) := ⟨⟨1,ENNReal.one_lt_top,hMass' r⟩⟩
  have hRow (w : ι → ℝ) : K δ w Oᶜ = 0 := by
    rw [hKPos hδ]
    unfold finiteMixedEqualAmbientBlockKernel
    rw [densityKernel_apply _ (measurable_finiteMixedEqualAmbientDensity X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ δ hδ),
      withDensity_apply _ hO.measurableSet.compl,Measure.restrict_restrict hO.measurableSet.compl,
      compl_inter_self,Measure.restrict_empty,lintegral_zero_measure]
  have hObs : ∀ᵐ ω ∂P.restrict (A₀ ∩ At t), Z t ω ∈ O := by
    apply (ae_restrict_iff' ((ℱ'.le s _ hA₀).inter (hAt t))).mpr
    filter_upwards [hStrict t (bot_le.trans_lt hst)] with ω hω h
    exact hω h.2
  apply measure_map_restrict_bind_of_delayed_product_increments P A₀ (At s) (At t)
    (hAt s) (hAt t) (Z s) (Z t) (hZ' s) (hZ' t) K hAdd δ ε hMass' hO hObs hRow
  intro lo hi hlt hBox f hf hfSupp
  obtain ⟨hOrder,l,r,hlr,hJ,hLr⟩ := rankedInteriorTerminal_box_geometry ranks
    R.isOpen R.ordConnected (fun i => (hlt i).le) hBox
  let f' (i : ι) := deriv (f i)
  let g (w : ι → ℝ) := ∏ i, f i (w i)
  let ν := Measure.pi (fun _ : ι => volume.restrict (Icc l r))
  have hf₁ (i : ι) := (hf i).continuous
  have hfD (i : ι) (z : ℝ) (_ : z ∈ Icc l r) : HasDerivAt (f i) (f' i z) z :=
    ((hf i).differentiable (by norm_num) z).hasDerivAt
  have hfC (i : ι) := (hf i).continuous_deriv (by norm_num)
  have hVan (i : ι) (z : ℝ) (hz : z ∉ Icc (lo i) (hi i)) : f i z = 0 ∧ f' i z = 0 := by
    constructor
    · by_contra h
      exact hz (hfSupp i (subset_tsupport _ h))
    · by_contra h
      exact hz (hfSupp i (tsupport_deriv_subset (subset_tsupport _ h)))
  have hZero (w : ι → ℝ) (hw : w ∉ Icc lo hi) : g w = 0 := by
    obtain ⟨i,hi'⟩ : ∃ i, w i ∉ Icc (lo i) (hi i) := by
      by_contra! h
      exact hw ⟨fun i => (h i).1,fun i => (h i).2⟩
    exact Finset.prod_eq_zero (f := fun j => f j (w j)) (Finset.mem_univ i) (hVan i _ hi').1
  have hBox' : Icc lo hi ⊆ univ.pi (fun _ : ι => Icc l r) := fun _ hw =>
    mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (hLr i ⟨hw.1 i,hw.2 i⟩)
  have hRead {p : ℝ≥0} (hp : 0 < p) {w : ι → ℝ} (hw : w ∈ Live) :
      (∫ z, g z ∂K p w) = Q₀ ν rank g p w := by
    rw [hKPos hp]
    exact finiteMixedEqualAmbientBlockKernel_integral_product X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ hp hw (hPos p hp w hw) hBox hBox' g hZero
  refine ⟨?_,fun j => ?_⟩
  · intro w hw
    let z (i : ι) : I := ⟨w i,rankedInteriorTerminal_mem_coordinates ranks hw i⟩
    have h := F.tendsto_finiteMixedEqualProductBlockTest_initial
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ U V₀ hε₀ hε z
      (fun _ => z) (fun _ => tendsto_const_nhds) hw.1.monotone hlr hJ
      f f' hf₁ hfD hfC lo hi hLr hOrder hVan
    exact h.congr' (Eventually.of_forall fun j => (hRead (hε j) (finiteMixed_terminal_mem_live hw)).symm)
  · let θ : ℝ := (t:ℝ) + ε j
    have hθ : (t : ℝ) < θ := lt_add_of_pos_right _ (NNReal.coe_pos.mpr (hε j))
    have hL (i : ι) : f i l = 0 := (hVan i l (fun h => (lt_irrefl l) (hLr i h).1)).1
    have hR (i : ι) : f i r = 0 := (hVan i r (fun h => (lt_irrefl r) (hLr i h).2)).1
    have h := hInc l r hlr hJ f f' hf₁ hfD (fun i => (hfC i).continuousOn) hL hR θ hθ
    have hSdelay : (↑(δ+ε j) : ℝ) = θ - (s : ℝ) := by
      rw [NNReal.coe_add,NNReal.coe_sub hst.le]
      dsimp [θ]
      ring
    have hTdelay : (↑(ε j) : ℝ) = θ - (t : ℝ) := by dsimp [θ]; ring
    refine (integral_congr_ae ?_).trans h
    filter_upwards [ae_restrict_of_ae (hLive s),ae_restrict_of_ae (hLive t)] with ω hs ht
    show (At t).indicator (fun ω => ∫ z, g z ∂K (ε j) (Z t ω)) ω -
      (At s).indicator (fun ω => ∫ z, g z ∂K (δ+ε j) (Z s ω)) ω =
      (if (t : WithTop ℝ≥0) < τ ω then Q₀ ν rank g (θ-t) (Z t ω) else 0) -
      (if (s : WithTop ℝ≥0) < τ ω then Q₀ ν rank g (θ-s) (Z s ω) else 0)
    rw [Set.indicator_apply,Set.indicator_apply]
    change (if (t : WithTop ℝ≥0) < τ ω then (∫ z, g z ∂K (ε j) (Z t ω)) else 0) -
      (if (s : WithTop ℝ≥0) < τ ω then (∫ z, g z ∂K (δ+ε j) (Z s ω)) else 0) = _
    apply congrArg₂ (· - ·)
    · split_ifs with ha
      · rw [hRead (hε j) (ht ha),hTdelay]
      · rfl
    · split_ifs with ha
      · rw [hRead (add_pos hδ (hε j)) (hs ha),hSdelay]
      · rfl

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
