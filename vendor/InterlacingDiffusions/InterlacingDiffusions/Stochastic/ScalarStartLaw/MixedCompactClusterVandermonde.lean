module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiClusterVandermonde
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallInterior
public import InterlacingDiffusions.Stochastic.ScalarOneWallLifetime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LampertiEntranceReciprocalGap
public import InterlacingDiffusions.Stochastic.ReflectedScalarUnitEquation
public import InterlacingDiffusions.Analysis.DiffusionCoefficientApproximation

/-! Interior localization of the actual mixed scalar paths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {isLower : Bool} {l u x : ℝ}

/-- Retain the actual mixed compact path on an interior subchart.
The bounded continuation of its noise agrees through the original
chart exit, preserving the scalar equation there. -/
theorem CompactScalarOneWallSolution.exists_stoppedPrefixSDE_on_interior
    (S : CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x))
    {r s : ℝ} (hr : l ≤ r) (hs : s ≤ u) (hrx : r < x) (hxs : x < s)
    (hσ : ContinuousOn σ (Icc r s)) {T : ℝ≥0} (hT : 0 < T) :
    ∃ Q : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b r s x T,
      (∃ D : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, ‖Q.noise t ω‖ ≤ (D : ℝ)) ∧
      Q.path = fun t ω => S.path ω t := by
  let X (t : ℝ≥0) (ω : Ω) := S.path ω t
  let ρ := scalarInteriorExit X r s T
  have hrs := (hrx.trans hxs).le
  obtain ⟨U,hU⟩ := S.exists_unreflected_interior_prefix hr hs T
  let σe := Analysis.retractCoefficient σ r s hrs
  have hσe : Continuous σe := (Analysis.retractCoefficient_uniformContinuous hrs hσ).continuous
  obtain ⟨m,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  let D : ℝ≥0 := ⟨max m 0,le_max_right _ _⟩
  let K (t : ℝ≥0) (ω : Ω) := σe (X t ω)
  have hKa : StronglyAdapted ℱ K := fun t => hσe.comp_stronglyMeasurable (S.adapted t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    Eventually.of_forall fun ω => hσe.comp (S.path ω).continuous
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (D : ℝ) := Eventually.of_forall fun ω t =>
    Analysis.retractCoefficient_bounded hrs D
      (fun z hz => (hm z hz).trans (le_max_left _ _)) _
  have hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, K t ω = σ (X t ω) := by
    apply Eventually.of_forall
    intro ω t ht
    exact Analysis.retractCoefficient_eq hrs
      (scalarInteriorExit_bounds X r s T ω (S.path ω).continuous hT
        (by change r < S.path ω 0; rw [S.initial]; exact hrx)
        (by change S.path ω 0 < s; rw [S.initial]; exact hxs) ht)
  obtain ⟨J,hJa,hJM,hJc,hJL,hJI⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind K hKa hKc D hKb
  have hLocal := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind U.noise U.noise_adapted
    U.noise_continuous K hKa hKc D hKb J hJc hJI
  have hEq : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, X t ω = x +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), U.drift r.toNNReal ω) + J t ω := by
    filter_upwards [hLocal,hK,U.noise_prefix,U.integral_equation] with ω hl hk hn he t ht
    have hJK := hl t (fun w hw => (hn w (hw.trans ht)).trans (by rw [hU,hk w (hw.trans ht)])) t le_rfl
    have heq := he t ht
    rw [hU,hJK] at heq
    change X t ω - X 0 ω - (∫ r in Ioc (0 : ℝ) (t : ℝ), U.drift r.toNNReal ω) = J t ω at heq
    rw [show X 0 ω = x from S.initial ω] at heq
    linarith only [heq]
  refine ⟨{
    path := X
    noise := K
    drift := U.drift
    integral := J
    adapted := S.adapted
    continuous_path := fun ω => (S.path ω).continuous
    initial := S.initial
    noise_adapted := hKa
    noise_continuous := hKc
    drift_adapted := U.drift_adapted
    drift_continuous := U.drift_continuous
    noise_prefix := hK
    drift_prefix := by simpa only [hU] using U.drift_prefix
    integral_adapted := hJa
    integral_martingale := hJM
    integral_continuous := hJc
    integral_memLp := hJL
    integral_terminal := hJI
    equation := hEq
  },⟨D,hKb⟩,rfl⟩

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A surviving cluster of the original left-reflected scalar lifetime
paths satisfies the compact Lamperti Vandermonde moment bound. The
chart extension and its exponent are independent of the strict start. -/
theorem leftWallLifetime_cluster_killed_lampertiVandermonde
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {l u : ℝ}
    {E : Fin (n+1) → ScalarOneWallExhaustion (Ioo l u) true l}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) {c r s : ℝ}
    (hc : c ∈ Ioo l u) (hseg : Icc r s ⊆ Ioo l u)
    {β : ℝ → ℝ} {C M : ℝ≥0} (hβ : LipschitzWith C β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc r s, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : interiorStrictChamber (Ioo r s) (n+1))
    (F : ∀ i, ScalarOneWallFamily P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2*a z)) b (E i) (fun _ => x.val i))
    {T : ℝ≥0} (hT : 0 < T) :
    let φ := scalarLampertiPrimitive a c
    let X (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F i).path t ω
    (∫⁻ ω, {ω | ∀ t ≤ T, X t ω ∈ interiorStrictChamber (Ioo r s) (n+1)}.indicator
      (fun ω => ENNReal.ofReal (vandermonde (fun i => φ (X T ω i)))) ω ∂P) ≤
      ENNReal.ofReal (Real.exp ((clusterPairCount (n+1) : ℝ)*C*(T : ℝ))) *
        ENNReal.ofReal (vandermonde (fun i => φ (x.val i))) := by
  intro φ X
  let Tcap := T+1
  have hTC : T < Tcap := lt_add_of_pos_right T zero_lt_one
  have hrs := ((x.property.2 0).1.trans (x.property.2 0).2).le
  have hr := hseg ⟨le_rfl,hrs⟩
  have hs := hseg ⟨hrs,le_rfl⟩
  have hCover (i : Fin (n+1)) := (E i).covers s hs
  choose j₀ hj₀ using hCover
  obtain ⟨j₁,hj₁⟩ := scalarInteriorHorizon_covers Tcap
  let j (i : Fin (n+1)) := max (j₀ i) j₁
  have hCut (i : Fin (n+1)) : s < (E i).cutoff (j i) :=
    (hj₀ i).trans_le ((E i).ordered (j₀ i) (j i) (le_max_left _ _))
  have hH (i : Fin (n+1)) : Tcap < scalarInteriorHorizon (j i) :=
    hj₁.trans_le (scalarInteriorHorizon_monotone (le_max_right _ _))
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc r s) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (R.diffusion.continuousOn.mono hseg))
  have hS (i : Fin (n+1)) := ((F i).compact (j i)).exists_stoppedPrefixSDE_on_interior
    (show (E i).lower (j i) ≤ r from hr.1.le) (show s ≤ (E i).upper (j i) from (hCut i).le)
    (x.property.2 i).1 (x.property.2 i).2 hσ (hT.trans hTC)
  choose S hD hPath using hS
  choose d hd using hD
  let D : ℝ≥0 := ∑ i, d i
  have hNoise (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise t ω‖ ≤ (D : ℝ) :=
    (hd i).mono fun _ h t => (h t).trans (by
      exact_mod_cast Finset.single_le_sum (fun k _ => show 0 ≤ d k from bot_le) (Finset.mem_univ i))
  have hBound := compactLamperti_cluster_killed_vandermonde hB ℱ hBa hind hcross hjoint
    hNull R hc hseg hβ hM hβeq x hT hTC S D hNoise
  refine le_trans (lintegral_mono_ae ?_) hBound
  filter_upwards [ae_all_iff.mpr fun i => (F i).path_push_prefix] with ω he
  let Y (t : ℝ≥0) (v : Ω) (i : Fin (n+1)) := (S i).path t v
  let A : Set Ω := {v | ∀ t ≤ T, X t v ∈ interiorStrictChamber (Ioo r s) (n+1)}
  let A' : Set Ω := {v | ∀ t ≤ T, Y t v ∈ interiorStrictChamber (Ioo r s) (n+1)}
  change A.indicator (fun v => ENNReal.ofReal (vandermonde (fun i => φ (X T v i)))) ω ≤
    A'.indicator (fun v => ENNReal.ofReal (vandermonde (fun i => φ (Y T v i)))) ω
  by_cases hStay : ω ∈ A
  · have hStage (i : Fin (n+1)) : T < (F i).clock (j i) ω := by
      by_contra! ht
      let Z (t : ℝ≥0) (v : Ω) := ((F i).compact (j i)).path v t
      let q := halfLineSensor false ((E i).cutoff (j i)) Z
      have hClock : (F i).clock (j i) ω = boundedClosedExitTime q (scalarInteriorHorizon (j i)) ω :=
        congrFun (scalarOneWallClock_eq_closedExit (E i) (j i) Z) ω
      have hTouch := boundedClosedExitTime_touch q (scalarInteriorHorizon (j i)) ω
        (halfLineSensor_continuous false ((E i).cutoff (j i)) Z ω (((F i).compact (j i)).path ω).continuous)
        (by rw [← hClock]; exact ht.trans_lt (hTC.trans (hH i)))
      rw [← hClock] at hTouch
      change (E i).cutoff (j i) - Z ((F i).clock (j i) ω) ω ≤ 0 at hTouch
      have him := ((hStay ((F i).clock (j i) ω) ht).2 i).2
      change (F i).path ((F i).clock (j i) ω) ω < s at him
      rw [(he i (j i) _ le_rfl).1] at him
      exact (not_le_of_gt (him.trans (hCut i))) (sub_nonpos.mp hTouch)
    have hRead (t : ℝ≥0) (ht : t ≤ T) : Y t ω = X t ω := by
      funext i
      change (S i).path t ω = (F i).path t ω
      rw [hPath i,(he i (j i) t (ht.trans (hStage i).le)).1]
    have hStay' : ω ∈ A' := fun t ht => hRead t ht ▸ hStay t ht
    rw [indicator_of_mem hStay,indicator_of_mem hStay',hRead T le_rfl]
  · rw [indicator_of_notMem hStay]
    exact bot_le

end InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- On a fixed compact physical chart both Vandermonde comparisons
have deterministic constants, even at arbitrarily small gaps. -/
theorem exists_lamperti_cluster_vandermonde_comparison
    {a b : ℝ → ℝ} {I : Set ℝ} {c r s : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hrs : r ≤ s) (hseg : Icc r s ⊆ I) :
    ∃ A B : ℝ≥0, ∀ z : Fin n → ℝ, Monotone z → (∀ i, z i ∈ Icc r s) →
      vandermonde z ≤ (A : ℝ)*vandermonde (fun i => scalarLampertiPrimitive a c (z i)) ∧
      vandermonde (fun i => scalarLampertiPrimitive a c (z i)) ≤ (B : ℝ)*vandermonde z := by
  let φ := scalarLampertiPrimitive a c
  obtain ⟨m,hm,hmSlope⟩ := R.exists_lampertiSlope_lower_bound hrs hseg
  obtain ⟨B,hB⟩ := exists_lipschitzOnWith_lampertiPrimitive_Icc R hc hseg
  let A : ℝ≥0 := ⟨m⁻¹,inv_nonneg.mpr hm.le⟩
  refine ⟨A ^ clusterPairCount n,B ^ clusterPairCount n,?_⟩
  intro z hMono hBox
  have hφ := R.lampertiPrimitive_strictMonoOn hc
  have hφMono : Monotone (fun i => φ (z i)) := fun i j hij =>
    hφ.monotoneOn (hseg (hBox i)) (hseg (hBox j)) (hMono hij)
  constructor
  · have hh (i j : Fin n) (hij : i < j) : z j-z i ≤ m⁻¹*(φ (z j)-φ (z i)) := by
      rcases (hMono hij.le).eq_or_lt with he | hlt
      · simp [he]
      have hSub : Icc (z i) (z j) ⊆ Icc r s := Icc_subset_Icc (hBox i).1 (hBox j).2
      obtain ⟨w,hw,hDer⟩ := exists_hasDerivAt_eq_slope φ (scalarLampertiSlope a) hlt
        ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono (hSub.trans hseg))
        (fun x hx => R.hasDerivAt_lampertiPrimitive hc (hseg (hSub (Ioo_subset_Icc_self hx))))
      have hGap : m*(z j-z i) ≤ φ (z j)-φ (z i) :=
        (mul_le_mul_of_nonneg_right (hmSlope _ (hSub (Ioo_subset_Icc_self hw)))
          (sub_nonneg.mpr hlt.le)).trans_eq ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hDer)
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hGap)
    simpa only [NNReal.coe_pow] using clusterVandermonde_le_of_pair_gaps (fun i => φ (z i)) z hMono (A : ℝ) hh
  · have hh (i j : Fin n) (hij : i < j) :
        φ (z j)-φ (z i) ≤ (B : ℝ)*(z j-z i) := by
      have hd := hB.dist_le_mul _ (hBox j) _ (hBox i)
      simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hMono hij.le)),
        abs_of_nonneg (sub_nonneg.mpr (hφMono hij.le)),φ] using hd
    simpa only [NNReal.coe_pow] using clusterVandermonde_le_of_pair_gaps z (fun i => φ (z i)) hφMono (B : ℝ) hh

end InterlacingDiffusions.Stochastic.ScalarStartLaw


namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The original compact survivor weight is bounded in physical
coordinates by constants that are uniform over all strict starts. -/
theorem exists_leftWallLifetime_cluster_killed_vandermonde
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) {c r s : ℝ}
    (hc : c ∈ Ioo l u) (hseg : Icc r s ⊆ Ioo l u)
    (hrs : r ≤ s)
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b (Ioo l u))
    (hd : LipschitzOnWith Cd (fun z => deriv a z-b z) (Ioo l u)) :
    ∃ A D : ℝ≥0, ∀ {E : Fin (n+1) → ScalarOneWallExhaustion (Ioo l u) true l}
      (x : interiorStrictChamber (Ioo r s) (n+1))
      (F : ∀ i, ScalarOneWallFamily P (B i) (hB i) ℱ (hBa i) (hind i)
        (fun z => Real.sqrt (2*a z)) b (E i) (fun _ => x.val i)) (T : ℝ≥0), 0 < T →
      let X (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (F i).path t ω
      (∫⁻ ω, {ω | ∀ t ≤ T, X t ω ∈ interiorStrictChamber (Ioo r s) (n+1)}.indicator
        (fun ω => ENNReal.ofReal (vandermonde (X T ω))) ω ∂P) ≤
        (A : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((D : ℝ)*(T : ℝ))) *
          ENNReal.ofReal (vandermonde x.val) := by
  obtain ⟨β,C,M,hβ,hM,hβeq⟩ := R.exists_bounded_lipschitz_lamperti_drift hb hd hc hrs hseg
  obtain ⟨A,D,hCompare⟩ := exists_lamperti_cluster_vandermonde_comparison (n := n+1) R hc hrs hseg
  let F₀ : ℝ≥0 := A*D
  let C₀ : ℝ≥0 := (clusterPairCount (n+1) : ℝ≥0)*C
  refine ⟨F₀,C₀,?_⟩
  intro E x F T hT X
  let φ := scalarLampertiPrimitive a c
  let S : Set Ω := {ω | ∀ t ≤ T, X t ω ∈ interiorStrictChamber (Ioo r s) (n+1)}
  let W (ω : Ω) : ℝ≥0∞ := S.indicator
    (fun v => ENNReal.ofReal (vandermonde (fun i => φ (X T v i)))) ω
  have hBound := leftWallLifetime_cluster_killed_lampertiVandermonde hB ℱ hBa hind hcross hjoint
    hNull R hc hseg hβ hM hβeq x F hT
  have hInit : ENNReal.ofReal (vandermonde (fun i => φ (x.val i))) ≤
      (D : ℝ≥0∞) * ENNReal.ofReal (vandermonde x.val) := by
    have hh := (hCompare x.val x.property.1.monotone (fun i => Ioo_subset_Icc_self (x.property.2 i))).2
    simpa only [ENNReal.ofReal_mul D.coe_nonneg,ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hh
  have hE : ((C₀ : ℝ)*(T : ℝ)) = (clusterPairCount (n+1) : ℝ)*C*(T : ℝ) := by simp [C₀]
  calc
    _ ≤ ∫⁻ ω, (A : ℝ≥0∞)*W ω ∂P := by
      apply lintegral_mono
      intro ω
      change S.indicator (fun v => ENNReal.ofReal (vandermonde (X T v))) ω ≤ (A : ℝ≥0∞)*W ω
      by_cases hω : ω ∈ S
      · rw [show W ω = ENNReal.ofReal (vandermonde (fun i => φ (X T ω i))) from indicator_of_mem hω _]
        rw [indicator_of_mem hω]
        have ht := hω T le_rfl
        have hh := (hCompare (X T ω) ht.1.monotone (fun i => Ioo_subset_Icc_self (ht.2 i))).1
        simpa only [ENNReal.ofReal_mul A.coe_nonneg,ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hh
      · rw [indicator_of_notMem hω]
        exact bot_le
    _ = (A : ℝ≥0∞)*(∫⁻ ω, W ω ∂P) := lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ (A : ℝ≥0∞)*ENNReal.ofReal (Real.exp ((C₀ : ℝ)*(T : ℝ))) *
        ((D : ℝ≥0∞)*ENNReal.ofReal (vandermonde x.val)) := by
      rw [hE,mul_assoc]
      gcongr
      exact hBound.trans (by gcongr)
    _ = _ := by simp only [F₀,ENNReal.coe_mul]; ring

end InterlacingDiffusions.Stochastic.ScalarStartLaw
