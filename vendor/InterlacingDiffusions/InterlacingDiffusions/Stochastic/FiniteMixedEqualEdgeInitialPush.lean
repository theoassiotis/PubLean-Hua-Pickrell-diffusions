module

public import InterlacingDiffusions.Stochastic.FiniteMixedEqualCanonicalLaw
public import InterlacingDiffusions.Stochastic.TwoRegularCanonicalNetPushBound
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit
public import InterlacingDiffusions.Reflection.Stopped

/-! The detached first lower point and the regular right endpoint
keep one push at each edge constant near the mixed coincidence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Reflection (initialContactTime initialContactTime_pos
  initialContactTime_antitone initialContactTime_tendsto)

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open ContinuousPathHorizon

variable {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}
local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "Inc" => Row × Row × Row
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+2))
local notation "Tail" => C(PositiveTime,V)
local notation "Path" => C(ℝ≥0,V)
local notation "wall" => InterlacingWallIndices.equal (n+2)
local notation "δ" => initialContactTime
local notation "d" j => (⟨δ j,initialContactTime_pos j⟩ : PositiveTime)

local instance finiteMixedPushContinuousSub (m : ℕ) :
    ContinuousSub ((Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) where
  continuous_sub := by
    let R := Fin m → ℝ
    let F := R × R × R
    change Continuous (fun p : F × F =>
      (fun i => p.1.1 i-p.2.1 i,fun i => p.1.2.1 i-p.2.2.1 i,fun i => p.1.2.2 i-p.2.2.2 i))
    have h₁ : Continuous fun p : F × F => fun i => p.1.1 i-p.2.1 i :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst.fst).sub
        ((continuous_apply i).comp continuous_snd.fst)
    have h₂ : Continuous fun p : F × F => fun i => p.1.2.1 i-p.2.2.1 i :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst.snd.fst).sub
        ((continuous_apply i).comp continuous_snd.snd.fst)
    have h₃ : Continuous fun p : F × F => fun i => p.1.2.2 i-p.2.2.2 i :=
      continuous_pi fun i => ((continuous_apply i).comp continuous_fst.snd.snd).sub
        ((continuous_apply i).comp continuous_snd.snd.snd)
    exact h₁.prodMk (h₂.prodMk h₃)

private theorem centered_regulator_eq_zero_of_no_contact
    (read : C(V,ℝ)) (p : Path) (hMono : Monotone (fun t => read (p t)))
    (hZero : read (p 0) = 0) {contact : ℝ≥0 → Prop}
    (hContact : ∀ᵐ t ∂(canonicalPathRegulator read p).measure, contact t)
    (T : ℝ≥0) (hApart : ∀ t ≤ T, ¬ contact t) :
    read (p T) = 0 := by
  let K := canonicalPathRegulator read p
  have hEq : ∀ t, K t = read (p t) := congrFun (canonicalPathRegulator_eq hMono)
  have hNull : ∀ᵐ _ ∂K.measure.restrict (Iic T), False := by
    filter_upwards [ae_restrict_of_ae hContact,ae_restrict_mem measurableSet_Iic] with t hc ht
    exact hApart t ht hc
  have hh := ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hNull)
  have h0 : ENNReal.ofReal (K T-K 0) = 0 := by
    rw [← Reflection.stieltjes_measure_Iic_nnreal,← Measure.restrict_apply_univ,hh]
    simp
  have hLe : read (p T) ≤ 0 := by
    simpa only [hEq,hZero,sub_zero] using (ENNReal.ofReal_eq_zero.mp h0)
  exact le_antisymm hLe (hZero ▸ hMono zero_le)

/-- The two genuine push levels along the shrinking restart sequence
are antitone and their net increments have a uniform finite moment. -/
theorem finiteMixedEqual_initial_push_antitone_and_net_moment
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u)
    (N : Measure Tail) [IsProbabilityMeasure N]
    (hRest : ∀ j,
      let Q := N.map (restrictCentered (E := Pair) (G := Inc) (d j))
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) (d j)).aemeasurable).2 inferInstance
      HasCanonicalTwoRegularReflectedSDER Q a b l u wall)
    (i : Fin (n+2)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      (∀ᵐ p ∂N, Antitone (fun j => (p (d j)).2.1 i)) ∧
      (∀ᵐ p ∂N, Antitone (fun j => (p (d j)).2.2.1 i)) ∧
      ∀ j k, j ≤ k →
      (∫⁻ p, ENNReal.ofReal |((p (d j)).2.1 i-(p (d k)).2.1 i)-
        ((p (d j)).2.2.1 i-(p (d k)).2.2.1 i)| ∂N) ≤ C := by
  have ha : ContinuousOn a (Icc l u) :=
    (E.regular.diffusion.continuousOn.mono (subset_univ _)).congr (fun _ hx => (E.diffusion_eq hx).symm)
  have hb : ContinuousOn b (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun _ hx => (E.drift_eq hx).symm)
  have hσ : ContinuousOn (fun r => Real.sqrt (2*a r)) (Icc l u) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul ha)
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hb
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hσ
  let K := ENNReal.ofReal (u-l+D.toNNReal+C.toNNReal)
  have hRead (j k : ℕ) (hjk : j ≤ k) (p : Tail) :
      restrictCentered (d k) p (δ j-δ k) = ((p (d j)).1,(p (d j)).2-(p (d k)).2) := by
    have h1 : (⟨δ k+(δ j-δ k),(initialContactTime_pos k).trans_le le_self_add⟩ : PositiveTime)
        = d j := Subtype.ext (add_tsub_cancel_of_le (initialContactTime_antitone hjk))
    simp only [restrictCentered,recenter_apply,restrict_apply,h1,add_zero]
  have hMono (k : ℕ) : ∀ᵐ p ∂N,
      Monotone (fun t => (restrictCentered (d k) p t).2.1 i) ∧
      Monotone (fun t => (restrictCentered (d k) p t).2.2.1 i) := by
    let Q := N.map (restrictCentered (E := Pair) (G := Inc) (d k))
    let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictCentered (E := Pair) (G := Inc) (d k)).aemeasurable).2 inferInstance
    obtain ⟨_,_,_,_,_,_,hL,hU⟩ := hRest k i
    have hBoth : ∀ᵐ q : Path ∂Q,
        Monotone (fun t => (q t).2.1 i) ∧ Monotone (fun t => (q t).2.2.1 i) := by
      filter_upwards [hL,hU] with q hl hu
      exact ⟨hl.1,hu.1⟩
    exact ae_of_ae_map (measurable_restrictCentered (d k)).aemeasurable hBoth
  refine ⟨K,ENNReal.ofReal_ne_top.lt_top,?_,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hMono] with p hp j k hjk
    have he := (hp k).1 (show 0 ≤ δ j-δ k from zero_le)
    change ((restrictCentered (d k) p) 0).2.1 i ≤ ((restrictCentered (d k) p) (δ j-δ k)).2.1 i at he
    have hZero := hRead k k le_rfl p
    rw [tsub_self] at hZero
    rw [hRead j k hjk p,hZero] at he
    change (p (d k)).2.1 i-(p (d k)).2.1 i ≤ (p (d j)).2.1 i-(p (d k)).2.1 i at he
    linarith
  · filter_upwards [ae_all_iff.mpr hMono] with p hp j k hjk
    have he := (hp k).2 (show 0 ≤ δ j-δ k from zero_le)
    change ((restrictCentered (d k) p) 0).2.2.1 i ≤ ((restrictCentered (d k) p) (δ j-δ k)).2.2.1 i at he
    have hZero := hRead k k le_rfl p
    rw [tsub_self] at hZero
    rw [hRead j k hjk p,hZero] at he
    change (p (d k)).2.2.1 i-(p (d k)).2.2.1 i ≤ (p (d j)).2.2.1 i-(p (d k)).2.2.1 i at he
    linarith
  · intro j k hjk
    let Q := N.map (restrictCentered (E := Pair) (G := Inc) (d k))
    let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictCentered (E := Pair) (G := Inc) (d k)).aemeasurable).2 inferInstance
    let T := δ j-δ k
    have hT : T ≤ 1 := by
      have hδ : δ j ≤ δ 0 := initialContactTime_antitone (Nat.zero_le j)
      exact tsub_le_self.trans (hδ.trans_eq (by norm_num [initialContactTime]))
    have h := lintegral_twoRegularCanonical_netPush_le hlu.le wall Q (hRest k) D.toNNReal C.toNNReal
      (fun x hx => (hD x hx).trans (Real.le_coe_toNNReal _))
      (fun x hx => (hC x hx).trans (Real.le_coe_toNNReal _)) i hT
    let Pay (p : Path) := ENNReal.ofReal |(p T).2.1 i-(p T).2.2.1 i|
    have hPay : Measurable Pay := by fun_prop
    change (∫⁻ p, Pay p ∂N.map (restrictCentered (E := Pair) (G := Inc) (d k))) ≤ _ at h
    rw [lintegral_map hPay (measurable_restrictCentered (d k))] at h
    refine le_trans (le_of_eq ?_) h
    apply lintegral_congr
    intro p
    unfold Pay
    rw [hRead j k hjk p]
    rfl


private theorem eventually_centered_push_constant_of_no_contact
    (N : Measure Tail) (read : C(V,ℝ)) (readA : Inc → ℝ) {contact : Pair → Prop}
    (hSub : ∀ x y : Inc, readA (x-y) = readA x-readA y)
    (hReadA : ∀ v : V, read v = readA v.2)
    (hRest : ∀ j, ∀ᵐ p ∂N,
      let q := restrictCentered (E := Pair) (G := Inc) (d j) p
      Monotone (fun t => read (q t)) ∧ read (q 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator read q).measure, contact (q t).1)
    (hApart : ∀ᵐ p ∂N, ∀ᶠ t in zeroGerm, ¬contact (p t).1) :
    ∀ᵐ p ∂N, ∃ j, ∀ k ≥ j, read (p (d k)) = read (p (d j)) := by
  filter_upwards [ae_all_iff.mpr hRest,hApart] with p hp hAp
  obtain ⟨U,hU,hs⟩ := hAp
  obtain ⟨v,hv,hsub⟩ := NNReal.nhds_zero_basis.mem_iff.mp hU
  obtain ⟨j,hj⟩ := ((initialContactTime_tendsto.eventually (Iio_mem_nhds hv)).exists)
  refine ⟨j,?_⟩
  intro k hjk
  let q := restrictCentered (E := Pair) (G := Inc) (d k) p
  let T := δ j-δ k
  have hK : δ k ≤ δ j := initialContactTime_antitone hjk
  have hEq : δ k+T = δ j := add_tsub_cancel_of_le hK
  have hGone : read (q T) = 0 := by
    refine centered_regulator_eq_zero_of_no_contact read q (hp k).1 (hp k).2.1 (hp k).2.2 T ?_
    intro t ht
    apply hs
    apply hsub
    exact (add_le_add (le_refl (δ k)) ht).trans_lt (hEq.symm ▸ hj)
  have he : (⟨δ k+T,(initialContactTime_pos k).trans_le le_self_add⟩ : PositiveTime)
      = d j := Subtype.ext hEq
  have hValue : read (q T) = readA ((p (d j)).2-(p (d k)).2) := by
    simp only [q,restrictCentered,recenter_apply,restrict_apply,he,add_zero,hReadA]
  rw [hValue,hSub,sub_eq_zero] at hGone
  simpa only [hReadA] using hGone.symm

/-- The lower push at the first upper coordinate and the right endpoint
push at the last upper coordinate are constant far enough down the
shrinking sequence. The first lower point may be random. -/
theorem ae_finiteMixedEqual_edge_initial_push_eventually_constant
    {x₀ : ℝ} (hx₀ : x₀ < u)
    (N : Measure Tail) [IsProbabilityMeasure N]
    (X : Tail → Pair)
    (hShape : ∀ᵐ p ∂N, (X p).1 = (fun _ => x₀) ∧ (X p).2 0 < x₀)
    (hLimit : ∀ᵐ p ∂N, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (X p)))
    (hRest : ∀ j,
      let Q := N.map (restrictCentered (E := Pair) (G := Inc) (d j))
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) (d j)).aemeasurable).2 inferInstance
      HasCanonicalTwoRegularReflectedSDER Q a b l u wall) :
    (∀ᵐ p ∂N, ∃ j, ∀ k ≥ j, (p (d k)).2.1 0 = (p (d j)).2.1 0) ∧
    (∀ᵐ p ∂N, ∃ j, ∀ k ≥ j, (p (d k)).2.2.1 (Fin.last (n+1)) =
      (p (d j)).2.2.1 (Fin.last (n+1))) := by
  let i := Fin.last (n+1)
  let L : C(V,ℝ) := ⟨fun z => z.2.1 (0 : Fin (n+2)),
    (continuous_apply 0).comp canonicalReflectedLowerPush.continuous⟩
  let U : C(V,ℝ) := ⟨fun z => z.2.2.1 i,
    (continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
  let cL (z : Pair) := z.1 0 = z.2 0
  let cU (z : Pair) := z.1 i = u
  have hL (j : ℕ) : ∀ᵐ p ∂N,
      let q := restrictCentered (E := Pair) (G := Inc) (d j) p
      Monotone (fun t => L (q t)) ∧ L (q 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator L q).measure, cL (q t).1 := by
    let Q := N.map (restrictCentered (E := Pair) (G := Inc) (d j))
    let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictCentered (E := Pair) (G := Inc) (d j)).aemeasurable).2 inferInstance
    obtain ⟨_,_,_,_,_,_,hL,_⟩ := hRest j 0
    have hLc : ∀ᵐ q : Path ∂Q, Monotone (fun t => L (q t)) ∧ L (q 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator L q).measure, cL (q t).1 := by
      filter_upwards [hL] with p hp
      refine ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => ?_⟩
      rcases ht with ⟨q,hq,hEq⟩ | ⟨h, _⟩
      · have he : (0 : Fin (n+2)) = q := Option.some.inj
          (by simpa only [InterlacingWallIndices.equal_lower] using hq)
        subst q
        exact hEq
      · simp only [InterlacingWallIndices.equal_lower,Option.some_ne_none] at h
    exact ae_of_ae_map (measurable_restrictCentered (d j)).aemeasurable hLc
  have hU (j : ℕ) : ∀ᵐ p ∂N,
      let q := restrictCentered (E := Pair) (G := Inc) (d j) p
      Monotone (fun t => U (q t)) ∧ U (q 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator U q).measure, cU (q t).1 := by
    let Q := N.map (restrictCentered (E := Pair) (G := Inc) (d j))
    let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictCentered (E := Pair) (G := Inc) (d j)).aemeasurable).2 inferInstance
    obtain ⟨_,_,_,_,_,_,_,hU⟩ := hRest j i
    have hi : (wall).upper i = none :=
      InterlacingWallIndices.equal_upper_eq_none_of_last (by simp [i])
    have hUc : ∀ᵐ q : Path ∂Q, Monotone (fun t => U (q t)) ∧ U (q 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator U q).measure, cU (q t).1 := by
      filter_upwards [hU] with p hp
      refine ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => ?_⟩
      rcases ht with ⟨q,hq,_⟩ | ⟨_,hEq⟩
      · simp [hi] at hq
      · exact hEq
    exact ae_of_ae_map (measurable_restrictCentered (d j)).aemeasurable hUc
  have hAwayL : ∀ᵐ p ∂N, ∀ᶠ t in zeroGerm, ¬ cL (p t).1 := by
    filter_upwards [hShape,hLimit] with p hS hp
    have hXt := (((continuous_apply (0 : Fin (n+2))).comp continuous_fst).tendsto (X p)).comp hp
    have hYt := (((continuous_apply (0 : Fin (n+2))).comp continuous_snd).tendsto (X p)).comp hp
    have hlt : (X p).2 0 < (X p).1 0 := by rw [hS.1]; exact hS.2
    exact (hYt.eventually_lt hXt hlt).mono fun _ ht => (ne_of_gt ht : _)
  have hAwayU : ∀ᵐ p ∂N, ∀ᶠ t in zeroGerm, ¬ cU (p t).1 := by
    filter_upwards [hShape,hLimit] with p hS hp
    have hXt := (((continuous_apply i).comp continuous_fst).tendsto (X p)).comp hp
    have hlt : (X p).1 i < u := by rw [hS.1]; exact hx₀
    exact (hXt.eventually_lt tendsto_const_nhds hlt).mono fun _ ht => (ne_of_lt ht : _)
  exact ⟨eventually_centered_push_constant_of_no_contact N L (fun z => z.1 0)
    (fun _ _ => rfl) (fun _ => rfl) hL hAwayL,
    eventually_centered_push_constant_of_no_contact N U (fun z => z.2.1 i)
      (fun _ _ => rfl) (fun _ => rfl) hU hAwayU⟩

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
