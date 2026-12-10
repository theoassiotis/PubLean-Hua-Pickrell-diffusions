module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartEstimate
public import InterlacingDiffusions.Stochastic.PositiveTimeSummablePushShells

/-! Time translation of the actual stopped occupation on one restart
shell. A past chart gate keeps the occupation inside the original
upper chart through the observation time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

open Set Filter MeasureTheory ContinuousMap
open scoped NNReal ENNReal Topology BigOperators Function

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Tail" => C(PositiveTime,V)
local notation "PP" => C(ℝ≥0,Pair)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- Occupation during a stopped elapsed restart is bounded by the
absolute cost on the corresponding shell. The past gate and the stopped
future together imply upper chart survival at each observation. -/
theorem lintegral_stoppedOccupation_shell_le_absolute
    (N : Measure Tail) [SFinite N]
    (F : Tail → PP)
    (hPhysical : ∀ᵐ p ∂N, ∀ t : PositiveTime, F p t.val = (p t).1)
    (joint upper : C(Pair,ℝ)) (hChart : ∀ z, 0 < joint z → 0 < upper z)
    (r s : PositiveTime) (hrs : r.val ≤ s.val)
    (D : Set Tail)
    (hPast : ∀ᵐ p ∂N.restrict D, ∀ v ≤ r.val, 0 < upper (F p v))
    (cost : Pair → ℝ≥0∞) (G : ℝ × Tail → ℝ≥0∞) (hG : Measurable G)
    (hMajor : ∀ p (t : ℝ), (r.val : ℝ) < t → t ≤ (s.val : ℝ) →
      (∀ v ≤ t.toNNReal, 0 < upper (F p v)) → cost (F p t.toNNReal) ≤ G (t,p)) :
    (∫⁻ p in D, coincidenceStoppedOccupationPayoff joint (s.val-r.val) cost
      (Read (restrictCentered r p)) ∂N) ≤
      ∫⁻ q, G q ∂((volume.restrict (Ioc (r.val : ℝ) (s.val : ℝ))).prod N) := by
  let B := (volume : Measure ℝ).restrict (Ioc (r.val : ℝ) (s.val : ℝ))
  have hPath : ∀ᵐ p ∂N.restrict D,
      coincidenceStoppedOccupationPayoff joint (s.val-r.val) cost (Read (restrictCentered r p)) ≤
        ∫⁻ t, G (t,p) ∂B := by
    filter_upwards [ae_restrict_of_ae hPhysical,hPast] with p hP hp
    let T := s.val-r.val
    let W := shift r.val (F p)
    let τ := continuousChartExit joint T W
    have hr : (0 : ℝ≥0) < r.val := r.property
    have hRead : canonicalReflectedPositions (restrictCentered r p) = W := by
      apply ContinuousMap.ext
      intro t
      exact (hP ⟨r.val+t,hr.trans_le (show r.val ≤ r.val+t from le_self_add)⟩).symm
    have hτ : τ ≤ T := continuousChartExit_le joint T W
    have hEnd : r.val+τ ≤ s.val := (add_le_add le_rfl hτ).trans_eq (add_tsub_cancel_of_le hrs)
    have hEndReal : (r.val : ℝ)+(τ : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hEnd
    let f (t : ℝ) : ℝ := (r.val : ℝ)+t
    have hf : MeasurePreserving f volume volume := measurePreserving_add_left volume (r.val : ℝ)
    have hPre : f ⁻¹' Ioo (r.val : ℝ) ((r.val : ℝ)+(τ : ℝ)) = Ioo 0 (τ : ℝ) := by
      ext t
      simp [f]
    have hMap : ((volume : Measure ℝ).restrict (Ioo 0 (τ : ℝ))).map f =
        volume.restrict (Ioo (r.val : ℝ) ((r.val : ℝ)+(τ : ℝ))) := by
      rw [← hPre,← Measure.restrict_map hf.measurable measurableSet_Ioo,hf.map_eq]
    have hSection : Measurable (fun t : ℝ => G (t,p)) := hG.comp measurable_prodMk_right
    change (∫⁻ t in Ioo 0 (continuousChartExit joint T
      (canonicalReflectedPositions (restrictCentered r p)) : ℝ),
      cost (canonicalReflectedPositions (restrictCentered r p) t.toNNReal)) ≤ _
    rw [hRead]
    change (∫⁻ t in Ioo 0 (τ : ℝ), cost (W t.toNNReal)) ≤ _
    calc
      _ ≤ ∫⁻ t in Ioo 0 (τ : ℝ), G (f t,p) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hTr : t.toNNReal < τ := by
          exact_mod_cast (Real.coe_toNNReal t ht.1.le ▸ ht.2)
        have hfPos : 0 ≤ f t := add_nonneg r.val.coe_nonneg ht.1.le
        have hTime : (f t).toNNReal = r.val+t.toNNReal := by
          apply NNReal.eq
          simp only [f,Real.coe_toNNReal _ hfPos,NNReal.coe_add,Real.coe_toNNReal _ ht.1.le]
        have hfR : (r.val : ℝ) < f t := by dsimp [f]; linarith [ht.1]
        have hfS : f t ≤ (s.val : ℝ) := (add_le_add le_rfl ht.2.le).trans hEndReal
        have hSurv : ∀ v ≤ (f t).toNNReal, 0 < upper (F p v) := by
          intro v hv
          by_cases hvr : v ≤ r.val
          · exact hp v hvr
          · have hR : r.val ≤ v := le_of_not_ge hvr
            have he : r.val+(v-r.val) = v := add_tsub_cancel_of_le hR
            rw [hTime] at hv
            have hElapsed : v-r.val ≤ t.toNNReal := by
              simpa only [add_tsub_cancel_left] using tsub_le_tsub_right hv r.val
            have hz : 0 < joint (W (v-r.val)) := (continuousChartExit_survives_iff joint
              (hTr.trans_le hτ) W).mp hTr (v-r.val) hElapsed
            exact hChart _ (by simpa only [W,shift_apply,he] using hz)
        simpa only [hTime,W,shift_apply] using hMajor p (f t) hfR hfS hSurv
      _ = ∫⁻ t in Ioo (r.val : ℝ) ((r.val : ℝ)+(τ : ℝ)), G (t,p) := by
        rw [← lintegral_map hSection hf.measurable,hMap]
      _ ≤ _ := by
        have hSub : Ioo (r.val : ℝ) ((r.val : ℝ)+(τ : ℝ)) ⊆ Ioc (r.val : ℝ) (s.val : ℝ) :=
          fun t ht => ⟨ht.1,ht.2.le.trans hEndReal⟩
        exact lintegral_mono_set hSub
  calc
    _ ≤ ∫⁻ p, (∫⁻ t, G (t,p) ∂B) ∂N.restrict D := lintegral_mono_ae hPath
    _ ≤ ∫⁻ p, (∫⁻ t, G (t,p) ∂B) ∂N := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := (lintegral_prod_symm G hG.aemeasurable).symm

/-- Occupation bounds on disjoint shrinking shells sum to the bound on
their union. This also allows selected shells to be omitted. -/
theorem tsum_lintegral_restart_shell_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (δ : ℕ → ℝ≥0) (hAnti : Antitone δ) (t : ℝ≥0)
    (G : ℝ × Ω → ℝ≥0∞) :
    (∑' j, ∫⁻ q in {p : ℝ × Ω | p.1 ∈ Ioc (δ (j+1) : ℝ) (δ j : ℝ) ∩ Ioc (0 : ℝ) (t : ℝ)},
      G q ∂(volume.prod P)) ≤ ∫⁻ q, G q ∂((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  let W (j : ℕ) := {p : ℝ × Ω | p.1 ∈ Ioc (δ (j+1) : ℝ) (δ j : ℝ) ∩ Ioc (0 : ℝ) (t : ℝ)}
  have hW (j : ℕ) : MeasurableSet (W j) := measurable_fst (measurableSet_Ioc.inter measurableSet_Ioc)
  have hDisj : Pairwise (Disjoint on W) := by
    apply (pairwise_disjoint_on W).mpr
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro q hj hk
    have he : (δ k : ℝ) ≤ δ (j+1) := by exact_mod_cast (hAnti (show j+1 ≤ k from hjk))
    exact ((hk.1.2.trans he).not_gt hj.1.1)
  change (∑' j, ∫⁻ q in W j, G q ∂(volume.prod P)) ≤ _
  rw [← lintegral_iUnion hW hDisj]
  have hSub : ⋃ j, W j ⊆ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) := by
    intro q hq
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    exact hj.2
  refine (lintegral_mono_set hSub).trans_eq ?_
  rw [Measure.restrict_prod_eq_prod_univ]
  have he : Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc (0 : ℝ) (t : ℝ) ×ˢ (univ : Set Ω) := by
    ext q
    simp
  rw [he]

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
