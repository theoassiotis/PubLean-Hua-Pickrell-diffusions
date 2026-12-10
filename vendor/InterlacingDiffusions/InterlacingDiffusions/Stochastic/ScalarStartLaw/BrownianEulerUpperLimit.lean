module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerGaussianSkeletonUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EulerUniformQuadraticVariation

/-! Pass the reverse Euler comparison to the continuum by damping the
actual drifted trajectory and retaining the Brownian quadratic limit. -/

@[expose] public section
noncomputable section

open Function Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem exists_reverse_euler_subsequence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (F : Fin r → ℕ → Ω → ℝ) (f : Fin r → Ω → ℝ)
    (h : ∀ i, TendstoInMeasure P (F i) atTop (f i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => F i (φ n) ω) atTop (𝓝 (f i ω)) := by
  induction r with
  | zero => exact ⟨id,strictMono_id,ae_of_all _ fun _ i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨φ,hφ,h0⟩ := (h 0).exists_seq_tendsto_ae
    obtain ⟨ψ,hψ,hTail⟩ := ih (fun i n => F i.succ (φ n)) (fun i => f i.succ)
      (fun i => (h i.succ).comp hφ.tendsto_atTop)
    refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
    filter_upwards [h0,hTail] with ω hω hω'
    intro i
    exact Fin.cases (hω.comp hψ.tendsto_atTop) hω' i

/-- The continuum damping factor depends only on displacement from the
actual start and the observation time. -/
def eulerEndpointDamping (L M T : ℝ≥0) (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(M : ℝ)*|y-x| - (L : ℝ)*(T : ℝ) - (M : ℝ)^2/2*(T : ℝ)))

theorem measurable_eulerEndpointDamping (L M T : ℝ≥0) (x : ℝ) :
    Measurable (eulerEndpointDamping L M T x) := by
  unfold eulerEndpointDamping
  fun_prop

theorem eulerEndpointDamping_le_one (L M T : ℝ≥0) (x y : ℝ) :
    eulerEndpointDamping L M T x y ≤ 1 := by
  rw [eulerEndpointDamping,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_one_iff.mpr
  have h₁ : 0 ≤ (M : ℝ)*|y-x| := by positivity
  have h₂ : 0 ≤ (L : ℝ)*(T : ℝ) := by positivity
  have h₃ : 0 ≤ (M : ℝ)^2/2*(T : ℝ) := by positivity
  linarith

private theorem uniformEulerLikelihood_drifted_eq {Ω : Type*} (β : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (L M : ℝ≥0) (x : ℝ) (ω : Ω) :
    let t := uniformEulerTimes T n
    let v (i : Fin (n+1)) := t i.succ - t i.castSucc
    let q := uniformEulerState β x (fun t => B t ω) T n
    eulerGaussianSkeletonLikelihoodLower L M x v (uniformBrownianEulerTail β B x T n ω) =
      ENNReal.ofReal (Real.exp (-(M : ℝ)*|q (Fin.last (n+1))-x| -
        (L : ℝ)*uniformEulerQuadraticSum β x (fun t => B t ω) T n - (M : ℝ)^2/2*(T : ℝ))) := by
  let t := uniformEulerTimes T n
  let v (i : Fin (n+1)) := t i.succ - t i.castSucc
  have hTime : (∑ i : Fin (n+1), (v i : ℝ)) = (T : ℝ) := by
    have hv (i : Fin (n+1)) : (v i : ℝ) =
        (uniformItoTime T n (i.val+1) : ℝ) - uniformItoTime T n i.val :=
      NNReal.coe_sub (uniformItoTime_mono T n i.val.le_succ)
    simp_rw [hv]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      (uniformItoTime T n (i+1) : ℝ)-(uniformItoTime T n i : ℝ)),
      Finset.sum_range_sub (fun i : ℕ => (uniformItoTime T n i : ℝ)),
      uniformItoTime_last,uniformItoTime_zero,NNReal.coe_zero,sub_zero]
  dsimp only
  rw [eulerGaussianSkeletonLikelihoodLower,hTime]
  rfl

/-- Actual bounded observations of the additive Euler approximation inherit
the reverse comparison. The damped side is the drifted law. -/
theorem lintegral_uniformEuler_rank_damped_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (x : Fin r → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (G : (n : ℕ) → (Fin r → Fin (n+1) → ℝ) → ℝ≥0∞) (hG : ∀ n, Measurable (G n))
    (C : ℝ≥0) (hGC : ∀ n z, G n z ≤ (C : ℝ≥0∞))
    (y : Ω → Fin r → ℝ) (F H : Ω → ℝ≥0∞)
    (hy : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n =>
      uniformEulerState β (x i) (fun t => B i t ω) T n (Fin.last (n+1))) atTop (𝓝 (y ω i)))
    (hF : ∀ᵐ ω ∂P, Tendsto (fun n => G n (fun i => uniformBrownianEulerTail β (B i) (x i) T n ω)) atTop (𝓝 (F ω)))
    (hH : ∀ᵐ ω ∂P, Tendsto (fun n => G n (fun i => uniformBrownianEulerTail (fun _ => 0) (B i) (x i) T n ω)) atTop (𝓝 (H ω))) :
    (∫⁻ ω, (∏ i, eulerEndpointDamping L M T (x i) (y ω i)) * F ω ∂P) ≤ ∫⁻ ω, H ω ∂P := by
  let t := uniformEulerTimes T
  let v (n : ℕ) (i : Fin (n+1)) := t n i.succ - t n i.castSucc
  let Yₙ (n : ℕ) (ω : Ω) (i : Fin r) := uniformBrownianEulerTail β (B i) (x i) T n ω
  let Zₙ (n : ℕ) (ω : Ω) (i : Fin r) := uniformBrownianEulerTail (fun _ => 0) (B i) (x i) T n ω
  let W (n : ℕ) (i : Fin r) (ω : Ω) := eulerGaussianSkeletonLikelihoodLower L M (x i) (v n) (Yₙ n ω i)
  let Q (i : Fin r) (n : ℕ) := brownianQuadraticSum (B i) (uniformItoTime T n) (n+1)
  have hQ (i : Fin r) : TendstoInMeasure P (Q i) atTop (fun _ => (T : ℝ)) :=
    brownian_uniform_quadratic_tendstoInMeasure (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) T
  obtain ⟨φ,hφ,hQa⟩ := exists_reverse_euler_subsequence Q _ hQ
  have hEul {b : ℝ → ℝ} (hb : Measurable b) (n : ℕ) (i : Fin r) :
      Measurable (uniformBrownianEulerTail b (B i) (x i) T n) := by
    have hInc : Measurable (brownianMeshIncrements (B i) (t n)) := Measurable.of_eval fun j =>
      ((hBa i (t n j.succ)).mono (ℱ.le _)).measurable.sub
        (((hBa i (t n j.castSucc)).mono (ℱ.le _)).measurable)
    exact (measurable_eulerGaussianSkeleton hb (n+1) (v n)).comp (measurable_const.prodMk hInc)
  have hYm (n : ℕ) : Measurable (fun ω => G n (Yₙ n ω)) :=
    (hG n).comp (Measurable.of_eval fun i => hEul hβ.continuous.measurable n i)
  have hZm (n : ℕ) : Measurable (fun ω => G n (Zₙ n ω)) :=
    (hG n).comp (Measurable.of_eval fun i => hEul measurable_const n i)
  have hWm (n : ℕ) (i : Fin r) : Measurable (W n i) :=
    (measurable_eulerGaussianSkeletonLikelihoodLower L M (x i) (v n)).comp
      (hEul hβ.continuous.measurable n i)
  have hW (n : ℕ) (i : Fin r) (ω : Ω) : W n i ω = ENNReal.ofReal (Real.exp
      (-(M : ℝ)*|uniformEulerState β (x i) (fun t => B i t ω) T n (Fin.last (n+1))-x i| -
        (L : ℝ)*uniformEulerQuadraticSum β (x i) (fun t => B i t ω) T n - (M : ℝ)^2/2*(T : ℝ))) :=
    uniformEulerLikelihood_drifted_eq β (B i) T n L M (x i) ω
  have hWBound (n : ℕ) (i : Fin r) (ω : Ω) : W n i ω ≤ 1 := by
    have hPos : 0 ≤ uniformEulerQuadraticSum β (x i) (fun t => B i t ω) T n := by
      unfold uniformEulerQuadraticSum
      positivity
    rw [hW,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
    have h₁ : 0 ≤ (M : ℝ)*|uniformEulerState β (x i) (fun t => B i t ω) T n (Fin.last (n+1))-x i| := by positivity
    have h₂ : 0 ≤ (L : ℝ)*uniformEulerQuadraticSum β (x i) (fun t => B i t ω) T n := mul_nonneg L.coe_nonneg hPos
    have h₃ : 0 ≤ (M : ℝ)^2/2*(T : ℝ) := by positivity
    linarith
  have hWL (n : ℕ) (ω : Ω) : (∏ i, W n i ω) * G n (Yₙ n ω) ≤ (C : ℝ≥0∞) :=
    (mul_le_mul' (Finset.prod_le_one fun i _ => hWBound n i ω) (hGC n (Yₙ n ω))).trans_eq (one_mul _)
  have hFin : (∫⁻ _ : Ω, (C : ℝ≥0∞) ∂P) ≠ ∞ := by simp
  have hZL := tendsto_lintegral_of_dominated_convergence (fun _ : Ω => (C : ℝ≥0∞))
    (fun n => hZm (φ n)) (fun n => ae_of_all _ fun ω => hGC (φ n) (Zₙ (φ n) ω)) hFin
    (hH.mono fun _ h => h.comp hφ.tendsto_atTop)
  have hYL := tendsto_lintegral_of_dominated_convergence (fun _ : Ω => (C : ℝ≥0∞))
    (fun n => (Finset.univ.measurable_prod (fun i _ => hWm (φ n) i)).mul (hYm (φ n)))
    (fun n => ae_of_all _ fun ω => hWL (φ n) ω) hFin (f := fun ω =>
      (∏ i, eulerEndpointDamping L M T (x i) (y ω i)) * F ω) (by
        filter_upwards [hF,hy,hQa,ae_all_iff.mpr (fun i => (hB i).cont)] with ω hf hy' hq hc
        have hProd : Tendsto (fun n => ∏ i, W (φ n) i ω) atTop
            (𝓝 (∏ i, eulerEndpointDamping L M T (x i) (y ω i))) := by
          apply ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => ?_) (fun i _ => ENNReal.ofReal_ne_top)
          have hDiff := (tendsto_uniformEulerQuadraticSum_sub_driver hM (x i) (B i) T ω (hc i)).comp hφ.tendsto_atTop
          let S (n : ℕ) := uniformEulerQuadraticSum β (x i) (fun t => B i t ω) T n
          have hQ' : Tendsto (fun n => S (φ n)) atTop (𝓝 (T : ℝ)) := by
            have hsum := hDiff.add (hq i)
            change Tendsto (fun n => S (φ n) - Q i (φ n) ω + Q i (φ n) ω) atTop
              (𝓝 (0 + (T : ℝ))) at hsum
            simpa only [sub_add_cancel,zero_add] using hsum
          have he₀ : Continuous (fun z : ℝ × ℝ =>
              -(M : ℝ)*|z.1-x i| - (L : ℝ)*z.2 - (M : ℝ)^2/2*(T : ℝ)) := by fun_prop
          have he := ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp he₀)
          have hp := ((hy' i).comp hφ.tendsto_atTop).prodMk_nhds hQ'
          simpa only [hW,eulerEndpointDamping,Function.comp_def,S] using he.continuousAt.tendsto.comp hp
        have hfFin : F ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top
          (le_of_tendsto hf (Eventually.of_forall fun n => hGC n (Yₙ n ω)))
        exact ENNReal.Tendsto.mul hProd (Or.inr hfFin) (hf.comp hφ.tendsto_atTop)
          (Or.inr (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top)))
  apply le_of_tendsto_of_tendsto hYL hZL
  exact Eventually.of_forall fun n => lintegral_brownianMesh_euler_rank_damped_le
    (fun i => (hB i).toIsPreBrownianReal) hInd hβ hM x (t (φ n))
    (uniformEulerTimes_strictMono hT (φ n)) (G (φ n)) (hG (φ n))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
