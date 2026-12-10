module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelActionBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarLocalGraphEstimate

/-! Strong generator identities for compact scalar tests. The weak
backward identity and speed symmetry give a graph-norm convergence proof
without differentiating the stopped stochastic paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))
local notation "A" => actualKernelL2Action F R hNull hc hk

/-- The positive-time derivative retains symmetry on actual speed L². -/
theorem actualLifetimeL2Operator_deriv_symmetric {t : ℝ} (ht : 0 < t) (f g : H) :
    inner ℂ f ((deriv T t) g) = inner ℂ ((deriv T t) f) g := by
  let L : (H →L[ℂ] H) →L[ℝ] ℂ :=
    ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ H g)).restrictScalars ℝ
  let U : (H →L[ℂ] H) →L[ℝ] ℂ :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp
      (((innerSL ℂ g).comp (ContinuousLinearMap.apply ℂ H f)).restrictScalars ℝ)
  have hD := actualLifetimeL2Operator_hasDerivAt F R (fun N _ hN => hNull N hN) hc hk ht
  have hL := L.hasFDerivAt.comp_hasDerivAt t hD
  have hU := U.hasFDerivAt.comp_hasDerivAt t hD
  have he : (fun r => L (T r)) = fun r => U (T r) := by
    funext r
    change inner ℂ f (T r g) = star (inner ℂ g (T r f))
    have hs := (actualLifetimeL2Operator_selfAdjoint F R (fun N _ hN => hNull N hN)
      hc hk r.toNNReal).isSymmetric f g
    exact hs.symm.trans (inner_conj_symm (𝕜 := ℂ) (T r f) g).symm
  change HasDerivAt (fun r => U (T r)) (U (deriv T t)) t at hU
  rw [← he] at hU
  have hb : L (deriv T t) = U (deriv T t) := hL.unique hU
  change inner ℂ f ((deriv T t) g) = star (inner ℂ g ((deriv T t) f)) at hb
  exact hb.trans (inner_conj_symm (𝕜 := ℂ) ((deriv T t) f) g)

/-- A compact interior test and its original generator have actual L²
representatives, and the semigroup derivative acts on the test by
applying the original semigroup to its generator. -/
theorem exists_actualLifetimeL2Operator_compactTest_graph
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
    ∃ J L : H, ((fun x => J x) =ᵐ[ν] fun x => (f x : ℂ)) ∧
      ((fun x => L x) =ᵐ[ν] fun x => (scalarDiffusionGenerator a b f x : ℂ)) ∧
      ∀ t > 0, (deriv T t) J = T t L := by
  obtain ⟨J,L,hJ,hL,hWeak⟩ := exists_actualLifetimeL2Operator_weak_generator F R
    (fun N _ hN => hNull N hN) hc hk f hf hK hKI
  refine ⟨J,L,hJ,hL,?_⟩
  intro t ht
  apply ext_inner_right (𝕜 := ℂ)
  intro g
  calc
    _ = inner ℂ J ((deriv T t) g) := (actualLifetimeL2Operator_deriv_symmetric F R hNull hc hk ht J g).symm
    _ = inner ℂ L (T t g) := hWeak g t ht
    _ = _ := ((actualLifetimeL2Operator_selfAdjoint F R (fun N _ hN => hNull N hN) hc hk
      t.toNNReal).isSymmetric L g).symm

include R in
private theorem generator_sub_of_contDiffOn {p q : ℝ → ℝ} {z : ℝ} (hz : z ∈ I)
    (hp : ContDiffOn ℝ 2 p I) (hq : ContDiffOn ℝ 2 q I) :
    scalarDiffusionGenerator a b (fun x => p x-q x) z =
      scalarDiffusionGenerator a b p z - scalarDiffusionGenerator a b q z := by
  have hD (x : ℝ) (hx : x ∈ I) :
      deriv (fun y => p y-q y) x = deriv p x-deriv q x :=
    deriv_sub ((hp.differentiableOn (by norm_num) x hx).differentiableAt (R.isOpen.mem_nhds hx))
      ((hq.differentiableOn (by norm_num) x hx).differentiableAt (R.isOpen.mem_nhds hx))
  have hdP : ContDiffAt ℝ 1 (deriv p) z := (hp.contDiffAt (R.isOpen.mem_nhds hz)).derivWithin (by norm_num)
  have hdQ : ContDiffAt ℝ 1 (deriv q) z := (hq.contDiffAt (R.isOpen.mem_nhds hz)).derivWithin (by norm_num)
  have he : deriv (fun y => p y-q y) =ᶠ[𝓝 z] fun x => deriv p x-deriv q x := by
    filter_upwards [R.isOpen.mem_nhds hz] with x hx using hD x hx
  have hdP' : DifferentiableAt ℝ (deriv p) z := hdP.differentiableAt (by norm_num)
  have hdQ' : DifferentiableAt ℝ (deriv q) z := hdQ.differentiableAt (by norm_num)
  have h2 : deriv (fun x => deriv p x-deriv q x) z =
      deriv (deriv p) z-deriv (deriv q) z := (hdP'.hasDerivAt.sub hdQ'.hasDerivAt).deriv
  rw [scalarDiffusionGenerator,hD z hz,he.deriv_eq,h2,
    scalarDiffusionGenerator,scalarDiffusionGenerator]
  ring

private theorem memLp_and_norm_of_representative {g : ℝ → ℝ} {v : H}
    (hEq : g =ᵐ[ν] fun x => (v x).re) :
    MemLp g 2 ν ∧ (eLpNorm g 2 ν).toReal ≤ ‖v‖ := by
  have hm : AEStronglyMeasurable g ν :=
    (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).congr hEq.symm
  have hn : ∀ᵐ x ∂ν, ‖g x‖ ≤ ‖v x‖ := hEq.mono fun x h => by
    simpa only [h,Real.norm_eq_abs] using Complex.abs_re_le_norm (v x)
  have he : eLpNorm g 2 ν ≤ eLpNorm v 2 ν := eLpNorm_mono_ae hm hn
  have hf := (Lp.memLp v).eLpNorm_lt_top
  have hmLp : MemLp g 2 ν := lt_of_le_of_lt he hf
  refine ⟨hmLp,?_⟩
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono hf.ne he

set_option maxHeartbeats 1600000 in
/-- The actual scalar kernel action recovers the value and first
derivative of a compact C² test as time decreases to zero. -/
theorem compactTest_actualKernelL2Action_tendsto_value_deriv
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
    ∃ J : H, ((fun x => J x) =ᵐ[ν] fun x => (f x : ℂ)) ∧
      ∀ x ∈ I, Tendsto (fun t : ℝ => (A t x J).re) (𝓝[Ioi 0] 0) (𝓝 (f x)) ∧
        Tendsto (fun t : ℝ => deriv (fun y => (A t y J).re) x) (𝓝[Ioi 0] 0) (𝓝 (deriv f x)) := by
  obtain ⟨J,L,hJ,hL,hGraph⟩ := exists_actualLifetimeL2Operator_compactTest_graph F R hNull hc hk f hf hK hKI
  let u (t : ℝ) (x : ℝ) := (A t x J).re-f x
  have hU (t : ℝ) (ht : 0 < t) : ContDiffOn ℝ 2 (u t) I :=
    (actualKernelL2Action_backward F R hNull hc hk J ht).1.sub hf.contDiffOn
  have hEqU (t : ℝ) (ht : 0 < t) : u t =ᵐ[ν] fun x => ((T t J - J) x).re := by
    filter_upwards [actualKernelL2Action_ae F R hNull hc hk ht J,hJ,Lp.coeFn_sub (T t J) J] with x ha hj hv
    change _ = T t J x - J x at hv
    simp only [u,ha,hv,hj,Complex.sub_re,Complex.ofReal_re]
  have hEqG (t : ℝ) (ht : 0 < t) : scalarDiffusionGenerator a b (u t) =ᵐ[ν]
      fun x => ((T t L-L) x).re := by
    have hIn : ∀ᵐ x ∂ν, x ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := c) (k := k) R)
    have hB := (actualKernelL2Action_backward F R hNull hc hk J ht).2
    have hDer := actualKernelL2Action_time_deriv_ae F R hNull hc hk ht J
    rw [hGraph t ht] at hDer
    filter_upwards [hIn,hDer,hL,Lp.coeFn_sub (T t L) L] with x hx hd hl hv
    change _ = T t L x - L x at hv
    change _ = (scalarDiffusionGenerator a b f x : ℂ) at hl
    change scalarDiffusionGenerator a b (fun y => (A t y J).re-f y) x = _
    rw [generator_sub_of_contDiffOn R hx (actualKernelL2Action_backward F R hNull hc hk J ht).1 hf.contDiffOn,
      hB hx]
    change (deriv (fun r => A r x J) t).re - scalarDiffusionGenerator a b f x = _
    rw [hd,hv,hl,Complex.sub_re,Complex.ofReal_re]
  have hErr (V : H) : Tendsto (fun t : ℝ => ‖T t V - V‖) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have hh := (actualLifetimeL2Operator_stronglyContinuous F R (fun N _ hN => hNull N hN) hc hk V).comp
      continuous_real_toNNReal
    have hc₀ : T 0 V = V := by
      change S (Real.toNNReal 0) V = V
      rw [Real.toNNReal_zero,actualLifetimeL2Operator_zero F R (fun N _ hN => hNull N hN) hc hk]
      rfl
    have h : Tendsto (fun t : ℝ => T t V) (𝓝[Ioi 0] 0) (𝓝 (T 0 V)) :=
      hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hc₀] at h
    simpa only [sub_self,norm_zero] using (h.sub_const V).norm
  refine ⟨J,hJ,?_⟩
  intro x hx
  obtain ⟨l,r,hl,hr,hSeg⟩ := scalar_open_interval_margin R.isOpen hx
  let p := (2*l+r)/3
  let q := (l+2*r)/3
  obtain ⟨C,D,hC,hD,hgn⟩ := scalar_local_speed_L2_graph_estimate R hc hk
    (p := p) (q := q) (by dsimp [p]; linarith) (by dsimp [p,q]; linarith)
      (by dsimp [q]; linarith) hSeg
  let E₀ (t : ℝ) := C*‖T t J-J‖ + D*‖T t L-L‖
  have hE₀ : Tendsto E₀ (𝓝[Ioi 0] 0) (𝓝 0) := by
    simpa only [E₀,mul_zero,add_zero] using ((hErr J).const_mul C).add ((hErr L).const_mul D)
  have hPos : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t := (self_mem_nhdsWithin : Ioi 0 ∈ 𝓝[ Ioi (0:ℝ)] 0)
  have hErrBoth : ∀ᶠ t in 𝓝[Ioi 0] 0, ‖u t x‖+‖deriv (u t) x‖ ≤ E₀ t := by
    filter_upwards [hPos] with t ht
    have hu := memLp_and_norm_of_representative (hEqU t ht)
    have hg := memLp_and_norm_of_representative (hEqG t ht)
    exact (hgn (u t) (hU t ht) hu.1 hg.1 x ⟨hl.le,hr.le⟩).trans
      (add_le_add (mul_le_mul_of_nonneg_left hu.2 hC) (mul_le_mul_of_nonneg_left hg.2 hD))
  have hValue : Tendsto (fun t => (A t x J).re) (𝓝[Ioi 0] 0) (𝓝 (f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE₀
      (Eventually.of_forall fun _ => norm_nonneg _) (hErrBoth.mono fun _ h =>
        (le_add_of_nonneg_right (norm_nonneg _)).trans h)
  have hDer : Tendsto (fun t => deriv (u t) x) (𝓝[Ioi 0] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE₀
      (Eventually.of_forall fun _ => norm_nonneg _) (hErrBoth.mono fun _ h =>
        (le_add_of_nonneg_left (norm_nonneg _)).trans h)
  refine ⟨hValue,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn : Tendsto (fun t => ‖deriv (u t) x‖) (𝓝[Ioi 0] 0) (𝓝 0) := by
    simpa only [norm_zero] using hDer.norm
  refine hn.congr' ?_
  filter_upwards [hPos] with t ht
  change ‖deriv (fun y => (A t y J).re - f y) x‖ = _
  have hp : DifferentiableAt ℝ (fun y => (A t y J).re) x :=
    ((actualKernelL2Action_backward F R hNull hc hk J ht).1.differentiableOn
      (by norm_num) x hx).differentiableAt (R.isOpen.mem_nhds hx)
  have hf' : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have hDiff : deriv (fun y => (A t y J).re - f y) x =
      deriv (fun y => (A t y J).re) x - deriv f x :=
    (hp.hasDerivAt.sub hf'.hasDerivAt).deriv
  rw [hDiff]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
