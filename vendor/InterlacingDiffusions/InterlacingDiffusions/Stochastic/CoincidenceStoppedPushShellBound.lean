module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartEstimate
public import InterlacingDiffusions.Stochastic.CanonicalLawMixture

/-! An exact earlier-history restart transports the uniform occupation
bound to the individual reflection push after its in-probability
identification on strict rows. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

private theorem tendstoInMeasure_finite_mixture_of_ae_rows
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ξ : Measure A) [IsFiniteMeasure ξ] (K : Kernel A Ω) [IsMarkovKernel K]
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ x ∂ξ, TendstoInMeasure (K x) f atTop g) :
    TendstoInMeasure (K ∘ₘ ξ) f atTop g := by
  intro ε hε
  let T (n : ℕ) := {p | ε ≤ edist (f n p) (g p)}
  have hT (n : ℕ) : MeasurableSet (T n) := measurableSet_le measurable_const ((hf n).edist hg)
  change Tendsto (fun n => (ξ.bind K) (T n)) atTop (𝓝 0)
  have he : (fun n => (ξ.bind K) (T n)) = fun n => ∫⁻ x, K x (T n) ∂ξ := by
    funext n
    exact Measure.bind_apply (hT n) K.measurable.aemeasurable
  rw [he]
  have hFin : (∫⁻ _ : A, (1 : ℝ≥0∞) ∂ξ) ≠ ∞ := by
    rw [lintegral_const,one_mul]
    exact measure_ne_top _ _
  have hD := tendsto_lintegral_of_dominated_convergence (μ := ξ) (f := fun _ => 0) (fun _ => 1)
    (fun n => K.measurable_coe (hT n))
    (fun _ => ae_of_all _ fun _ => prob_le_one) hFin (h.mono fun _ hx => hx ε hε)
  simpa only [lintegral_zero] using hD

private theorem lintegral_ofReal_limit_le_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : TendstoInMeasure P f atTop g) (hf : ∀ n, Measurable (f n))
    (C : ℝ≥0∞) (hBound : ∀ n, (∫⁻ p, ENNReal.ofReal (f n p) ∂P) ≤ C) :
    (∫⁻ p, ENNReal.ofReal (g p) ∂P) ≤ C := by
  obtain ⟨j,_,hAE⟩ := h.exists_seq_tendsto_ae
  have he : (fun p => ENNReal.ofReal (g p)) =ᵐ[P] fun p =>
      liminf (fun n => ENNReal.ofReal (f (j n) p)) atTop :=
    hAE.mono fun _ hp => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp).liminf_eq.symm
  rw [lintegral_congr_ae he]
  refine (lintegral_liminf_le (fun n => (hf (j n)).ennreal_ofReal)).trans ?_
  apply liminf_le_of_le (by isBoundedDefault)
  intro a ha
  obtain ⟨n,hn⟩ := ha.exists
  exact hn.trans (hBound (j n))

variable {ι κ A : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace A]
local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- On an actual history event, an individual shell push inherits any
uniform bound on its stopped occupation approximants. The source
convergence is required only almost surely under the actual restart
state distribution. -/
theorem lintegral_stopped_push_shell_le_of_row_limit
    (N : Measure Tail) [IsFiniteMeasure N] (D : Set Tail)
    (r : PositiveTime) (J : Kernel A Path) [IsMarkovKernel J]
    (Z : Tail → A) (sensor : C(Pair,ℝ)) (T : ℝ≥0)
    (lower : Bool) (i : ι) (cost : ℕ → Pair → ℝ≥0∞) (hCost : ∀ n, Measurable (cost n))
    (bound : ℝ≥0∞)
    (hLaw : (((N.restrict D).map (restrictCentered r)).map Read) =
      (J ∘ₘ ((N.restrict D).map Z)).map Read)
    (hRow : ∀ᵐ z ∂(N.restrict D).map Z, TendstoInMeasure (J z)
      (fun n p => (coincidenceStoppedOccupationPayoff sensor T (cost n) (Read p)).toReal) atTop
      (fun p => (coincidenceStoppedPushPayoff sensor T lower i (Read p)).toReal))
    (hBound : ∀ n, (∫⁻ p in D, coincidenceStoppedOccupationPayoff sensor T (cost n)
      (Read (restrictCentered r p)) ∂N) ≤ bound) :
    (∫⁻ p in D, coincidenceStoppedPushPayoff sensor T lower i
      (Read (restrictCentered r p)) ∂N) ≤ bound := by
  let ξ := (N.restrict D).map Z
  let μ := J ∘ₘ ξ
  let Push := coincidenceStoppedPushPayoff sensor T lower i
  let Occ (n : ℕ) := coincidenceStoppedOccupationPayoff sensor T (cost n)
  have hP := measurable_coincidenceStoppedPushPayoff sensor T lower i
  have hO (n : ℕ) := measurable_coincidenceStoppedOccupationPayoff sensor T (cost n) (hCost n)
  let f (n : ℕ) (p : Path) := (Occ n (Read p)).toReal
  let g (p : Path) := (Push (Read p)).toReal
  have hRead : Measurable Read := measurable_canonicalReflectedPositionPushPaths
  have hFm (n : ℕ) : Measurable (f n) := ENNReal.measurable_toReal.comp ((hO n).comp hRead)
  have hGm : Measurable g := ENNReal.measurable_toReal.comp (hP.comp hRead)
  let : IsFiniteMeasure ξ := Measure.isFiniteMeasure_map _ _
  have hConv : TendstoInMeasure μ f atTop g :=
    tendstoInMeasure_finite_mixture_of_ae_rows ξ J f g hFm hGm hRow
  have hTr (g' : C(ℝ≥0,Pair) × C(ℝ≥0,(ι → ℝ) × (ι → ℝ)) → ℝ≥0∞) (hgm : Measurable g') :
      (∫⁻ p, g' (Read p) ∂μ) = ∫⁻ p in D, g' (Read (restrictCentered r p)) ∂N := by
    calc
      _ = ∫⁻ p, g' p ∂μ.map Read := (lintegral_map hgm hRead).symm
      _ = ∫⁻ p, g' p ∂((N.restrict D).map (restrictCentered r)).map Read := by rw [hLaw]
      _ = _ := by
        rw [lintegral_map hgm hRead]
        change (∫⁻ p, (g' ∘ Read) p ∂(N.restrict D).map (restrictCentered r)) = _
        exact lintegral_map (hgm.comp hRead) (measurable_restrictCentered r)
  have hF (n : ℕ) : (∫⁻ p, ENNReal.ofReal (f n p) ∂μ) ≤ bound := by
    refine (lintegral_mono (fun p => ENNReal.ofReal_toReal_le)).trans ?_
    rw [hTr _ (hO n)]
    exact hBound n
  have hb := lintegral_ofReal_limit_le_of_tendstoInMeasure μ hConv hFm bound hF
  have he (p : Path) : ENNReal.ofReal (g p) = Push (Read p) := by
    change ENNReal.ofReal (ENNReal.ofReal _).toReal = ENNReal.ofReal _
    rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  rwa [lintegral_congr he,hTr _ hP] at hb

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
