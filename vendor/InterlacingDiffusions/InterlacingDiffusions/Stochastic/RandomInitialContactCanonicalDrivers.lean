module

public import InterlacingDiffusions.Stochastic.InitialContactDriverLowerIndependence
public import InterlacingDiffusions.Stochastic.InitialContactCanonicalVectorDrivers

/-! Canonical past independence through a random initial position. The
position coordinate is retained in every centered restart; only the
additive coordinates need to start at zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open ContinuousPathHorizon

private instance randomPrefixCompactSpace (s : ℝ≥0) : CompactSpace (Iic s) := by
  apply isCompact_iff_compactSpace.mp
  rw [show Iic s = Icc 0 s by ext z; simp]
  exact isCompact_Icc

section General
variable {E G : Type*} [MetricSpace E] [MetricSpace G]
  [MeasurableSpace E] [MeasurableSpace G] [BorelSpace E] [BorelSpace G]
  [SecondCountableTopology E] [SecondCountableTopology G]
  [AddCommGroup G] [ContinuousSub G]
local notation "Path" => C(ℝ≥0,E × G)

omit [AddCommGroup G] [ContinuousSub G] in
private theorem random_canonicalFiltration_eq_comap_prefix (s : ℝ≥0) :
    canonicalFiltration (E := E × G) s =
      MeasurableSpace.comap (fun p : Path => p.restrict (Iic s)) inferInstance := by
  rw [canonicalFiltration_eq_comap,comap_continuousMap_eq_comap_evaluations]
  rfl

/-- A simultaneous restart limit retains every random initial position
in the canonical past. No deterministic initial pair is needed. -/
theorem indep_canonicalFiltration_of_random_initial_centered_limits
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (hZero : ∀ᵐ p ∂ν, (p 0).2 = 0)
    (a : ℕ → ℝ≥0) (hLim : Tendsto a atTop (𝓝 0)) (s : ℝ≥0)
    {A : Type*} [TopologicalSpace A] [PseudoMetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (F : Path → A) (F₀ : Path → A) (hF : Measurable F) (hF₀ : Measurable F₀)
    (hRest : ∀ n, Indep (MeasurableSpace.comap F inferInstance)
      (canonicalFiltration (E := E × G) s) (ν.map (shiftCentered (a n))))
    (hFLim : ∀ᵐ p ∂ν, Tendsto (fun n => F (shiftCentered (a n) p)) atTop (𝓝 (F₀ p))) :
    Indep (MeasurableSpace.comap F₀ inferInstance)
      (canonicalFiltration (E := E × G) s) ν := by
  let T (n : ℕ) : Path → Path := shiftCentered (a n)
  let H (p : Path) := p.restrict (Iic s)
  have hT (n : ℕ) : Measurable (T n) := measurable_shiftCentered _
  have hH : Measurable H := (ContinuousMap.continuous_precomp
    (⟨Subtype.val,continuous_subtype_val⟩ : C(Iic s,ℝ≥0))).measurable
  have hInd (n : ℕ) : IndepFun (F ∘ T n) (H ∘ T n) ν := by
    have h := hRest n
    rw [random_canonicalFiltration_eq_comap_prefix] at h
    have hm := (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hH.aemeasurable).1 h
    rw [Measure.map_map (hF.prodMk hH) (hT n),Measure.map_map hF (hT n),
      Measure.map_map hH (hT n)] at hm
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hF.comp (hT n)).aemeasurable (hH.comp (hT n)).aemeasurable).2 hm
  have hHLim : ∀ᵐ p ∂ν, Tendsto (fun n => H (T n p)) atTop (𝓝 (H p)) := by
    filter_upwards [hZero] with p hp
    let C (b : ℝ≥0) := (shiftCentered b p).restrict (Iic s)
    have hC : Continuous C := ContinuousMap.continuous_of_continuous_uncurry _ <| by
      simp only [C,Function.uncurry_def,ContinuousMap.restrict_apply,shiftCentered,recenter_apply,shift_apply,add_zero]
      change Continuous (fun q : ℝ≥0 × Iic s =>
        ((p (q.1+q.2.val)).1,(p (q.1+q.2.val)).2-(p q.1).2))
      have hP : Continuous (fun q : ℝ≥0 × Iic s => p (q.1+q.2.val)) :=
        p.continuous.comp (continuous_fst.add continuous_snd.subtype_val)
      exact hP.fst.prodMk (hP.snd.sub (p.continuous.snd.comp continuous_fst))
    have hz : C 0 = H p := by
      apply ContinuousMap.ext
      intro t
      change ((p (0+t.val)).1,(p (0+t.val)).2-(p (0+0)).2) = p t.val
      simp only [zero_add,hp,sub_zero,Prod.eta]
    rw [← hz]
    exact hC.continuousAt.tendsto.comp hLim
  have hAll := indepFun_of_ae_tendsto ν (fun n => F ∘ T n) (fun n => H ∘ T n) F₀ H
    (fun n => (hF.comp (hT n)).aemeasurable) (fun n => (hH.comp (hT n)).aemeasurable)
    hF₀.aemeasurable hH.aemeasurable hInd hFLim hHLim
  rw [random_canonicalFiltration_eq_comap_prefix]
  exact hAll
end General

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

/-- Original scalar driver increments retain independence from the entire
canonical past with random positions at zero and zero additive records. -/
theorem canonicalReflectedDriver_indep_of_random_initial_centered_restarts
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (hZero : ∀ᵐ p ∂ν, (p 0).2 = 0)
    (a : ℕ → ℝ≥0) (hLim : Tendsto a atTop (𝓝 0)) (i : ι)
    (hInd : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → Indep
      (MeasurableSpace.comap (fun p : Path => canonicalReflectedDriver i (p t)-
        canonicalReflectedDriver i (p s)) inferInstance)
      (canonicalFiltration (E := V) s) (ν.map (shiftCentered (a n)))) :
    ∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun p : Path => canonicalReflectedDriver i (p t)-
        canonicalReflectedDriver i (p s)) inferInstance) (canonicalFiltration (E := V) s) ν := by
  intro s t hst
  let D (u : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p u)
  have hD (u : ℝ≥0) : Measurable (D u) :=
    (canonicalReflectedDriver i).continuous.measurable.comp (ContinuousMap.measurable_eval u)
  apply indep_canonicalFiltration_of_random_initial_centered_limits ν hZero a hLim s
    (fun p => D t p-D s p) (fun p => D t p-D s p) ((hD t).sub (hD s)) ((hD t).sub (hD s))
    (fun n => hInd n s t hst)
  apply Eventually.of_forall
  intro p
  have he (d : ℝ≥0) : D t (shiftCentered d p)-D s (shiftCentered d p) =
      D (d+t) p-D (d+s) p := by
    dsimp only [D]
    rw [canonicalReflectedDriver_shiftCentered_apply,canonicalReflectedDriver_shiftCentered_apply]
    abel
  simp_rw [he]
  have hc : Continuous (fun u => D u p) := (canonicalReflectedDriver i).continuous.comp p.continuous
  have ht : Tendsto (fun n => a n+t) atTop (𝓝 t) := by simpa only [zero_add] using hLim.add_const t
  have hs : Tendsto (fun n => a n+s) atTop (𝓝 s) := by simpa only [zero_add] using hLim.add_const s
  exact (hc.continuousAt.tendsto.comp ht).sub (hc.continuousAt.tendsto.comp hs)

/-- The same random-initial past recovery holds for the complete original
upper Brownian vector, retaining joint increment independence. -/
theorem canonicalReflectedDriverVector_indep_of_random_initial_centered_restarts
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (hZero : ∀ᵐ p ∂ν, (p 0).2 = 0)
    (a : ℕ → ℝ≥0) (hLim : Tendsto a atTop (𝓝 0))
    (hInd : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → Indep
      (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
      (canonicalFiltration (E := V) s) (ν.map (shiftCentered (a n)))) :
    ∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
      (canonicalFiltration (E := V) s) ν := by
  intro s t hst
  let D (u : ℝ≥0) (p : Path) := (p u).2.2.2
  have hD (u : ℝ≥0) : Measurable (D u) := (ContinuousMap.measurable_eval u).snd.snd.snd
  apply indep_canonicalFiltration_of_random_initial_centered_limits ν hZero a hLim s
    (fun p => D t p-D s p) (fun p => D t p-D s p) ((hD t).sub (hD s)) ((hD t).sub (hD s))
    (fun n => hInd n s t hst)
  apply Eventually.of_forall
  intro p
  have he (d : ℝ≥0) : D t (shiftCentered d p)-D s (shiftCentered d p) =
      D (d+t) p-D (d+s) p := by
    funext i
    change canonicalReflectedDriver i (shiftCentered d p t)-canonicalReflectedDriver i (shiftCentered d p s) =
      canonicalReflectedDriver i (p (d+t))-canonicalReflectedDriver i (p (d+s))
    rw [canonicalReflectedDriver_shiftCentered_apply,canonicalReflectedDriver_shiftCentered_apply]
    abel
  simp_rw [he]
  have hc : Continuous (fun u => D u p) := continuous_snd.snd.snd.comp p.continuous
  have ht : Tendsto (fun n => a n+t) atTop (𝓝 t) := by simpa only [zero_add] using hLim.add_const t
  have hs : Tendsto (fun n => a n+s) atTop (𝓝 s) := by simpa only [zero_add] using hLim.add_const s
  exact (hc.continuousAt.tendsto.comp ht).sub (hc.continuousAt.tendsto.comp hs)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
