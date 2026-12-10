module

public import InterlacingDiffusions.Analysis.ConservativeTailFluxTests
public import InterlacingDiffusions.Stochastic.ReflectedPrefixLyapunov
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSiegmundSource
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeDynkinData

/-! The exact Dynkin equation of the actual finite two-wall reflected
law, including its weak form for compact interior flux tests. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)

/-- Exact undiscounted Dynkin for the actual compact reflected family.
It applies to compact-interior flux test primitives because both
boundary derivatives vanish. -/
theorem reflected_timeLaw_dynkin
    (hlu : l < u) (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (x : Icc l u) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hL : deriv f l = 0) (hU : deriv f u = 0) (T : ℝ≥0) :
    let X := F.reflected x
    let G (ω : Ω) := ∫ r in Ioc (0 : ℝ) (T : ℝ),
      scalarDiffusionGenerator E.diffusion E.drift f (X.path r.toNNReal ω)
    Integrable G P ∧
      (∫ z, f z ∂P.map (X.path T)) - f x.val = ∫ ω, G ω ∂P := by
  intro X G
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  obtain ⟨S,hS,_,_,_,_⟩ := X.exists_source_reflectedPrefixEquation_with_regulator_agreement
    E.regular (mem_univ _) hAl hlu huC (subset_univ _) hNull T
  let q (t : ℝ≥0) (ω : Ω) : ℝ := 1
  have hqa : StronglyAdapted ℱ q := fun _ => stronglyMeasurable_const
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) := ae_of_all _ fun _ => continuous_const
  have hCap (ω : Ω) : boundedClosedExitTime q T ω = T := by
    apply le_antisymm (boundedClosedExitTime_le q T ω)
    by_contra hh
    have hlt := lt_of_not_ge hh
    have hh' := boundedClosedExitTime_touch q T ω continuous_const hlt
    norm_num [q] at hh'
  have hCut : ∀ᵐ ω ∂P, min T (boundedClosedExitTime q T ω) ≤ T :=
    ae_of_all _ fun ω => min_le_left _ _
  have hMem : ∀ᵐ ω ∂P, ∀ s ≤ min T (boundedClosedExitTime q T ω), S.path s ω ∈ Icc l u := by
    filter_upwards [S.lower_bound,S.upper_bound] with ω h₁ h₂ s hs
    exact ⟨h₁ s (hs.trans (min_le_left _ _)),h₂ s (hs.trans (min_le_left _ _))⟩
  have hInit : ∀ᵐ ω ∂P, S.path 0 ω = x.val := ae_of_all _ fun ω => by
    rw [hS]
    exact X.path_initial E.regular (mem_univ _) (subset_univ _)
      ⟨hAl.le.trans x.property.1,x.property.2.trans huC.le⟩ ω
  have hLeft : ∀ᵐ ω ∂P, ∀ s ≤ min T (boundedClosedExitTime q T ω),
      S.path s ω = (scalarConstantWall l ω) s → deriv f (S.path s ω) = 0 :=
    ae_of_all _ fun ω s _ hs => by rwa [show S.path s ω = l from hs]
  have hRight : ∀ᵐ ω ∂P, ∀ s ≤ min T (boundedClosedExitTime q T ω),
      S.path s ω = (scalarConstantWall u ω) s → deriv f (S.path s ω) = 0 :=
    ae_of_all _ fun ω s _ hs => by rwa [show S.path s ω = u from hs]
  have hD := S.closed_exit_dynkin_mean E.regular hlu.le (subset_univ _) f hf.contDiffOn
    hInit q hqa hqc T T le_rfl hCut hMem hLeft hRight
  simp only [hCap,min_self,hS] at hD
  have hm : Measurable (X.path T) := ((X.path_adapted T).mono (ℱ.le T)).measurable
  rw [integral_map hm.aemeasurable hf.continuous.aestronglyMeasurable]
  exact hD.2

/-- The actual reflected marginal satisfies the time-law Dynkin identity
with a bounded measurable generator representative. -/
theorem reflected_timeLaw_forward_dynkin
    (hlu : l < u) (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (x : Icc l u) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hL : deriv f l = 0) (hU : deriv f u = 0) (hg : Measurable g)
    (Cg : ℝ≥0) (hgB : ∀ z, ‖g z‖ ≤ (Cg : ℝ))
    (hGen : EqOn g (scalarDiffusionGenerator E.diffusion E.drift f) (Icc l u))
    (T : ℝ≥0) :
    let X := F.reflected x
    (∫ z, f z ∂P.map (X.path T)) - f x.val =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ z, g z ∂P.map (X.path r.toNNReal) := by
  intro X
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  have hReg := X.path_regular E.regular (mem_univ _) hAl hlu huC (subset_univ _)
  have hInit : X.path 0 =ᵐ[P] (fun _ => x.val) :=
    ae_of_all _ (X.path_initial E.regular (mem_univ _) (subset_univ _)
      ⟨hAl.le.trans x.property.1,x.property.2.trans huC.le⟩)
  obtain ⟨Z,hZa,_,hZeq⟩ := exists_continuous_adapted_initial_repair ℱ hNull
    (fun _ => x.val) stronglyMeasurable_const X.path X.path_adapted (hReg.mono fun _ h => h.1) hInit
  have hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (Z ω).continuous)
      (fun t => ((hZa t).mono (ℱ.le t)).measurable)
  have hSwap := ScalarStartLaw.integral_bounded_occupation_swap (P := P)
    (X := fun r ω => Z ω r) (τ := fun _ => (⊤ : WithTop ℝ≥0)) hZm
    measurable_const hg Cg hgB T
  simp only [scalarLifetimeCutoff,WithTop.coe_lt_top,ite_true] at hSwap
  calc
    _ = ∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ),
        scalarDiffusionGenerator E.diffusion E.drift f (X.path r.toNNReal ω)) ∂P :=
      (F.reflected_timeLaw_dynkin hlu hNull x f hf hL hU T).2
    _ = ∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), g (Z ω r.toNNReal)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hReg,hZeq] with ω hR hEq
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      change scalarDiffusionGenerator E.diffusion E.drift f (X.path r.toNNReal ω) = g (Z ω r.toNNReal)
      rw [hEq r.toNNReal,hGen (hR.2 r.toNNReal)]
    _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ ω, g (Z ω r.toNNReal) ∂P := hSwap
    _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ z, g z ∂P.map (X.path r.toNNReal) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      have hm : Measurable (X.path r.toNNReal) := ((X.path_adapted _).mono (ℱ.le _)).measurable
      change (∫ ω, g (Z ω r.toNNReal) ∂P) = ∫ z, g z ∂P.map (X.path r.toNNReal)
      rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
      exact integral_congr_ae (hZeq.mono fun _ he => congrArg g (he r.toNNReal))

/-- The actual reflected upper tail satisfies the integrated equation
for every compact interior flux test. Both wall derivatives of its
lower primitive vanish, and its generator has a bounded continuous
representative. -/
theorem reflected_tail_weak_dynkin
    (hlu : l < u) (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (x : Icc l u) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hK : HasCompactSupport ψ) (hSup : tsupport ψ ⊆ Ioo l u) :
    ∃ (g : ℝ → ℝ) (Cg : ℝ≥0), Continuous g ∧ (∀ z, ‖g z‖ ≤ (Cg : ℝ)) ∧
      (∀ z, g z = E.diffusion z * deriv ψ z + E.drift z * ψ z) ∧
      ∀ T : ℝ≥0,
        let ν (t : ℝ≥0) := P.map ((F.reflected x).path t)
        (∫ z, ψ z * (ν T).real (Ici z)) - (∫ z in Iic x.val, ψ z) =
          ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ z, g z ∂ν r.toNNReal := by
  let f (y : ℝ) := ∫ z in Iic y, ψ z
  have hOut (z : ℝ) (hz : z ∉ Ioo l u) : z ∉ tsupport ψ := fun h => hz (hSup h)
  have hLeft (z : ℝ) (hz : z ≤ l) : ψ z = 0 :=
    image_eq_zero_of_notMem_tsupport (hOut z (fun h => (not_lt_of_ge hz) h.1))
  have hf : ContDiff ℝ 2 f := contDiff_integral_lowerPrimitive hψ hLeft
  have hfD : deriv f = ψ :=
    funext fun y => (hasDerivAt_integral_lowerPrimitive hψ.continuous hLeft y).deriv
  have hfDD : iteratedDeriv 2 f = deriv ψ := by rw [iteratedDeriv_succ,iteratedDeriv_one,hfD]
  have hz₁ (z : ℝ) (hz : z ∉ Icc l u) : deriv f z = 0 := by
    rw [hfD]
    exact image_eq_zero_of_notMem_tsupport (hOut z (fun h => hz (Ioo_subset_Icc_self h)))
  have hz₂ (z : ℝ) (hz : z ∉ Icc l u) : iteratedDeriv 2 f z = 0 := by
    rw [hfDD]
    exact deriv_of_notMem_tsupport (hOut z (fun h => hz (Ioo_subset_Icc_self h)))
  obtain ⟨_,_,_,_,_,g,_,hg,_,Cg,_,hgB,_,hGen⟩ :=
    E.regular.exists_bounded_generator_test l u hlu.le (subset_univ _) f hf hz₁ hz₂
  have hL : deriv f l = 0 := by rw [hfD]; exact hLeft l le_rfl
  have hU : deriv f u = 0 := by
    rw [hfD]
    exact image_eq_zero_of_notMem_tsupport (hOut u (by simp))
  refine ⟨g,Cg,hg,hgB,fun z => ?_,fun T => ?_⟩
  · rw [hGen z (mem_univ _),scalarDiffusionGenerator,hfD]
  · let ν := P.map ((F.reflected x).path T)
    let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map P ((F.reflected x).path T)
    have hψI : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hK
    have hD := F.reflected_timeLaw_forward_dynkin hlu hNull x f g hf hL hU
      hg.measurable Cg hgB (fun z _ => hGen z (mem_univ _)) T
    have hTail : (∫ z, f z ∂ν) = ∫ z, ψ z * ν.real (Ici z) :=
      integral_lowerPrimitive_eq_integral_upperTail ν ψ hψI
    change (∫ z, ψ z * ν.real (Ici z)) - f x.val = _
    rw [← hTail]
    exact hD

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
