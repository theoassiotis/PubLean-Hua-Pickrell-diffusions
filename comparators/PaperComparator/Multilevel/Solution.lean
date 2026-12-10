module

public import PaperComparator.Multilevel.Objects
import HuaPickrell.CayleyCUE

public section

open HuaPickrell HuaPickrell.Cayley HuaPickrell.Multilevel
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon
namespace HuaPickrellComparator.Multilevel

theorem proposition61 (s : ℂ) (N : ℕ)
    (ν : Measure (GTInteriorRow (univ : Set ℝ) N)) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (hμ : @IsProbabilityMeasure Ω mΩ μ),
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hμ
    ∃ (ℱ : Filtration Time mΩ) (B : ∀ n, Fin (n + 1) → Time → Ω → ℝ)
      (hB : ∀ n i, IsBrownianReal (B n i) μ) (hBa : ∀ n i, StronglyAdapted ℱ (B n i))
      (hind : ∀ n i r t, r ≤ t →
        Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ)
      (ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n) (z : ∀ n, GTInteriorRow (univ : Set ℝ) n) (X : GTReferenceFamily μ ℱ),
      (∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A) ∧
      (∀ n, Measurable[ℱ 0] (ξ n)) ∧
      (μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
        ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j + 1)) N) ∧
      iIndepFun (fun (i : HPArrayDriverIndex N) ω t => B i.1.val i.2 t ω) μ ∧
      IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
        (fun ω (i : HPArrayDriverIndex N) t => B i.1.val i.2 t ω) μ ∧
      GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        ξ (rowCoefficients s) N a (drift s 1) X.raw X.lowerPush X.upperPush ∧
      paperEquation15 (hB := hB) (hBa := hBa) (hind := hind) s N X.raw X.lowerPush X.upperPush ∧
      HasHPMultilevelLaws μ s N z ν X.raw (fun n t => ((X n).adapted t).mono (ℱ.le t)) := HuaPickrell.Multilevel.exists_hp_reflected_equation15_from_top_law s N ν

theorem equation18 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (s : ℂ) (D : BrownianBasis n Ω μ) (x : Chamber n)
    (X : Time → Ω → Chamber n) (h : IsHPSolution s D x X) :
    IsItôTrajectory D (fun i θ => θ i) (fun i θ => angleNoise (θ i))
      (angleDrift s n) (angles x) (fun t ω => angles (X t ω)) := HuaPickrell.Cayley.angles_ito_of_isHPSolution s D x X h

theorem cue_density (k : ℕ) :
    (paperCUEAngleLaw k : Measure (AngleChamber (k+1))).map Subtype.val =
      ((volume : Measure (Fin (k+1) → ℝ)).restrict (orderedCut (k+1))).withDensity
        (fun θ => (cueAngleNormalizer (k+1))⁻¹ * ENNReal.ofReal (cueAngleWeight θ)) := HuaPickrell.Cayley.cueAngleLaw_density k

theorem cue_invariant (k : ℕ) :
    IsInvariant (angleSemigroup (canonicalFiniteFamily 0 k)) (paperCUEAngleLaw k) := HuaPickrell.Cayley.cueAngleLaw_invariant k

theorem cue_gibbs_coherence (N : ℕ) :
    (paperCUEGibbsLaw (N+1)).map Prod.snd = paperCUEGibbsLaw N := HuaPickrell.Cayley.cueGibbsLaw_dropTop N

theorem cue_gibbs_evolution (N : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (hμ : @IsProbabilityMeasure Ω mΩ μ),
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hμ
    ∃ (ℱ : Filtration Time mΩ) (B : ∀ n, Fin (n+1) → Time → Ω → ℝ)
      (hB : ∀ n i, IsBrownianReal (B n i) μ) (hBa : ∀ n i, StronglyAdapted ℱ (B n i))
      (hind : ∀ n i r t, r ≤ t → Indep
        (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ)
      (X : GTReferenceFamily μ ℱ),
      iIndepFun (fun (i : HPArrayDriverIndex N) ω t => B i.1.val i.2 t ω) μ ∧
      paperEquation15 (hB := hB) (hBa := hBa) (hind := hind) 0 N X.raw X.lowerPush X.upperPush ∧
      ∀ t : Time,
        let Y := fun n t ω => angle ∘ X.raw n t ω
        μ.map (fun ω => (Y N t ω, lowerRowsAt Y t N ω)) = paperCUEGibbsLaw N := HuaPickrell.Cayley.exists_cueGibbs_evolution N

end HuaPickrellComparator.Multilevel
