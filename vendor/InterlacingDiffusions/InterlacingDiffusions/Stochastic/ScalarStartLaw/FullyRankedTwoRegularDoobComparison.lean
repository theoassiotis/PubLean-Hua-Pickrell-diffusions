module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularDoobComparison
public import InterlacingDiffusions.Stochastic.PrefixCoefficientCongruence
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! Supplied moving-wall equations in which both upper regulators refer
to genuine lower ranks. The lower row may touch the regular endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage
open OneWallRegularTwoLevelStage ScalarStartLaw

variable {l u : ℝ} {n : ℕ} {ι : Type*}
  (w : InterlacingWallIndices ι (Fin (n+1)))

/-- Forget the impossible exterior physical supports of X. On this
branch all active X regulators refer to actual Y ranks. The coefficient
extension agrees with the original equation on the physical interval. -/
def SuppliedTwoRegularRankedReflectedPrefix.toFullyRankedComparison
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
    {σ b σ' b' : ℝ → ℝ} {J₀ : Set ℝ}
    {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ} {r : Ω → ℝ≥0}
    (U : SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind σ b w l u X Y r)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, X t ω i ∈ J₀)
    (hσ : EqOn σ σ' J₀) (hb : EqOn b b' J₀)
    (hLower : ∀ i, w.lower i ≠ none) (hUpper : ∀ i, w.upper i ≠ none) :
    SuppliedRankedReflectedPrefix P B hB ℱ hBa hind σ' b' w X Y r where
  lower := U.lower
  upper := U.upper
  equation i :=
    let hDom := (hX.and U.path_eq).mono fun ω h t ht => (h.2 t ht i).symm ▸ h.1 t ht i
    (U.equation i).congrCoefficients σ' b'
      (hDom.mono fun ω h t ht => hσ (h t ht)) (hDom.mono fun ω h t ht => hb (h t ht))
  path_eq := U.path_eq
  lower_rank i := (U.lower_support i).mono fun _ h => h.mono fun _ he => by
    rcases he with ⟨hPhys,_⟩ | he
    · exact (hLower i hPhys).elim
    · exact he
  upper_rank i := (U.upper_support i).mono fun _ h => h.mono fun _ he => by
    rcases he with ⟨hPhys,_⟩ | he
    · exact (hUpper i hPhys).elim
    · exact he

/-- The original upper paths have the same joint law with their lower
inputs and Brownian drivers if the full input laws agree. The reflecting
lower row may visit the physical endpoint. -/
theorem suppliedFullyRankedTwoRegular_pair_joint_identDistrib_of_ae_continuous
    [Fintype ι] [Nonempty ι]
    (hLower : ∀ i, w.lower i ≠ none) (hUpperRank : ∀ i, w.upper i ≠ none)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (x : ι → ℝ) (fallback : Fin (n+1) → ℝ)
    (hFallbackStrict : StrictMono fallback)
    (hFallbackL : ∀ i j, (w).lower i = some j → fallback j ≤ x i)
    (hFallbackU : ∀ i j, (w).upper i = some j → x i ≤ fallback j)
    {Ω Ω' δ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {B : ι → ℝ≥0 → Ω → ℝ} {B' : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hB' : ∀ i, IsBrownianReal (B' i) Q) (hB'a : ∀ i, StronglyAdapted 𝒢 (B' i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (𝒢 s) Q)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (driver : ι → ℝ≥0 → δ) (Wread : Ω → δ → ℝ) (Wread' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, Wread ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, Wread' ω (driver i t) = B' i t ω)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (Y' : ℝ≥0 → Ω' → Fin (n+1) → ℝ)
    (hYA : StronglyAdapted ℱ Y) (hYA' : StronglyAdapted 𝒢 Y')
    (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hYC' : ∀ᵐ ω ∂Q, Continuous (fun t => Y' t ω))
    (hLaw : IdentDistrib (fun ω => (Wread ω,fun t => Y t ω))
      (fun ω => (Wread' ω,fun t => Y' t ω)) P Q)
    (X : ℝ≥0 → Ω → ι → ℝ) (X' : ℝ≥0 → Ω' → ι → ℝ)
    (hXA : StronglyAdapted ℱ X) (hXA' : StronglyAdapted 𝒢 X')
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXC' : ∀ᵐ ω ∂Q, Continuous (fun t => X' t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i) (hx' : ∀ᵐ ω ∂Q, ∀ i, X' 0 ω i = x i)
    (hGeo : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ Icc l u) ∧ (∀ i, X t ω i ∈ Icc l u) ∧
        (∀ i k, (w).lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, (w).upper i = some k → X t ω i ≤ Y t ω k))
    (hGeo' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ Icc l u) ∧ (∀ i, X' t ω i ∈ Icc l u) ∧
        (∀ i k, (w).lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, (w).upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w l u X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedTwoRegularRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      (fun r => Real.sqrt (2*a r)) b w l u X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (Wread ω,fun t => (X t ω,Y t ω)))
      (fun ω => (Wread' ω,fun t => (X' t ω,Y' t ω))) P Q := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (I := (univ : Set ℝ))
    isOpen_univ ordConnected_univ (mem_univ l)
  obtain ⟨Dcap⟩ := SuppliedLiveLowerCharts.exists_charts E
    (fun i => mem_univ (x i)) (fun j => mem_univ (fallback j)) hFallbackStrict hFallbackL hFallbackU
  let σ (v : ℝ) := Real.sqrt (2*a v)
  let σ' := retractCoefficient σ l u hlu.le
  let b' := retractCoefficient b l u hlu.le
  obtain ⟨K,hbC,hσ,hN⟩ := exists_closed_coefficients R hlu Dₗ Dᵤ L hb
  have hσC : ContinuousOn σ' univ := (retractCoefficient_uniformContinuous hlu.le hσ).continuous.continuousOn
  have hbL : LipschitzOnWith L b' univ :=
    (lipschitzWith_retractCoefficient_of_lipschitzOnWith hlu.le hbC).lipschitzOnWith
  have hσEq : EqOn σ σ' (Icc l u) := fun _ hv => (retractCoefficient_eq hlu.le hv).symm
  have hbEq : EqOn b b' (Icc l u) := fun _ hv => (retractCoefficient_eq hlu.le hv).symm
  have hNoise (s : ℝ) (_hs : s ∈ univ) (r : ℝ) (_hr : r ∈ univ) (hne : s ≠ r) :
      (σ' s - σ' r)^2 ≤ (K : ℝ)*|s-r| :=
    yw_bound_retractCoefficient hlu.le scalarLinearYWModulus K (fun x hx y hy _ => hN x hx y hy) hne
  exact Dcap.supplied_live_pair_joint_identDistrib_of_ae_continuousNoise
    hσC L K hbL scalarLinearYWModulus hNoise
    hB hBa hind hB' hB'a hind' hNull hNull' driver Wread Wread' hW hW'
    Y Y' hYA hYA' hYC hYC' hLaw X X' hXA hXA' hXC hXC' hx hx'
    (hGeo.mono fun _ h t => ⟨(h t).1,fun _ => mem_univ _,(h t).2.2.2⟩)
    (hGeo'.mono fun _ h t => ⟨(h t).1,fun _ => mem_univ _,fun _ => mem_univ _,(h t).2.2.2⟩)
    (fun T => (hUpper T).map fun U =>
      U.toFullyRankedComparison w (hGeo.mono fun _ h t _ => (h t).2.2.1) hσEq hbEq hLower hUpperRank)
    (fun T => (hUpper' T).map fun U =>
      U.toFullyRankedComparison w (hGeo'.mono fun _ h t _ => (h t).2.2.1) hσEq hbEq hLower hUpperRank)

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
