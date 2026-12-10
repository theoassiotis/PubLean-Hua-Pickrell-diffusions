module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobComparison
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
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

variable {I : Set ℝ} {isLower : Bool} {wall : ℝ} {n : ℕ} {ι : Type*}
  (W : ScalarOneWallExhaustion I isLower wall)
  (w : InterlacingWallIndices ι (Fin (n+1)))

local notation "J" => oneWallComparisonDomain I isLower

/-- Forget the impossible exterior physical supports of X. On this
branch all active X regulators refer to actual Y ranks. The coefficient
extension agrees with the original equation on the physical interval. -/
def SuppliedOneWallRankedReflectedPrefix.toFullyRankedComparison
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
    {σ b σ' b' : ℝ → ℝ} {J₀ : Set ℝ}
    {X : ℝ≥0 → Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ} {r : Ω → ℝ≥0}
    (U : SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind σ b w isLower wall X Y r)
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
    · simp [physicalLower,hLower i] at hPhys
    · exact he
  upper_rank i := (U.upper_support i).mono fun _ h => h.mono fun _ he => by
    rcases he with ⟨hPhys,_⟩ | he
    · simp [physicalUpper,hUpper i] at hPhys
    · exact he

include W in
/-- The original upper paths have the same joint law with their lower
inputs and Brownian drivers if the full input laws agree. The reflecting
lower row may visit the physical endpoint. -/
theorem suppliedFullyRankedOneWall_pair_joint_identDistrib_of_ae_continuous
    [Fintype ι] [Nonempty ι]
    (hLower : ∀ i, w.lower i ≠ none) (hUpperRank : ∀ i, w.upper i ≠ none)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r → (Real.sqrt (a s)-Real.sqrt (a r))^2 ≤ ρ |s-r|)
    (x : ι → ℝ) (fallback : Fin (n+1) → ℝ)
    (hXstart : ∀ i, x i ∈ insert wall I) (hFallbackI : ∀ j, fallback j ∈ I)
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
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ insert wall I) ∧ (∀ i, X t ω i ∈ insert wall I) ∧
        (∀ i k, (w).lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, (w).upper i = some k → X t ω i ≤ Y t ω k))
    (hGeo' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ insert wall I) ∧ (∀ i, X' t ω i ∈ insert wall I) ∧
        (∀ i k, (w).lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, (w).upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b w isLower wall X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedOneWallRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      (fun r => Real.sqrt (2*a r)) b w isLower wall X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (Wread ω,fun t => (X t ω,Y t ω)))
      (fun ω => (Wread' ω,fun t => (X' t ω,Y' t ω))) P Q := by
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hJ := insertWall_subset_oneWallComparisonDomain W
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (isOpen_oneWallComparisonDomain (I := I) (isLower := isLower))
    (ordConnected_oneWallComparisonDomain (I := I) (isLower := isLower))
    (hJ (mem_insert wall I))
  obtain ⟨Dcap⟩ := SuppliedLiveLowerCharts.exists_charts E
    (fun i => hJ (hXstart i)) (fun j => hJ (mem_insert_of_mem wall (hFallbackI j)))
    hFallbackStrict hFallbackL hFallbackU
  obtain ⟨hc,hLip,hMod⟩ := oneWallComparison_coefficients W R D L hb hρ hNoise
  let clamp := oneWallComparisonClamp isLower wall
  let σ (r : ℝ) := Real.sqrt (2*a (clamp r))
  have hσEq : EqOn (fun r => Real.sqrt (2*a r)) σ (insert wall I) :=
    fun _ hr => congrArg (fun r => Real.sqrt (2*a r)) (oneWallComparisonClamp_eq_of_mem hr hSide).symm
  have hbEq : EqOn b (b ∘ clamp) (insert wall I) :=
    fun _ hr => congrArg b (oneWallComparisonClamp_eq_of_mem hr hSide).symm
  exact Dcap.supplied_live_pair_joint_identDistrib_of_ae_continuousNoise
    hc L 2 hLip hρ hMod hB hBa hind hB' hB'a hind' hNull hNull' driver Wread Wread' hW hW'
    Y Y' hYA hYA' hYC hYC' hLaw X X' hXA hXA' hXC hXC' hx hx'
    (hGeo.mono fun _ h t => ⟨(h t).1,fun k => hJ ((h t).2.1 k),(h t).2.2.2⟩)
    (hGeo'.mono fun _ h t => ⟨(h t).1,fun k => hJ ((h t).2.1 k),fun i => hJ ((h t).2.2.1 i),(h t).2.2.2⟩)
    (fun T => (hUpper T).map fun U =>
      U.toFullyRankedComparison w (hGeo.mono fun _ h t _ => (h t).2.2.1) hσEq hbEq hLower hUpperRank)
    (fun T => (hUpper' T).map fun U =>
      U.toFullyRankedComparison w (hGeo'.mono fun _ h t _ => (h t).2.2.1) hσEq hbEq hLower hUpperRank)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
