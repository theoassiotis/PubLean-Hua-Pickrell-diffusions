module

public import InterlacingDiffusions.Kernel.ConfluentDoobDeterminantMeasurable
public import InterlacingDiffusions.Kernel.InteriorScalarDeterminantExtension
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentLampertiEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentPhysicalInteriorKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularKMInteriorDominance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperSemigroup

/-! The Appendix 6.2 probability entrance for the actual one-wall scalar
kernel, with the printed local start derivatives. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (u v : I)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk

/-- The literal one-wall Lebesgue density, with the existing spatial
zero extension and a zero value for the unused time-zero density. -/
def oneWallConfluentScalarDensity (t : ℝ≥0) : ℝ → ℝ → ℝ :=
  if 0 < t then F.upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v t else fun _ _ => 0

local notation "d" => F.oneWallConfluentScalarDensity G R D hNull hc hk L hb hρ hNoise u v

theorem oneWallConfluentScalarDensity_eq_of_mem {t : ℝ≥0} (ht : 0 < t)
    {x y : ℝ} (hx : x ∈ insert wall I) (hy : y ∈ I) : d t x y = p t u v x y := by
  rw [oneWallConfluentScalarDensity, ite_eq_left ht, F.upperScalarDensity_apply_of_mem
    G R D hNull hc hk L hb hρ hNoise u v t hx hy]

variable (q₀ : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤
      else scalarFellerLowerN a b I c k q₀ = ⊤))

include q₀ huv hEnd in
theorem measurable_oneWallConfluentScalarDensity (t : ℝ≥0) : Measurable (uncurry (d t)) := by
  by_cases ht : 0 < t
  · simpa only [oneWallConfluentScalarDensity, ite_eq_left ht] using
      F.measurable_upperScalarDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht
  · simpa only [oneWallConfluentScalarDensity, ite_eq_right ht, uncurry_def] using
      (measurable_const : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)))

include q₀ huv hEnd in
/-- The full-line determinant readout is exactly the mapped actual
one-wall chamber row. Its terminal density is supported in the interior. -/
theorem map_actualOneWallUpperKernel_eq_ambientStrictDeterminantMeasure
    {n : ℕ} {t : ℝ≥0} (ht : 0 < t) (z : interiorStrictChamber (insert wall I) n) :
    (F.actualOneWallUpperKernel G R D hNull hc hk L hb hρ hNoise u v t z).map Subtype.val =
      ambientStrictDeterminantMeasure (d t) z.val := by
  rw [F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht z]
  simp only [ambientStrictDeterminantMeasure, oneWallConfluentScalarDensity, ite_eq_left ht]
  exact (strictChamber_withDensity_jointIndicatorDeterminant_eq R.isOpen.measurableSet
    (p t u v) z.val z.property.2).symm

variable {n : ℕ}
local notation "J" => interiorStrictChamber I (n+1)
local notation "μ" => (interiorChamberReferenceMeasure (n := n+1) (volume : Measure ℝ) I)

include q₀ huv hEnd in
/-- The actual one-wall strict Doob rows have the normalized confluent
probability entrance at every positive rank. The start jets are for
the literal scalar density in the interior, as in Appendix 6.2. -/
theorem oneWallConfluentDoob_entranceLaw_all_ranks
    {C : ℝ≥0} (hDual : LipschitzOnWith C (fun z => deriv a z-b z) I)
    {x : ℝ} (hx : x ∈ I) (h : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => p t u v z y) x)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val) :
    letI : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
    let K := fun t => densityKernel μ (strictDoobDeterminantDensity (I := I) d h rate t)
    let ν := confluentDoobDeterminantMeasure μ d h rate x
    (∀ t > 0, IsMarkovKernel (K t)) →
    (∀ s t, 0 < s → 0 < t → K t ∘ₖ K s = K (s+t)) →
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw K ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  let F₀ := (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R hc E).some
  have hdm := F.measurable_oneWallConfluentScalarDensity G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd
  have hDom (t : ℝ≥0) (ht : 0 < t) (z : J) :
      actualLifetimeRegularKMMeasure F₀ R hNull hc hk t z.val ≤ ambientStrictDeterminantMeasure (d t) z.val := by
    let z' : interiorStrictChamber (insert wall I) (n+1) :=
      ⟨z.val, z.property.1, fun i => Or.inr (z.property.2 i)⟩
    have he := F.map_actualOneWallUpperKernel_eq_ambientStrictDeterminantMeasure G R D hNull hc hk
      L hb hρ hNoise u v q₀ huv hEnd ht z'
    rw [← he]
    exact F.actualLifetimeRegularKMMeasure_le_map_actualOneWallUpperKernel F₀ G R D hNull hc hk
      L hb hρ hNoise u v q₀ huv hEnd ht z
  have hJ (t : ℝ≥0) (ht : 0 < t) (y : ℝ) (hy : y ∈ I) :
      ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => d t z y) x := by
    have hN : ∀ᶠ z in 𝓝 x, z ∈ I := R.isOpen.mem_nhds hx
    exact (hJet t ht y hy).congr_of_eventuallyEq (hN.mono fun _ hz =>
      F.oneWallConfluentScalarDensity_eq_of_mem G R D hNull hc hk L hb hρ hNoise u v ht (Or.inr hz) hy)
  exact confluentDoob_entranceLaw_of_LampertiComparison F₀ R hNull hc hk hb hDual hx d
    (fun t _ _ _ => (hdm t).of_uncurry_left) hDom h rate hh hW hJ hMeas hPos
    (fun t => measurable_strictDoobDeterminantDensity_of_scalar h rate (hdm t) hMeas)

local notation "hSub" => subset_insert wall I
local notation "KPhysical" => F.actualOneWallUpperKernel (m := n+1) G R D hNull hc hk L hb hρ hNoise u v

/-- The actual collision-killed one-wall semigroup on its strict interior
observation carrier. Its time-zero row is the identity. -/
def oneWallConfluentKilledKernel (t : ℝ≥0) : Kernel J J :=
  physicalInteriorChamberKernel R.isOpen (R.isOpen.measurableSet.insert wall) hSub (KPhysical t)

local notation "KInterior" => F.oneWallConfluentKilledKernel (n := n) G R D hNull hc hk L hb hρ hNoise u v

include q₀ huv hEnd in
/-- The source's all-time killed eigenrelation supplies both strict Doob
semigroup premises for the actual one-wall entrance. -/
theorem oneWallConfluentDoob_entranceLaw_of_killed_eigenrelation
    {C : ℝ≥0} (hDual : LipschitzOnWith C (fun z => deriv a z-b z) I)
    {x : ℝ} (hx : x ∈ I) (h : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => p t u v z y) x)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val)
    (hEigen : ∀ t z, (∫⁻ y, ENNReal.ofReal (evaluationDeterminant h y.val) ∂(KInterior t z)) =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h z.val)) :
    letI : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
    let K := fun t => densityKernel μ (strictDoobDeterminantDensity (I := I) d h rate t)
    let ν := confluentDoobDeterminantMeasure μ d h rate x
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw K ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  let : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  let f (t : ℝ≥0) (z : J) (y : Fin (n+1) → ℝ) := ENNReal.ofReal (determinantKernel (p t u v) z.val y)
  have hMap (t : ℝ≥0) (ht : 0 < t) (z : J) :
      (KPhysical t (physicalInteriorChamberInclusion hSub z)).map Subtype.val =
        ((volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))).withDensity (f t z) :=
    F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht _
  have hZero := F.actualOneWallUpperKernel_zero (m := n+1) G R D hNull hc hk L hb hρ hNoise u v
  have hAdd := F.actualOneWallUpperKernel_add (n := n) G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd
  obtain ⟨hKZero,hKAdd⟩ := physicalInteriorChamberKernel_semigroup R.isOpen
    (R.isOpen.measurableSet.insert wall) hSub KPhysical hZero hAdd f hMap
  let (t : ℝ≥0) : IsFiniteKernel (KPhysical t) := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [hZero]
      infer_instance
    exact ⟨⟨1, ENNReal.one_lt_top, fun z => (F.actualOneWallUpperKernel_properties G R D hNull hc hk
      L hb hρ hNoise u v q₀ huv hEnd ht z).2⟩⟩
  let (t : ℝ≥0) : IsFiniteKernel (KInterior t) :=
    physicalInteriorChamberKernel_isFinite R.isOpen (R.isOpen.measurableSet.insert wall) hSub (KPhysical t)
  have hRow (t : ℝ≥0) (ht : 0 < t) (z : J) :
      KInterior t z = (μ).withDensity (fun y => ENNReal.ofReal (determinantKernel (d t) z.val y.val)) := by
    rw [oneWallConfluentKilledKernel, physicalInteriorChamberKernel_density_of_map R.isOpen
      (R.isOpen.measurableSet.insert wall) hSub (KPhysical t) z (f t z) (hMap t ht z)]
    congr 1
    funext y
    apply congrArg ENNReal.ofReal
    unfold determinantKernel
    congr 1
    ext i j
    exact (F.oneWallConfluentScalarDensity_eq_of_mem G R D hNull hc hk L hb hρ hNoise u v ht
      (Or.inr (z.property.2 i)) (y.property.2 j)).symm
  obtain ⟨hMarkov,hCK⟩ := strictDoobDeterminantSemigroup_of_actualRows d h rate μ KInterior
    (fun t _ => F.measurable_oneWallConfluentScalarDensity G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd t)
    hMeas hPos hKZero hKAdd hRow hEigen
  exact F.oneWallConfluentDoob_entranceLaw_all_ranks G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd
    hDual hx h rate hh hW hJet hMeas hPos hMarkov hCK

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
