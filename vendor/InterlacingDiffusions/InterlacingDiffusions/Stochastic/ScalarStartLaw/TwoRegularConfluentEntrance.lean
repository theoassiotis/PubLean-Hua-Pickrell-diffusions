module

public import InterlacingDiffusions.Kernel.ConfluentDoobDeterminantMeasurable
public import InterlacingDiffusions.Kernel.InteriorScalarDeterminantExtension
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentLampertiEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentPhysicalInteriorKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularKMInteriorDominance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperSemigroup

/-! The Appendix 6.2 probability entrance for the actual kernel with
two physical reflecting boundaries. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "OpenInterval" => Ioo l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R

/-- The literal two-wall Lebesgue density at positive time, with zero
extension outside the physical terminal interval. -/
def twoRegularConfluentScalarDensity (t : ℝ≥0) : ℝ → ℝ → ℝ :=
  if 0 < t then F.twoRegularUpperScalarDensity hlu hNull L hb R t else fun _ _ => 0

local notation "d" => F.twoRegularConfluentScalarDensity hlu hNull L hb R

theorem twoRegularConfluentScalarDensity_eq_of_mem {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) {y : ℝ} (hy : y ∈ OpenInterval) : d t x y = p t x y := by
  rw [twoRegularConfluentScalarDensity, ite_eq_left ht, twoRegularUpperScalarDensity, indicator_of_mem hy]

theorem measurable_twoRegularConfluentScalarDensity (t : ℝ≥0) : Measurable (uncurry (d t)) := by
  by_cases ht : 0 < t
  · simpa only [twoRegularConfluentScalarDensity, ite_eq_left ht] using
      F.measurable_twoRegularUpperScalarDensity hlu hNull L hb R ht
  · simpa only [twoRegularConfluentScalarDensity, ite_eq_right ht, uncurry_def] using
      (measurable_const : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)))

/-- The existing mapped two-wall row is precisely the full ambient
determinant measure of the literal terminal zero extension. -/
theorem map_actualTwoRegularUpperKernel_eq_ambientStrictDeterminantMeasure
    {n : ℕ} {t : ℝ≥0} (ht : 0 < t) (z : interiorStrictChamber (Icc l u) n) :
    (F.actualTwoRegularUpperKernel hlu hNull L hb R t z).map Subtype.val =
      ambientStrictDeterminantMeasure (d t) z.val := by
  rw [F.map_actualTwoRegularUpperKernel_pos hlu hNull L hb R ht z]
  simp only [ambientStrictDeterminantMeasure, twoRegularConfluentScalarDensity, ite_eq_left ht]
  exact (strictChamber_withDensity_terminalIndicatorDeterminant_eq
    (I := OpenInterval) measurableSet_Ioo (p t) z.val).symm

variable {n : ℕ}
local notation "J" => interiorStrictChamber OpenInterval (n+1)
local notation "μ" => (interiorChamberReferenceMeasure (n := n+1) (volume : Measure ℝ) OpenInterval)

/-- The normalized common interior entrance for the actual two-wall Doob
semigroup, retaining the original scalar start derivatives of the source. -/
theorem twoRegularConfluentDoob_entranceLaw_all_ranks
    {C : ℝ≥0} (hDual : LipschitzOnWith C (fun z => deriv a z-b z) OpenInterval)
    {x : ℝ} (hx : x ∈ OpenInterval) (h : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ OpenInterval, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => p t z y) x)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val) :
    letI : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume isOpen_Ioo
    let K := fun t => densityKernel μ (strictDoobDeterminantDensity (I := OpenInterval) d h rate t)
    let ν := confluentDoobDeterminantMeasure μ d h rate x
    (∀ t > 0, IsMarkovKernel (K t)) →
    (∀ s t, 0 < s → 0 < t → K t ∘ₖ K s = K (s+t)) →
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw K ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  let D := (exists_scalarInteriorExhaustion R.isOpen R.ordConnected hx).some
  let G := (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R hx D).some
  have hk : 0 < (1 : ℝ) := zero_lt_one
  have hd := F.measurable_twoRegularConfluentScalarDensity hlu hNull L hb R
  have hDom (t : ℝ≥0) (ht : 0 < t) (z : J) :
      actualLifetimeRegularKMMeasure G R hNull hx hk t z.val ≤ ambientStrictDeterminantMeasure (d t) z.val := by
    let z' : interiorStrictChamber (Icc l u) (n+1) :=
      ⟨z.val, z.property.1, fun i => Ioo_subset_Icc_self (z.property.2 i)⟩
    have he := F.map_actualTwoRegularUpperKernel_eq_ambientStrictDeterminantMeasure hlu hNull L hb R ht z'
    rw [← he]
    exact F.actualLifetimeRegularKMMeasure_le_map_actualTwoRegularUpperKernel G hlu hNull L hb R hx hk ht z
  have hJ (t : ℝ≥0) (ht : 0 < t) (y : ℝ) (hy : y ∈ OpenInterval) :
      ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => d t z y) x := by
    simpa only [F.twoRegularConfluentScalarDensity_eq_of_mem hlu hNull L hb R ht _ hy] using hJet t ht y hy
  exact confluentDoob_entranceLaw_of_LampertiComparison G R hNull hx hk hb hDual hx d
    (fun t _ _ _ => (hd t).of_uncurry_left) hDom h rate hh hW hJ hMeas hPos
    (fun t => measurable_strictDoobDeterminantDensity_of_scalar h rate (hd t) hMeas)

local notation "KPhysical" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hb R

/-- The actual collision-killed two-wall semigroup observed at strict
interior positions, with the identity as its time-zero row. -/
def twoRegularConfluentKilledKernel (t : ℝ≥0) : Kernel J J :=
  physicalInteriorChamberKernel isOpen_Ioo measurableSet_Icc Ioo_subset_Icc_self (KPhysical t)

local notation "KInterior" => F.twoRegularConfluentKilledKernel (n := n) hlu hNull L hb R

/-- The actual killed eigenrelation discharges the two strict Doob
semigroup premises for the two-regular Appendix 6.2 entrance. -/
theorem twoRegularConfluentDoob_entranceLaw_of_killed_eigenrelation
    {C : ℝ≥0} (hDual : LipschitzOnWith C (fun z => deriv a z-b z) OpenInterval)
    {x : ℝ} (hx : x ∈ OpenInterval) (h : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (h j) x) (hW : derivativeDeterminant h x ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ OpenInterval, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => p t z y) x)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val)
    (hEigen : ∀ t z, (∫⁻ y, ENNReal.ofReal (evaluationDeterminant h y.val) ∂(KInterior t z)) =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h z.val)) :
    letI : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume isOpen_Ioo
    let K := fun t => densityKernel μ (strictDoobDeterminantDensity (I := OpenInterval) d h rate t)
    let ν := confluentDoobDeterminantMeasure μ d h rate x
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw K ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  let : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume isOpen_Ioo
  let f (t : ℝ≥0) (z : J) (y : Fin (n+1) → ℝ) := ENNReal.ofReal (determinantKernel (p t) z.val y)
  have hMap (t : ℝ≥0) (ht : 0 < t) (z : J) :
      (KPhysical t (physicalInteriorChamberInclusion Ioo_subset_Icc_self z)).map Subtype.val =
        ((volume : Measure (Fin (n+1) → ℝ)).restrict
          (interiorStrictChamber OpenInterval (n+1))).withDensity (f t z) :=
    F.map_actualTwoRegularUpperKernel_pos hlu hNull L hb R ht _
  have hZero := F.actualTwoRegularUpperKernel_zero (m := n+1) hlu hNull L hb R
  have hAdd := F.actualTwoRegularUpperKernel_add (n := n) hlu hNull L hb R
  obtain ⟨hKZero,hKAdd⟩ := physicalInteriorChamberKernel_semigroup isOpen_Ioo measurableSet_Icc
    Ioo_subset_Icc_self KPhysical hZero hAdd f hMap
  let (t : ℝ≥0) : IsFiniteKernel (KPhysical t) := F.actualTwoRegularUpperKernel_isFinite hlu hNull L hb R t
  let (t : ℝ≥0) : IsFiniteKernel (KInterior t) := physicalInteriorChamberKernel_isFinite
    isOpen_Ioo measurableSet_Icc Ioo_subset_Icc_self (KPhysical t)
  have hRow (t : ℝ≥0) (ht : 0 < t) (z : J) :
      KInterior t z = (μ).withDensity (fun y => ENNReal.ofReal (determinantKernel (d t) z.val y.val)) := by
    rw [twoRegularConfluentKilledKernel, physicalInteriorChamberKernel_density_of_map isOpen_Ioo
      measurableSet_Icc Ioo_subset_Icc_self (KPhysical t) z (f t z) (hMap t ht z)]
    congr 1
    funext y
    apply congrArg ENNReal.ofReal
    unfold determinantKernel
    congr 1
    ext i j
    exact (F.twoRegularConfluentScalarDensity_eq_of_mem hlu hNull L hb R ht _ (y.property.2 j)).symm
  obtain ⟨hMarkov,hCK⟩ := strictDoobDeterminantSemigroup_of_actualRows d h rate μ KInterior
    (fun t _ => F.measurable_twoRegularConfluentScalarDensity hlu hNull L hb R t)
    hMeas hPos hKZero hKAdd hRow hEigen
  exact F.twoRegularConfluentDoob_entranceLaw_all_ranks hlu hNull L hb R hDual hx h rate
    hh hW hJet hMeas hPos hMarkov hCK

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
