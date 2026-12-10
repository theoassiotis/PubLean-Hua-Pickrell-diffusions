module

public import InterlacingDiffusions.Kernel.ConfluentDoobDeterminantMeasurable
public import InterlacingDiffusions.Kernel.InteriorScalarDeterminantExtension
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentDoobActualRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentLampertiEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedKMInteriorDominance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedUpperDoobPaths

/-! The Appendix 6.2 probability entrance for the actual finite mixed
scalar model, with one absorbing and one reflecting boundary. -/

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
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall} {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "OpenInterval" => Ioo l u
local notation "p" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise

/-- The actual finite mixed Lebesgue density in the physical interior
and its measurable spatial zero extension. -/
def finiteMixedConfluentScalarDensity (t : ℝ≥0) : ℝ → ℝ → ℝ :=
  if 0 < t then fun x y => (Icc l u ×ˢ OpenInterval).indicator (uncurry (p t)) (x,y) else fun _ _ => 0

local notation "d" => F.finiteMixedConfluentScalarDensity G hWall hlu hNull R D L hb hρ hNoise

theorem finiteMixedConfluentScalarDensity_eq_of_mem {t : ℝ≥0} (ht : 0 < t)
    {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ OpenInterval) : d t x y = p t x y := by
  rw [finiteMixedConfluentScalarDensity, ite_eq_left ht,
    indicator_of_mem (show (x,y) ∈ Icc l u ×ˢ OpenInterval from ⟨hx,hy⟩)]
  rfl

theorem measurable_finiteMixedConfluentScalarDensity (t : ℝ≥0) : Measurable (uncurry (d t)) := by
  classical
  by_cases ht : 0 < t
  · let V := Icc l u ×ˢ OpenInterval
    let e (q : ℝ × ℝ) : ℝ × ℝ × ℝ := ((t : ℝ),q)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hMaps : MapsTo e V (Ioi (0 : ℝ) ×ˢ (Icc l u ×ˢ Icc l u)) :=
      fun q hq => ⟨NNReal.coe_pos.mpr ht, hq.1, Ioo_subset_Icc_self hq.2⟩
    have hp : ContinuousOn (uncurry (p t)) V := by
      simpa only [e, uncurry_def, Function.comp_def, Real.toNNReal_coe] using
        (F.actualFiniteMixedDensity_continuousOn_time_start_terminal G hWall hlu hNull R D L hb hρ
          hNoise).comp he.continuousOn hMaps
    have hm : MeasurableSet V := measurableSet_Icc.prod measurableSet_Ioo
    have hZ : Measurable (V.piecewise (uncurry (p t)) (fun _ => (0 : ℝ))) :=
      hp.measurable_piecewise continuousOn_const hm
    rw [finiteMixedConfluentScalarDensity, ite_eq_left ht]
    change Measurable (V.indicator (uncurry (p t)))
    rw [← Set.piecewise_eq_indicator]
    exact hZ
  · simpa only [finiteMixedConfluentScalarDensity, ite_eq_right ht, uncurry_def] using
      (measurable_const : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)))

/-- The finite mixed interior chamber row is exactly the full ambient
determinant measure of its scalar terminal density. -/
theorem map_actualFiniteMixedUpperInteriorKernel_eq_ambientStrictDeterminantMeasure
    {n : ℕ} {t : ℝ≥0} (ht : 0 < t) (z : interiorStrictChamber OpenInterval (n+1)) :
    (F.actualFiniteMixedUpperInteriorKernel G hWall hlu hNull R D L hb hρ hNoise t z).map Subtype.val =
      ambientStrictDeterminantMeasure (d t) z.val := by
  let z' : interiorStrictChamber (insert wall OpenInterval) (n+1) :=
    ⟨z.val, z.property.1, fun i => Or.inr (z.property.2 i)⟩
  rw [F.map_actualFiniteMixedUpperInteriorKernel_eq_ambient G hWall hlu hNull R D L hb hρ hNoise ht z]
  change F.actualFiniteMixedUpperAmbientKernel G hWall hlu hNull R D L hb hρ hNoise t z'.val = _
  rw [F.actualFiniteMixedUpperAmbientKernel_apply G hWall hlu hNull R D L hb hρ hNoise ht z']
  simp only [ambientStrictDeterminantMeasure, finiteMixedConfluentScalarDensity, ite_eq_left ht]
  exact (strictChamber_withDensity_jointIndicatorDeterminant_eq measurableSet_Ioo (p t) z.val
    (fun i => Ioo_subset_Icc_self (z.property.2 i))).symm

variable {n : ℕ}
local notation "J" => interiorStrictChamber OpenInterval (n+1)
local notation "μ" => (interiorChamberReferenceMeasure (n := n+1) (volume : Measure ℝ) OpenInterval)

/-- The normalized common interior entrance for the actual finite mixed
Doob semigroup, with local start derivatives of its literal scalar density. -/
theorem finiteMixedConfluentDoob_entranceLaw_all_ranks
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
  let D₀ := (exists_scalarInteriorExhaustion R.isOpen R.ordConnected hx).some
  let F₀ := (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R hx D₀).some
  have hk : 0 < (1 : ℝ) := zero_lt_one
  have hd := F.measurable_finiteMixedConfluentScalarDensity G hWall hlu hNull R D L hb hρ hNoise
  have hDom (t : ℝ≥0) (ht : 0 < t) (z : J) :
      actualLifetimeRegularKMMeasure F₀ R hNull hx hk t z.val ≤ ambientStrictDeterminantMeasure (d t) z.val := by
    rw [← F.map_actualFiniteMixedUpperInteriorKernel_eq_ambientStrictDeterminantMeasure
      G hWall hlu hNull R D L hb hρ hNoise ht z]
    exact F.actualLifetimeRegularKMMeasure_le_map_actualFiniteMixedUpperInteriorKernel F₀ G hWall hlu
      hNull R D L hb hρ hNoise hx hk ht z
  have hJ (t : ℝ≥0) (ht : 0 < t) (y : ℝ) (hy : y ∈ OpenInterval) :
      ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => d t z y) x := by
    have hN : ∀ᶠ z in 𝓝 x, z ∈ OpenInterval := R.isOpen.mem_nhds hx
    exact (hJet t ht y hy).congr_of_eventuallyEq (hN.mono fun _ hz =>
      F.finiteMixedConfluentScalarDensity_eq_of_mem G hWall hlu hNull R D L hb hρ hNoise ht
        (Ioo_subset_Icc_self hz) hy)
  exact confluentDoob_entranceLaw_of_LampertiComparison F₀ R hNull hx hk hb hDual hx d
    (fun t _ _ _ => (hd t).of_uncurry_left) hDom h rate hh hW hJ hMeas hPos
    (fun t => measurable_strictDoobDeterminantDensity_of_scalar h rate (hd t) hMeas)

local notation "KInterior" => F.actualFiniteMixedUpperInteriorKernel (m := n+1)
  G hWall hlu hNull R D L hb hρ hNoise

/-- The actual all-time killed eigenrelation is sufficient for the
finite mixed confluent probability entrance. -/
theorem finiteMixedConfluentDoob_entranceLaw_of_killed_eigenrelation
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
  let Q := constructedBrownianDriverMeasure (Fin (n+1))
  let 𝒢 := constructedBrownianDriverFiltration (Fin (n+1))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hA,hAa,hindA,_,_,hNullA⟩ := constructedBrownianDrivers_contract (Fin (n+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+1))
  let V (i : Fin (n+1)) := (exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hA i) (hBa := hAa i) (hind := hindA i) hNullA R D L hb hρ hNoise
    (physicalWall_mem_closure (W := W))
    (fun _ hy => W.strict_side_of_mem R.ordConnected D.endpoint_outside hy)).some
  let (t : ℝ≥0) : IsSFiniteKernel (KInterior t) :=
    F.actualFiniteMixedUpperInteriorKernel_isSFinite G hWall hlu hNull R D L hb hρ hNoise t
  have hZero := F.actualFiniteMixedUpperInteriorKernel_zero (m := n+1) G hWall hlu hNull R D L hb hρ hNoise
  have hAdd := F.actualFiniteMixedUpperInteriorKernel_add G hWall hlu hNull R D L hb hρ hNoise
    hNullA hPaths hVector V
  have hRow (t : ℝ≥0) (ht : 0 < t) (z : J) :
      KInterior t z = (μ).withDensity (fun y => ENNReal.ofReal (determinantKernel (d t) z.val y.val)) := by
    let z' : interiorStrictChamber (insert wall OpenInterval) (n+1) :=
      ⟨z.val, z.property.1, fun i => Or.inr (z.property.2 i)⟩
    have he : (KInterior t z).map Subtype.val =
        ((volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber OpenInterval (n+1))).withDensity
          (fun y => ENNReal.ofReal (determinantKernel (p t) z.val y)) := by
      rw [F.map_actualFiniteMixedUpperInteriorKernel_eq_ambient G hWall hlu hNull R D L hb hρ hNoise ht z]
      exact F.actualFiniteMixedUpperAmbientKernel_apply G hWall hlu hNull R D L hb hρ hNoise ht z'
    refine (interiorMeasure_eq_withDensity_of_map isOpen_Ioo (KInterior t z) _ he).trans ?_
    congr 1
    funext y
    apply congrArg ENNReal.ofReal
    unfold determinantKernel
    congr 1
    ext i j
    exact (F.finiteMixedConfluentScalarDensity_eq_of_mem G hWall hlu hNull R D L hb hρ hNoise ht
      (Ioo_subset_Icc_self (z.property.2 i)) (y.property.2 j)).symm
  obtain ⟨hMarkov,hCK⟩ := strictDoobDeterminantSemigroup_of_actualRows d h rate μ KInterior
    (fun t _ => F.measurable_finiteMixedConfluentScalarDensity G hWall hlu hNull R D L hb hρ hNoise t)
    hMeas hPos hZero hAdd hRow hEigen
  exact F.finiteMixedConfluentDoob_entranceLaw_all_ranks G hWall hlu hNull R D L hb hρ hNoise
    hDual hx h rate hh hW hJet hMeas hPos hMarkov hCK

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
