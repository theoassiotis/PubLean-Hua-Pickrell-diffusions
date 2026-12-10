module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedScalarRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallUpperKilledCarrierReference

/-! The finite mixed upper Doob path remains strictly ordered and
avoids its killing endpoint simultaneously at all times. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)



variable {n : ℕ}
local notation "I" => Ioo l u
local notation "Row" => Fin (n+1) → ℝ
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+1)
local notation "Ki" => actualFiniteMixedUpperInteriorKernel (m := n+1)
  F G hWall hlu hNull R D L hb hρ hNoise
local notation "Ka" => actualFiniteMixedUpperAmbientKernel (n := n)
  F G hWall hlu hNull R D L hb hρ hNoise
local notation "d" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {A' : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
  {hA : ∀ i, IsBrownianReal (A' i) Q} {hAa : ∀ i, StronglyAdapted 𝒢 (A' i)}
  {hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A' i t ω-A' i s ω) inferInstance) (𝒢 s) Q}
  (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
  (hPaths : iIndepFun (fun i ω t => A' i t ω) Q)
  (hVector : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω i => A' i t ω-A' i s ω) inferInstance) (𝒢 s) Q)
  (V : ∀ i, OneWallLifetimeKernelFamily a b W (hA i) 𝒢 (hAa i) (hindA i))

include hNullA hPaths hVector in
theorem finiteMixedUpperKilledCarrierReference (x : Xi) :
    let xw := regularInteriorUpperInclusion (wall := wall) x
    let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨xw.val i,xw.property.2 i⟩
    OneWallUpperKilledCarrierReference Q 𝒢 wall x Ki (oneWallUpperVectorPath V z)
      (oneWallUpperJointClock V z) := by
  apply oneWallUpperKilledCarrierReference_of_rows V R D L hb hρ hNoise hNullA hPaths hVector
    Ki Ka (actualFiniteMixedUpperInteriorKernel_zero F G hWall hlu hNull R D L hb hρ hNoise)
  · intro t ht y
    exact map_actualFiniteMixedUpperInteriorKernel_eq_ambient F G hWall hlu hNull R D L hb hρ hNoise ht y
  · intro t ht y
    exact (actualFiniteMixedUpperAmbientKernel_apply F G hWall hlu hNull R D L hb hρ hNoise ht y).trans
      (F.oneWallUpperCollisionKilledLaw_eq_finiteMixedDensity G hWall hlu hNull R D L hb hρ hNoise
        hNullA hPaths hVector V y ht).2.symm

include hNullA hPaths hVector V in
/-- Chapman–Kolmogorov follows from restarting the independent killed
paths on the genuine event of strict survival. -/
theorem actualFiniteMixedUpperInteriorKernel_add (s t : ℝ≥0) :
    Ki (s+t) = Ki t ∘ₖ Ki s := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero,actualFiniteMixedUpperInteriorKernel_zero,Kernel.id_comp]
  ext1 x
  have C := finiteMixedUpperKilledCarrierReference F G hWall hlu hNull R D L hb hρ hNoise
    hNullA hPaths hVector V x
  have hStep := C.transitions s (s+t) (lt_add_of_pos_right _ ht) univ MeasurableSet.univ
  rw [Measure.restrict_univ,C.rows (s+t),C.rows s,add_tsub_cancel_left] at hStep
  exact hStep.trans (Kernel.comp_apply _ _ _).symm

/-- Compare any continuous physical version of this Doob law with the
actual independent mixed diffusions. Only the absorbing endpoint is
excluded by the open-state comparison. -/
theorem ae_finiteMixedUpperDoob_path_strict
    (H : Xi → ℝ≥0∞) (hH : Measurable H) (hPosFin : ∀ z, 0 < H z ∧ H z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEigen : ∀ t z, ∫⁻ y, H y ∂Ki t z = η t * H z)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (x : Xi)
    (Z : ℝ≥0 → Ω' → Xi) (hZ : ∀ t, StronglyMeasurable (Z t))
    (M : MarkovTransitionFamily Xi) (hM : HasNaturalMarkovProperty P' Z hZ M)
    (hMK : ∀ s t,
      letI := actualFiniteMixedUpperInteriorKernel_isSFinite (m := n+1)
        F G hWall hlu hNull R D L hb hρ hNoise (t-s)
      M.kernel s t = hTransform (Ki (t-s)) (η (t-s)) H)
    (hInit : P'.map (Z 0) = Measure.dirac x)
    (raw : ℝ≥0 → Ω' → Row) (hRaw : ∀ t, Measurable (raw t))
    (hObs : ∀ t, raw t =ᵐ[P'] fun ω => (Z t ω).val)
    (hCont : ∀ᵐ ω ∂P', Continuous (fun t => raw t ω)) :
    ∀ᵐ ω ∂P', ∀ t, raw t ω ∈ interiorStrictChamber (if isLower then Iio u else Ioi l) (n+1) := by
  let Q := constructedBrownianDriverMeasure (Fin (n+1))
  let A' := constructedBrownianDriver (Fin (n+1))
  let 𝒢 := constructedBrownianDriverFiltration (Fin (n+1))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hA,hAa,hindA,_,_,hNullA⟩ := constructedBrownianDrivers_contract (Fin (n+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+1))
  let V (i : Fin (n+1)) := (exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hA i) (hBa := hAa i) (hind := hindA i) hNullA R D L hb hρ hNoise
    (physicalWall_mem_closure (W := W))
    (fun _ hy => W.strict_side_of_mem R.ordConnected D.endpoint_outside hy)).some
  let xw := regularInteriorUpperInclusion (wall := wall) x
  let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨xw.val i,xw.property.2 i⟩
  let U := oneWallUpperVectorPath V z
  let τ := oneWallUpperJointClock V z
  have C : OneWallUpperKilledCarrierReference Q 𝒢 wall x Ki U τ :=
    finiteMixedUpperKilledCarrierReference F G hWall hlu hNull R D L hb hρ hNoise
      hNullA hPaths hVector V x
  have hDom : insert wall I ⊆ (if isLower then Iio u else Ioi l) := by
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | hy
    · rw [hWall]
      cases isLower <;> simpa using hlu
    · cases isLower
      · exact hy.1
      · exact hy.2
  have hOpen : IsOpen (if isLower then Iio u else Ioi l) := by
    cases isLower
    · exact isOpen_Ioi
    · exact isOpen_Iio
  let _ (t : ℝ≥0) : IsSFiniteKernel (Ki t) :=
    actualFiniteMixedUpperInteriorKernel_isSFinite F G hWall hlu hNull R D L hb hρ hNoise t
  have hZero := actualFiniteMixedUpperInteriorKernel_zero (m := n+1) F G hWall hlu hNull R D L hb hρ hNoise
  have hAdd := actualFiniteMixedUpperInteriorKernel_add F G hWall hlu hNull R D L hb hρ hNoise
    hNullA hPaths hVector V
  exact ae_openState_of_killedDoob_comparison (isOpen_interiorStrictChamber hOpen (n+1)) P' Q x
    Z hZ M hM hInit raw hRaw hObs hCont U C.path_measurable τ 𝒢 C.survival_measurable
    C.observation_adapted C.fixedTime_interior (fun T => (C.continuous_physical T).mono fun _ hh hT =>
      ⟨(hh hT).1,fun t ht => ⟨((hh hT).2 t ht).1,fun i => hDom (((hh hT).2 t ht).2 i)⟩⟩)
    Ki hZero hAdd H hH hPosFin η hη₀ hη hηAdd hEigen hMK C.transitions
    (by simpa only [NNReal.coe_zero,hZero,Kernel.id_apply] using C.rows 0)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
