module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualLowerRawFactorization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualLowerTerminalWeight

/-! Pointwise raw finite mixed estimates, retaining the original killed
first-coordinate weighted anchored excursion and the original tail. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace OneWallLifetimeKernelFamily

attribute [local instance] constructedBrownianDriverMeasure_probability

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {ℱ₀ : Filtration ℝ≥0 mΩ₀} {hB₀ : IsBrownianReal B₀ P₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  {AY : ScalarTwoRegularExtension a A.dualDrift l u}
  {E : ScalarOneWallExhaustion (Ioo l u) true l} {n : ℕ}
  (F : OneWallLifetimeKernelFamily a A.dualDrift E hB₀ ℱ₀ hB₀a hind₀)
  (G : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ AY)
  (hlu : l<u) (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  {L LY : ℝ≥0} (hb : LipschitzOnWith L b (Ioo l u))
  (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x∈Ioo l u, ∀ y∈Ioo l u, x≠y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2≤ρ |x-y|)

include F G hlu hNull₀ RY DY hb hbY hρ hNoise in
/-- The literal terminal-factor inequality on the original independent lower
Brownian driver array. Constants are uniform over initial tails in the chart,
positive times, and excursion thresholds. -/
theorem exists_finiteMixed_rawLowerWindow_h_bound
    {c r s : ℝ} (hc : c∈Ioo l u) (hseg : Icc r s⊆Ioo l u) (hrs : r≤s)
    (C₀ : ℝ≥0) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hbar : (Fin (n+2) → ℝ) → ℝ≥0∞)
    (h : interiorStrictChamber (Ioo l u) (n+2) → ℝ≥0∞)
    (hAgree : ∀ y, hbar y.val=h y)
    (hWeight : ∀ᵐ z ∂(volume : Measure (Fin (n+2) → ℝ)), z∈interiorStrictChamber (Ioo l u) (n+2) →
      Fin.tail z∈interiorStrictChamber (Ioo r s) (n+1) →
        hbar z≤(C₀ : ℝ≥0∞)*w (z 0)*ENNReal.ofReal (vandermonde (Fin.tail z))) :
    let V := constructedOneWallUpperFamilies (W := E) (n := n+1) RY DY LY hbY hρ hNoise
    let z (y : interiorStrictChamber (Ioo l u) (n+2)) (i : Fin (n+2)) : ↑(insert l (Ioo l u)) :=
      ⟨y.val i,mem_insert_of_mem _ (y.property.2 i)⟩
    let Y (y : interiorStrictChamber (Ioo l u) (n+2)) := oneWallUpperVectorPath V (z y)
    let τ (y : interiorStrictChamber (Ioo l u) (n+2)) := oneWallUpperJointClock V (z y)
    ∃ C D : ℝ≥0, ∀ y : interiorStrictChamber (Ioo l u) (n+2),
      Fin.tail y.val∈interiorStrictChamber (Ioo r s) (n+1) → ∀ T : ℝ≥0, 0<T → ∀ ε : ℝ,
      NullMeasurableSet (mixedRawLowerWindow (Y y) (τ y) r s ε T)
        (constructedBrownianDriverMeasure (Fin (n+2))) ∧
      (∫⁻ ω in mixedRawLowerWindow (Y y) (τ y) r s ε T,
        h (liveCarrierPath y (Y y) (T : ℝ) ω) ∂constructedBrownianDriverMeasure (Fin (n+2))) ≤
        (C : ℝ≥0∞)*ENNReal.ofReal (Real.exp ((D : ℝ)*(T : ℝ)))*
          ENNReal.ofReal (vandermonde (Fin.tail y.val))*
          (∫⁻ ω in mixedRawFirstAnchoredExit (fun t ω => Y y t ω 0)
            (((V 0).actual (z y 0)).lifetime) ε T,
            w (Y y T ω 0) ∂constructedBrownianDriverMeasure (Fin (n+2))) := by
  intro V z Y τ
  letI := constructedBrownianDriverMeasure_complete (Fin (n+2))
  obtain ⟨M,D,hMoment⟩ := exists_finiteMixedEqualLowerClusterMoment (E := E) (n := n)
    RY DY hb hbY hρ hNoise hc hseg hrs
  refine ⟨C₀*M,D,?_⟩
  intro y hy T hT ε
  let Cdrv := constructedBrownianDrivers_contract (Fin (n+2))
  obtain ⟨hNullWindow,hBound⟩ := F.finiteMixed_rawLowerWindow_h_factorization G rfl hlu hNull₀
    RY DY LY hbY hρ hNoise V Cdrv.2.2.2.2.2
    (constructedBrownianDrivers_iIndepFun_paths (Fin (n+2)))
    (constructedBrownianDrivers_vector_increment_indep (Fin (n+2)))
    y r s ε hT C₀ w hw hbar h hAgree hWeight
  refine ⟨hNullWindow,hBound.trans ?_⟩
  calc
    _ ≤ (C₀ : ℝ≥0∞)*
      (∫⁻ ω in mixedRawFirstAnchoredExit (fun t ω => Y y t ω 0)
        (((V 0).actual (z y 0)).lifetime) ε T,
        w (Y y T ω 0) ∂constructedBrownianDriverMeasure (Fin (n+2)))*
      ((M : ℝ≥0∞)*ENNReal.ofReal (Real.exp ((D : ℝ)*(T : ℝ)))*
        ENNReal.ofReal (vandermonde (Fin.tail y.val))) := by
          gcongr
          exact hMoment y hy T hT
    _ = _ := by push_cast; ac_rfl


include F G hlu hNull₀ RY DY hb hbY hρ hNoise in
/-- Source-facing raw estimate. The scalar terminal weight and its literal
physical-dual-speed integrability are obtained from the actual equal-size
normalizer and its prescribed determinant; no terminal-factor premise remains. -/
theorem exists_actualFiniteMixedEqual_rawLowerWindow_h_bound
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    {c x₀ : ℝ} (hx₀ : x₀∈Ioo l c) (hcu : c<u)
    (h : interiorStrictChamber (Ioo l u) (n+2) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0<h y ∧ h y<∞)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (n+2),
      0<ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x ∧
      ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x<∞)
    (g : Fin (n+2) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (n+2), ENNReal.ofReal (evaluationDeterminant g x.val)=
      ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x)
    (hg : ∀ j, ContDiffAt ℝ (n+1 : ℕ) (g j) x₀) :
    let V := constructedOneWallUpperFamilies (W := E) (n := n+1) RY DY LY hbY hρ hNoise
    let z (y : interiorStrictChamber (Ioo l u) (n+2)) (i : Fin (n+2)) : ↑(insert l (Ioo l u)) :=
      ⟨y.val i,mem_insert_of_mem _ (y.property.2 i)⟩
    let Y (y : interiorStrictChamber (Ioo l u) (n+2)) := oneWallUpperVectorPath V (z y)
    let τ (y : interiorStrictChamber (Ioo l u) (n+2)) := oneWallUpperJointClock V (z y)
    ∃ w : ℝ → ℝ≥0∞, Measurable w ∧
      (∫⁻ z, w z ∂volume.withDensity (actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1))<∞ ∧
      ∃ (δ : ℝ) (C D : ℝ≥0), 0<δ ∧ Icc (x₀-δ) (x₀+δ)⊆Ioo l c ∧
        ∀ y : interiorStrictChamber (Ioo l u) (n+2),
          Fin.tail y.val∈interiorStrictChamber (Ioo (x₀-δ) (x₀+δ)) (n+1) →
          ∀ T : ℝ≥0, 0<T → ∀ ε : ℝ,
          NullMeasurableSet (mixedRawLowerWindow (Y y) (τ y) (x₀-δ) (x₀+δ) ε T)
            (constructedBrownianDriverMeasure (Fin (n+2))) ∧
          (∫⁻ ω in mixedRawLowerWindow (Y y) (τ y) (x₀-δ) (x₀+δ) ε T,
            h (liveCarrierPath y (Y y) (T : ℝ) ω) ∂constructedBrownianDriverMeasure (Fin (n+2))) ≤
            (C : ℝ≥0∞)*ENNReal.ofReal (Real.exp ((D : ℝ)*(T : ℝ)))*
              ENNReal.ofReal (vandermonde (Fin.tail y.val))*
              (∫⁻ ω in mixedRawFirstAnchoredExit (fun t ω => Y y t ω 0)
                (((V 0).actual (z y 0)).lifetime) ε T,
                w (Y y T ω 0) ∂constructedBrownianDriverMeasure (Fin (n+2))) := by
  intro V z Y τ
  obtain ⟨hbar,hbarM,hAgree,w,hw,hInt,C₀,δ,hδ,hSeg,hWeight⟩ :=
    exists_actualFiniteMixedEqualLowerTerminalWeight R hx₀ hcu h hh hPos hH g hDet hg
  have hc : x₀∈Ioo l u := ⟨hx₀.1,hx₀.2.trans hcu⟩
  have hSegI : Icc (x₀-δ) (x₀+δ)⊆Ioo l u := fun x hx =>
    ⟨(hSeg hx).1,(hSeg hx).2.trans hcu⟩
  obtain ⟨C,D,hBound⟩ := F.exists_finiteMixed_rawLowerWindow_h_bound G hlu hNull₀ RY DY
    hb hbY hρ hNoise hc hSegI (by linarith : x₀-δ≤x₀+δ) C₀ w hw hbar h hAgree hWeight
  exact ⟨w,hw,hInt,δ,C,D,hδ,hSeg,hBound⟩

end OneWallLifetimeKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
