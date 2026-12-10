module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftSourceLaw

/-! Subprobability and the source Chapman–Kolmogorov equations on the
physical left carrier, including zero elapsed time. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)


variable {n : ℕ}
local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "K" => actualGreaterYOneRegularLeftAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v
variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  (A : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ξ → ℝ)
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱA : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱA (A i))
  (hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q)
  (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[ℱA 0] N)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱA s) Q)
  (hInd : ∀ i j, IndepFun (fun ω r => A (.inl i) r ω) (fun ω r => A (.inr j) r ω) Q)

private theorem absorbingLeftKernel_illegalStart {t : ℝ≥0} (ht : 0 < t) {x : Idx → ℝ}
    (hx : x ∉ Live) : K t x = 0 := by
  let weight := actualGreaterYOneRegularLeftAmbientBlockWeight (n := n)
    X Y G R R' D' hNull hc hk L hb hρ hNoise u v ⟨t,ht⟩
  have hzero : weight x = 0 := funext fun z => indicator_of_notMem
    (s := Live ×ˢ rankedInteriorTerminal (greaterYFlowRankEquiv n) I) (fun h => hx h.1) _
  rw [actualGreaterYOneRegularLeftAmbientBlockKernel,dite_eq_left ht]
  change densityKernel _ weight x = 0
  by_cases hM : Measurable (uncurry weight)
  · rw [densityKernel_apply _ hM,hzero,withDensity_zero]
  · rw [densityKernel, Kernel.withDensity_of_not_measurable _ hM,zero_apply]

variable (hWall : wall ∈ closure I) (Lb : ℝ≥0) (hbb : LipschitzOnWith Lb b I)

include D hd q₀ huv hN hA hAa hindA hNullA hCross hJoint hInd hWall hbb in
/-- The literal absorbing-left block kernels have the source
Chapman–Kolmogorov composition on the half-closed state. -/
theorem actualGreaterYOneRegularLeftAmbientBlockKernel_add (s t : ℝ≥0) :
    K (s+t) = K t ∘ₖ K s := by
  have hK0 : K 0 = Kernel.id := actualGreaterYOneRegularLeftAmbientBlockKernel_zero (n := n)
    X Y G R R' D' hNull hc hk L hb hρ hNoise u v
  rcases eq_zero_or_pos s with rfl | hs
  · rw [zero_add,hK0,Kernel.comp_id]
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero,hK0,Kernel.id_comp]
  ext1 w
  by_cases hw : w ∈ Live
  · obtain ⟨C,hFixed,hStep⟩ := exists_absorbingLeft_source_killedLaws X Y G R R' D D' hd
      hNull hc hk L hb hρ hNoise q₀ u v huv hN A hA ℱA hAa hindA hNullA
      hCross hJoint hInd hWall Lb hbb hw
    have h := hStep (lt_add_of_pos_right s ht) univ MeasurableSet.univ
    rw [hFixed,hFixed,add_tsub_cancel_left] at h
    rw [Kernel.comp_apply]
    exact h
  · rw [Kernel.comp_apply,
      absorbingLeftKernel_illegalStart X Y G R R' D' hNull hc hk L hb hρ hNoise u v (add_pos hs ht) hw,
      absorbingLeftKernel_illegalStart X Y G R R' D' hNull hc hk L hb hρ hNoise u v hs hw,
      Measure.bind_zero_left]

include D hd q₀ huv hN hA hAa hindA hNullA hCross hJoint hInd hWall hbb in
/-- The absorbing-left block loses only killed mass. -/
theorem actualGreaterYOneRegularLeftAmbientBlockKernel_mass_le_one (t : ℝ≥0) (w : Idx → ℝ) :
    K t w univ ≤ 1 := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYOneRegularLeftAmbientBlockKernel_zero,Kernel.id_apply,Measure.dirac_apply_of_mem]
    exact mem_univ w
  by_cases hw : w ∈ Live
  · obtain ⟨C,hFixed,_⟩ := exists_absorbingLeft_source_killedLaws X Y G R R' D D' hd
      hNull hc hk L hb hρ hNoise q₀ u v huv hN A hA ℱA hAa hindA hNullA
      hCross hJoint hInd hWall Lb hbb hw
    rw [← hFixed t, C.killedLawOn_eq_map univ t,
      Measure.map_apply (greaterYReverseMeasurableEquiv n).measurable MeasurableSet.univ,preimage_univ]
    exact C.upper.killedLawOn_apply_univ_le_one univ t
  · rw [absorbingLeftKernel_illegalStart X Y G R R' D' hNull hc hk L hb hρ hNoise u v ht hw]
    simp

end InterlacingDiffusions.Stochastic.ScalarStartLaw
