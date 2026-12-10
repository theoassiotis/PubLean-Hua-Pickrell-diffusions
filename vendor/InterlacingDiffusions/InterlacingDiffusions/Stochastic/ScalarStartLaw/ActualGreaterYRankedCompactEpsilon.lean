module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerRankedCompactEpsilon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYBlockTerminalDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYIntegratedBlockJets
public import InterlacingDiffusions.Kernel.RankedLiveCompactMeasureExt

/-! Epsilon-limit inputs for the actual opposite unequal compact block. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions

namespace Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

private theorem live_interlacing_merged_interior {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (w : interlacingLiveSet weak I I) :
    ∀ i, Sum.elim w.val.1 w.val.2 i ∈ I := by
  intro i
  cases i with
  | inl i => exact w.property.2.2.1 i
  | inr j => exact w.property.2.2.2 j

/-- Right continuity at fixed positive remaining time. This uses the
literal backward test at terminal horizon zero and reversed test time. -/
theorem tendsto_actualRankedCompactFellerBlockTest_right_pos_of_both_primalN {nx ny m : ℕ}
    (r : Fin m ≃ Fin nx ⊕ Fin ny) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I m)
    (f : C_c((Fin m → ℝ), ℝ))
    (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : ∀ i, w i ∈ I) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun u => actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f u 0 w)
      (𝓝[>] t) (𝓝 (actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f t 0 w)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure (rankedCompactTerminalMeasure K) := rankedCompactTerminalMeasure_isFinite hK
  let S := fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)
  let D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ) := fun _ => Ioi 0 ×ˢ I
  have hU : IsOpen (C12IntegratedBlock.domain D 0) :=
    C12IntegratedBlock.isOpen_domain _ (fun _ => isOpen_Ioi.prod R.isOpen) _
  have hMem : (-t,w) ∈ C12IntegratedBlock.domain D 0 := by
    have ht' : 0 < (0 : ℝ) - (-t) := by simpa only [zero_sub, neg_neg] using ht
    exact ⟨ht', fun i => ⟨ht',hw i⟩⟩
  have hcTest := continuousOn_actualFellerBlockTest_of_both_primalN F G R hNull hc hk
    (rankedCompactTerminalMeasure K) S
    (fun z i => rankedCompactTerminalCoord hKI z (r.symm (.inl i)))
    (fun z j => rankedCompactTerminalCoord hKI z (r.symm (.inr j)))
    (fun _ => rankedCompactTerminalCoord_continuous hKI _)
    (fun _ => rankedCompactTerminalCoord_continuous hKI _)
    hv hLower hUpper (fun z => f z.val) (f.continuous.comp continuous_subtype_val) 0
  have hMap : Continuous (fun u : ℝ => (-u,w)) := continuous_id.neg.prodMk continuous_const
  have hBase := (hcTest.continuousAt (hU.mem_nhds hMem)).tendsto
  have hPair := (hMap.continuousAt (x := t)).tendsto
  have h := (hBase.comp hPair).mono_left (nhdsWithin_le_nhds (s := Ioi t))
  simpa only [actualRankedCompactFellerBlockTest, actualFellerBlockTest,
    Function.comp_def, Function.uncurry, zero_sub, neg_neg, sub_zero, S] using h


/-- The strict initial trace, right continuity, and uniform envelope for
the actual opposite unequal compact block test on the full live carrier. -/
theorem actualFellerRankedCompactGreaterYTest_epsilon_hypotheses {n : ℕ}
    {K : Set (Fin (2*n+1) → ℝ)} (hK : IsCompact K)
    (hKI : K ⊆ scalarInteriorProduct I (2*n+1))
    (f : C_c((Fin (2*n+1) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    (hv : v ∈ I) (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤) :
    let r := greaterYFlowRankEquiv n
    let S := interlacingLiveSet {z | greaterYInterlaces z.1 z.2} I I
    let merge (w : S) := Sum.elim w.val.1 w.val.2
    let fLive : S →ᵇ ℝ := rankedLiveCompactFunction r f
    let Q (t : ℝ) (w : S) := actualRankedCompactFellerBlockTest F G R hNull hc hk r hKI f t 0 (merge w)
    (∀ w : S, StrictMono (merge w ∘ r) →
      Tendsto (fun ε => Q ε w) (𝓝[>] (0 : ℝ)) (𝓝 (fLive w))) ∧
    (∀ (w : S) (t : ℝ), 0 < t → Tendsto (fun s => Q s w) (𝓝[>] t) (𝓝 (Q t w))) ∧
    ∀ (w : S) (t : ℝ), 0 < t → ‖Q t w‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  intro r S merge fLive Q
  refine ⟨?_,?_,?_⟩
  · intro w hw
    exact tendsto_actualRankedCompactFellerBlockTest_initial F G R hNull hc hk r hK hKI f hfK
      (merge w) (live_interlacing_merged_interior w) hw
  · intro w t ht
    exact tendsto_actualRankedCompactFellerBlockTest_right_pos_of_both_primalN F G R hNull hc hk r hK hKI f
      hv hLower hUpper (merge w) (live_interlacing_merged_interior w) ht
  · intro w t ht
    have hT : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    obtain ⟨hNonneg,hInt⟩ :=
      actualGreaterYBlockDensity_nonneg_integrable F G R hNull hc hk hv hLower hUpper hT
        w.val.1 w.val.2 w.property.2.2.1 w.property.2.2.2 w.property.1
    have hMass := (actual_absorbedGreaterYDensity_terminal_marginal_of_nonregular F G R
      hNull hc hk hv (Or.inr hLower) (Or.inr hUpper) hT w.val.1 w.val.2
      w.property.2.2.1 w.property.2.2.2 w.property.1).2.2.2
    have hRank : (fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)) =
        greaterYRankStep n :=
      funext fun i => funext fun j => greaterYFlowRankShift_upperRight i j
    apply norm_actualRankedCompactFellerBlockTest_le_of_submass F G R hNull hc hk r hK hKI
      {z | greaterYInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalGreaterY
      (fun _ hz => monotone_greaterYInterlaces_Y hz) f hfK t 0 (merge w)
    · simpa only [hRank,merge,sub_zero,Sum.elim_inl,Sum.elim_inr] using hInt
    · simpa only [hRank,merge,sub_zero,Sum.elim_inl,Sum.elim_inr] using hNonneg
    · simpa only [hRank,merge,sub_zero,Sum.elim_inl,Sum.elim_inr] using hMass


/-- The actual positive-time source kernel and the compact ranked
backward expression have the same action on physical tests. -/
theorem integral_ranked_actualGreaterYFellerBlockKernel_eq_test {n : ℕ}
    (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    {K : Set (Fin (2*n+1) → ℝ)} (hK : IsCompact K) (hKI : K ⊆ scalarInteriorProduct I (2*n+1))
    (f : C_c((Fin (2*n+1) → ℝ), ℝ)) (hfK : tsupport f ⊆ K)
    {t : ℝ} (ht : 0 < t) (z : GreaterYInitialLive I n) :
    (∫ u, rankedLiveCompactFunction (greaterYFlowRankEquiv n) f u
      ∂actualGreaterYFellerBlockKernel F G R hNull hc hk t.toNNReal z) =
    actualRankedCompactFellerBlockTest F G R hNull hc hk
      (greaterYFlowRankEquiv n) hKI f t 0 (Sum.elim z.val.1 z.val.2) := by
  let weak : Set ((Fin n → ℝ) × (Fin (n+1) → ℝ)) := {z | greaterYInterlaces z.1 z.2}
  let r := greaterYFlowRankEquiv n
  let p := actualLifetimeRegularDensity F R hNull hc hk
  let kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  let phat := actualLifetimeRegularDensity G R.dual hNull hc kd
  let mhat := scalarScaleDensity a b c k
  let q (w : (Fin n → ℝ) × (Fin (n+1) → ℝ)) :=
    diffusionBlockDensity (greaterYRankStep n) (p t.toNNReal) (F.absorbedRealCDF t.toNNReal)
      (phat t.toNNReal) mhat z.val.1 w.1 z.val.2 w.2
  have hT : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  obtain ⟨hNonneg,hInt⟩ := actualGreaterYBlockDensity_nonneg_integrable F G R hNull hc hk
    hv hLower hUpper hT z.val.1 z.val.2 z.property.2.2.1 z.property.2.2.2 z.property.1
  rw [actualGreaterYFellerBlockKernel_apply F G R hNull hc hk hv hLower hUpper hT z]
  have hL := integral_rankedLiveCompactFunction_withDensity_eq_terminal r
    (isClosed_greaterYInterlacing n) R.isOpen q hInt hNonneg f
  have hR := actualRankedCompactFellerBlockTest_eq_pair_integral F G R hNull hc hk r hK hKI
    weak mem_weakChamber_iff_rankedTerminalGreaterY (fun _ hz => monotone_greaterYInterlaces_Y hz)
    f hfK t 0 (Sum.elim z.val.1 z.val.2)
  have hRank : (fun i j => flowRankShift (fun u => (r.symm u).val) (.inl i) (.inr j)) =
      greaterYRankStep n :=
    funext fun i => funext fun j => greaterYFlowRankShift_upperRight i j
  exact hL.trans (by simpa only [q,hRank,sub_zero,Sum.elim_inl,Sum.elim_inr] using hR.symm)

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
