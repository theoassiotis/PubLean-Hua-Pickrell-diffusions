module

public import InterlacingDiffusions.Stochastic.TwoRegularPositiveTimeCanonicalLaw
public import InterlacingDiffusions.Stochastic.CanonicalSDERMixture

/-! In the finite mixed equal-size ordering every lower wall of the upper
row is a moving wall. The dual row may hit its reflecting left endpoint.
Strict lower ordering and exclusion of the right endpoint suffice to
recover the original pushes and upper drivers from positions. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open TwoRegularJointRandomStage

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {m : ℕ}

local notation "V" => ReflectedPathValues (Fin m) (Fin m)
local notation "Pair" => (Fin m → ℝ) × (Fin m → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "w" => InterlacingWallIndices.equal m
local notation "Obs" => canonicalReflectedPositions (ι := Fin m) (κ := Fin m)

/-- The original upper equation and the geometry needed to reconstruct its
full law from joint positions in the finite mixed orientation. -/
structure FiniteMixedEqualCanonicalContinuation (ν : Measure Path) [IsProbabilityMeasure ν]
    (a b : ℝ → ℝ) (l u : ℝ) : Prop where
  sder : HasCanonicalTwoRegularReflectedSDER ν a b l u w
  strictLower : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j < u
  noContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i j : Fin m), ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j
  noWall : ∀ (t : ℝ≥0), 0 < t → ∀ (i : Fin m), ∀ᵐ p ∂ν, (p t).1.1 i ≠ u

variable {a b : ℝ → ℝ} {l u : ℝ}

private theorem finiteMixedEqualContactGaps_separated (i : Fin m) (z : Pair)
    (hs : StrictMono z.2) (hu : ∀ j, z.2 j < u)
    (hL : twoRegularLowerContactGap w l i z = 0)
    (hU : twoRegularUpperContactGap w u i z = 0) : False := by
  rcases (twoRegularLowerContactGap_zero_iff w l i z).mp hL with ⟨j,hj,hL⟩ | ⟨hj,_⟩
  · rcases (twoRegularUpperContactGap_zero_iff w u i z).mp hU with ⟨k,hk,hU⟩ | ⟨_,hU⟩
    · exact (hs ((InterlacingWallIndices.equal m).ordered i j k hj hk)).ne (hL.symm.trans hU)
    · exact (hu j).ne (hL.symm.trans hU)
  · simp at hj

/-- The position meshes identify both original ranked pushes, including the
right reflecting regulator on the last upper coordinate. -/
theorem FiniteMixedEqualCanonicalContinuation.contactMesh_limits
    (E : ScalarTwoRegularExtension a b l u) {ν : Measure Path} [IsProbabilityMeasure ν]
    (h : FiniteMixedEqualCanonicalContinuation ν a b l u) (i : Fin m) (T : ℝ≥0) :
    CanonicalPairGapMeshLimit ν 1 i (twoRegularLowerContactGap w l i) T (fun p => (p T).2.1 i) ∧
    CanonicalPairGapMeshLimit ν (-1) i (twoRegularUpperContactGap w u i) T (fun p => (p T).2.2.1 i) := by
  have hb : ContinuousOn b (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun _ hx => (E.drift_eq hx).symm)
  apply canonicalContactSDER_pairGapMesh_limits ν (twoRegularLowerContactGap w l)
    (twoRegularUpperContactGap w u) ((hasCanonicalContactSDER_twoRegular_iff w ν).mpr h.sder)
    hb i _ _ _ T
  · exact h.strictLower.mono fun p hp t => finiteMixedEqualContactGaps_separated i (p t).1 (hp t).1 (hp t).2
  · intro t ht
    filter_upwards [ae_all_iff.mpr (h.noContact t ht i)] with p hP he
    rcases (twoRegularLowerContactGap_zero_iff w l i (p t).1).mp he with ⟨j,_,hj⟩ | ⟨hj,_⟩
    · exact hP j hj
    · simp at hj
  · intro t ht
    filter_upwards [ae_all_iff.mpr (h.noContact t ht i),h.noWall t ht i] with p hP hw he
    rcases (twoRegularUpperContactGap_zero_iff w u i (p t).1).mp he with ⟨j,_,hj⟩ | ⟨_,hU⟩
    · exact hP j hj
    · exact hw hU

/-- A Borel family of finite mixed equal-size position laws determines a
Borel family of the corresponding original canonical reflected laws. -/
theorem measurable_finiteMixedEqualCanonicalReflectedLaw_of_position_law
    {A : Type*} [MeasurableSpace A]
    (E : ScalarTwoRegularExtension a b l u) (ν : A → Measure Path) [∀ x, IsProbabilityMeasure (ν x)]
    (hLaw : ∀ x, FiniteMixedEqualCanonicalContinuation (ν x) a b l u)
    (hPosition : Measurable (fun x => (ν x).map Obs)) : Measurable ν := by
  have ha : ContinuousOn a (Icc l u) :=
    (E.regular.diffusion.continuousOn.mono (subset_univ _)).congr (fun _ hx => (E.diffusion_eq hx).symm)
  have hb : ContinuousOn b (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun _ hx => (E.drift_eq hx).symm)
  have hPositive (r : ℝ) (hr : r ∈ Icc l u) : 0 < a r :=
    E.diffusion_eq hr ▸ E.regular.positive r (mem_univ r)
  apply measurable_canonicalReflectedLaw_of_positionAndPushReadout measurableSet_Icc ha hb hPositive ν
    (measurable_canonicalPositionAndPushReadout_of_gapMesh (twoRegularLowerContactGap w l)
      (twoRegularUpperContactGap w u) ν (fun x => (hLaw x).contactMesh_limits E) hPosition)
  intro x i
  obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,_,_⟩ := (hLaw x).sder i
  exact ⟨hB,hInd,hKa,hKc,hIn.mono (fun _ hp t => (hp t).1),hEq⟩

/-- Equal position laws use a common Borel readout of the two original
physical push paths, including the right reflecting regulator. -/
theorem exists_common_measurable_finiteMixedEqualCanonicalPushPaths_readout
    (E : ScalarTwoRegularExtension a b l u)
    (P Q : Measure Path) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : FiniteMixedEqualCanonicalContinuation P a b l u)
    (hQ : FiniteMixedEqualCanonicalContinuation Q a b l u)
    (hPos : P.map Obs = Q.map Obs) :
    ∃ G : C(ℝ≥0,Pair) → C(ℝ≥0,(Fin m → ℝ) × (Fin m → ℝ)),
      Measurable G ∧ G ∘ Obs =ᵐ[P] canonicalReflectedPushPaths ∧
      G ∘ Obs =ᵐ[Q] canonicalReflectedPushPaths :=
  exists_common_measurable_canonicalPushPaths_readout_of_gapMesh (twoRegularLowerContactGap w l)
    (twoRegularUpperContactGap w u) P Q (hP.contactMesh_limits E) (hQ.contactMesh_limits E) hPos

/-- Equality of the joint position laws identifies the finite mixed
equal-size full canonical laws. -/
theorem finiteMixedEqualCanonicalReflectedLaw_eq_of_position_law
    (E : ScalarTwoRegularExtension a b l u)
    (P Q : Measure Path) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : FiniteMixedEqualCanonicalContinuation P a b l u)
    (hQ : FiniteMixedEqualCanonicalContinuation Q a b l u)
    (hPos : P.map Obs = Q.map Obs) : P = Q := by
  let : MeasurableSpace Bool := ⊥
  let ν (side : Bool) := cond side P Q
  let (side : Bool) : IsProbabilityMeasure (ν side) := by
    cases side
    · exact inferInstanceAs (IsProbabilityMeasure Q)
    · exact inferInstanceAs (IsProbabilityMeasure P)
  have hPositions : Measurable (fun side => (ν side).map Obs) := by
    have he : (fun side => (ν side).map Obs) = fun _ => P.map Obs := by
      funext side
      cases side
      · exact hPos.symm
      · rfl
    rw [he]
    exact measurable_const
  have hMeas := measurable_finiteMixedEqualCanonicalReflectedLaw_of_position_law E ν
    (fun side => Bool.rec hQ hP side) hPositions
  ext S hS
  have hEval : Measurable[⊥] (fun side : Bool => ν side S) := (Measure.measurable_coe hS).comp hMeas
  obtain ⟨value,hValue⟩ := eq_const_of_measurable_bot hEval
  exact (congrFun hValue true).trans (congrFun hValue false).symm

private theorem isOpen_finiteMixedEqualLowerGeometry :
    IsOpen {e : V | StrictMono e.1.2 ∧ ∀ j, e.1.2 j < u} := by
  let Ys (j : Fin m) : V → ℝ := fun e => e.1.2 j
  have hY (j : Fin m) : Continuous (Ys j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have he : {e : V | StrictMono e.1.2 ∧ ∀ j, e.1.2 j < u} =
      (⋂ i : Fin m, ⋂ j : Fin m, {e : V | i < j → Ys i e < Ys j e}) ∩
        ⋂ j : Fin m, {e : V | Ys j e < u} := by
    ext e
    simp only [Set.mem_ofPred,Set.mem_inter_iff,Set.mem_iInter,StrictMono,Ys]
  rw [he]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
    (isOpen_iInter_of_finite fun j => isOpen_lt (hY j) continuous_const)
  by_cases hij : i < j
  · simpa only [hij,true_implies] using isOpen_lt (hY i) (hY j)
  · simp only [hij,false_implies,Set.ofPred_true,isOpen_univ]

/-- Centered restarts preserve the finite mixed canonical continuation. -/
theorem FiniteMixedEqualCanonicalContinuation.shift
    (E : ScalarTwoRegularExtension a b l u) {ν : Measure Path} [IsProbabilityMeasure ν]
    (h : FiniteMixedEqualCanonicalContinuation ν a b l u) (s : ℝ≥0)
    (hp : IsProbabilityMeasure (ν.map (shiftCentered s))) :
    letI := hp
    FiniteMixedEqualCanonicalContinuation (ν.map (shiftCentered s)) a b l u := by
  let := hp
  have hM : Measurable (shiftCentered (E := Pair)
      (G := (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) s) := measurable_shiftCentered s
  refine ⟨centeredRestart_hasCanonicalTwoRegularReflectedSDER E w ν s h.sder,?_,?_,?_⟩
  · apply (ae_map_iff hM.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        (isOpen_finiteMixedEqualLowerGeometry (m := m) (u := u)).isLocallyClosed)).2
    exact h.strictLower.mono fun p hp t => hp (s+t)
  · intro t ht i j
    have hX : Measurable (fun p : Path => (p t).1.1 i) :=
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).fst.fst
    have hY : Measurable (fun p : Path => (p t).1.2 j) :=
      (measurable_pi_apply j).comp (ContinuousMap.measurable_eval t).fst.snd
    exact (ae_map_iff hM.aemeasurable (measurableSet_eq_fun hX hY).compl).2
      (h.noContact (s+t) (by positivity) i j)
  · intro t ht i
    have hX : Measurable (fun p : Path => (p t).1.1 i) :=
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).fst.fst
    exact (ae_map_iff hM.aemeasurable (measurableSet_eq_fun hX measurable_const).compl).2
      (h.noWall (s+t) (by positivity) i)

/-- A probability mixture of the original finite mixed equal-size paths
retains both individual contact equations and the geometry for their readout. -/
theorem FiniteMixedEqualCanonicalContinuation.mixture
    {A : Type*} [MeasurableSpace A] (E : ScalarTwoRegularExtension a b l u)
    (μ : Measure A) [IsProbabilityMeasure μ] (Q : Kernel A Path) [IsMarkovKernel Q]
    (hQ : ∀ x, FiniteMixedEqualCanonicalContinuation (Q x) a b l u) :
    FiniteMixedEqualCanonicalContinuation (Q ∘ₘ μ) a b l u := by
  have ha : ContinuousOn a (Icc l u) :=
    (E.regular.diffusion.continuousOn.mono (subset_univ _)).congr (fun _ hx => (E.diffusion_eq hx).symm)
  have hb : ContinuousOn b (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun _ hx => (E.drift_eq hx).symm)
  let lower (i : Fin m) := (twoRegularLowerContactGap w l i).comp canonicalReflectedPair
  let upper (i : Fin m) := (twoRegularUpperContactGap w u i).comp canonicalReflectedPair
  have hLaw := hasCanonicalContactSDER_mixture isClosed_Icc.isLocallyClosed ha hb lower upper μ Q
    (fun x => (hasCanonicalContactSDER_twoRegular_iff w (Q x)).mpr (hQ x).sder)
  refine ⟨(hasCanonicalContactSDER_twoRegular_iff w (Q ∘ₘ μ)).mp hLaw,?_,?_,?_⟩
  · exact Measure.ae_comp_of_ae_ae (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
      (isOpen_finiteMixedEqualLowerGeometry (m := m) (u := u)).isLocallyClosed)
      (ae_of_all _ fun x => (hQ x).strictLower)
  · intro t ht i j
    have hX : Measurable (fun p : Path => (p t).1.1 i) :=
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).fst.fst
    have hY : Measurable (fun p : Path => (p t).1.2 j) :=
      (measurable_pi_apply j).comp (ContinuousMap.measurable_eval t).fst.snd
    exact Measure.ae_comp_of_ae_ae (measurableSet_eq_fun hX hY).compl
      (ae_of_all _ fun x => (hQ x).noContact t ht i j)
  · intro t ht i
    have hX : Measurable (fun p : Path => (p t).1.1 i) :=
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).fst.fst
    exact Measure.ae_comp_of_ae_ae (measurableSet_eq_fun hX measurable_const).compl
      (ae_of_all _ fun x => (hQ x).noWall t ht i)

/-- Lift the given continuous positive-time positions to one anchored record
of drives and regulators. The centered law at every strictly positive cut
is the full kernel evaluated at the same mixing law as the position restart. -/
theorem exists_positiveTime_finiteMixedEqualCanonicalLaw_of_fullPathKernel
    {A : Type*} [MeasurableSpace A] (E : ScalarTwoRegularExtension a b l u)
    (a₀ : ℕ → ℝ≥0) (hAnti : Antitone a₀) (hPos : ∀ n, 0 < a₀ n) (hLim : Tendsto a₀ atTop (𝓝 0))
    (P : Measure C(PositiveTime,Pair)) (Q : Kernel A Path) [IsMarkovKernel Q]
    (μ : ℝ≥0 → Measure A) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hQ : ∀ x, FiniteMixedEqualCanonicalContinuation (Q x) a b l u)
    (hTail : ∀ t : PositiveTime, P.map (restrict t) = (Q.map Obs) ∘ₘ μ t.val) :
    ∃ N : Measure C(PositiveTime,V), IsProbabilityMeasure N ∧
      (∀ᵐ (p : C(PositiveTime,V)) ∂N, (p ⟨a₀ 0,hPos 0⟩).2 = 0) ∧
      (∀ t : PositiveTime, N.map (restrictCentered t) = Q ∘ₘ μ t.val) ∧
      N.map (fun p : C(PositiveTime,V) => canonicalReflectedPair.comp p) = P := by
  let (s : PositiveTime) : IsProbabilityMeasure (μ s.val) := hμ _ s.property
  let R (s : PositiveTime) := Q ∘ₘ μ s.val
  let (s : PositiveTime) : IsProbabilityMeasure (R s) := inferInstanceAs (IsProbabilityMeasure (Q ∘ₘ μ s.val))
  have hCont (s : PositiveTime) : FiniteMixedEqualCanonicalContinuation (R s) a b l u :=
    FiniteMixedEqualCanonicalContinuation.mixture E (μ s.val) Q hQ
  have hPositions (s : PositiveTime) : (R s).map Obs = P.map (restrict s) := by
    rw [hTail]
    exact Measure.map_comp _ _ measurable_canonicalReflectedPositions
  let S (j : ℕ) := R ⟨a₀ j,hPos j⟩
  let (j : ℕ) : IsProbabilityMeasure (S j) := inferInstanceAs (IsProbabilityMeasure (R ⟨a₀ j,hPos j⟩))
  have hIdentify (i j : ℕ) (_ : i ≤ j)
      (he : ((S j).map (shiftCentered (a₀ i-a₀ j))).map Obs = (S i).map Obs) :
      (S j).map (shiftCentered (a₀ i-a₀ j)) = S i := by
    let s := a₀ i-a₀ j
    let hp : IsProbabilityMeasure ((S j).map (shiftCentered s)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_shiftCentered s).aemeasurable).2 inferInstance
    let := hp
    exact finiteMixedEqualCanonicalReflectedLaw_eq_of_position_law E _ _
      ((hCont ⟨a₀ j,hPos j⟩).shift E s hp) (hCont ⟨a₀ i,hPos i⟩) he
  obtain ⟨N,hN,hAnchor,hCofinal,hView⟩ := exists_positiveTime_canonicalLaw_of_positionRestarts
    a₀ hAnti hPos hLim P S (fun j => hPositions ⟨a₀ j,hPos j⟩) hIdentify
  refine ⟨N,hN,hAnchor,?_,hView⟩
  intro t
  obtain ⟨j,hj⟩ := exists_restart_lt a₀ hLim t
  let r : PositiveTime := ⟨a₀ j,hPos j⟩
  let s := t.val-r.val
  have hEq : N.map (restrictCentered t) = (S j).map (shiftCentered s) := by
    rw [← hCofinal j,Measure.map_map (measurable_shiftCentered _) (measurable_restrictCentered _)]
    exact congrArg (fun f => N.map f) (funext fun p =>
      restrictCentered_eq_shiftCentered_of_le p (r := r) hj.le)
  let view (p : C(PositiveTime,V)) : C(PositiveTime,Pair) := canonicalReflectedPair.comp p
  have hMeas : Measurable view := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedPair.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  let center : C(PositiveTime,V) → Path := restrictCentered t
  have hCenter : Measurable center := measurable_restrictCentered t
  have hObs : Measurable Obs := measurable_canonicalReflectedPositions
  have hReadCenter : (N.map center).map Obs = (N.map view).map (restrict t) := by
    rw [Measure.map_map hObs hCenter,Measure.map_map (measurable_restrict t) hMeas]
    rfl
  have hRead : ((S j).map (shiftCentered s)).map Obs = (R t).map Obs := by
    rw [← hEq,hPositions t,← hView]
    exact hReadCenter
  let hp : IsProbabilityMeasure ((S j).map (shiftCentered s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shiftCentered s).aemeasurable).2 inferInstance
  let := hp
  rw [hEq]
  exact finiteMixedEqualCanonicalReflectedLaw_eq_of_position_law E _ _
    ((hCont r).shift E s hp) (hCont t) hRead

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
