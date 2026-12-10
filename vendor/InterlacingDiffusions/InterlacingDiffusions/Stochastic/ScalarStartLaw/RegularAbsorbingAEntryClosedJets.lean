module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularAbsorbingCEntryClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularAbsorbingPrimitiveJets

/-! Closed absorbing-wall backward jets for the actual primal density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "actualP" => actualLifetimeRegularDensityReal X R hNull hc hk
local notation "mhat" => scalarScaleDensity a b c k

include D G Y R' D' hd hbd hρ hNoise q₀ u v huv hEnd in
/-- Positive-time actual primal A jets at a regular absorbing left start.
The value and time jet vanish at the wall, and the full original backward
equation holds there with the physical inward derivatives. -/
theorem exists_regularAbsorbingLeft_AEntry_closed_backward_jets (n : ℕ) :
    ∃ A : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (A z t) (fun x => actualP t x z.val)
        (Icc (W.lower n) (W.upper n))) ∧
      ∃ J : C12JointFamilyOn
          (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval true wall (W.cutoff n)) A,
        (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
          (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1) ∧
        (∀ z t, 0 < t → A z t wall = 0 ∧ (J.jets z).time t wall = 0) := by
  let r := W.cutoff n
  let S := Ioi (0 : ℝ)
  let K := Icc (2*wall-r) r
  let Q := S ×ˢ K
  let S₀ := Icc wall r
  have hlr : wall < r := W.wall_gap n
  have hwK : wall ∈ K := ⟨by change 2*wall-r ≤ wall; linarith,hlr.le⟩
  obtain ⟨j,hj⟩ := W.exists_strictly_larger_chart n
  obtain ⟨i,hi⟩ := W.covers c hc
  let m := max i j
  have hrr : r < W.cutoff m :=
    (show r < W.cutoff j from hj.2).trans_le (W.ordered j m (le_max_right _ _))
  have hcm : c < W.cutoff m :=
    (show c < W.cutoff i from hi).trans_le (W.ordered i m (le_max_left _ _))
  have hSide (x : ℝ) (hx : x ∈ I) : wall < x :=
    W.strict_side_of_mem R.ordConnected D.endpoint_outside hx
  have hWall : wall ∈ closure I := by
    apply closure_mono (W.inside 0)
    change wall ∈ closure (Ioc wall (W.cutoff 0))
    rw [closure_Ioc (W.wall_gap 0).ne]
    exact ⟨le_rfl,(W.wall_gap 0).le⟩
  obtain ⟨M,Rext,hM,hRext,hMphys,hRphys,hDxM⟩ := exists_regularAbsorbingLeft_scaleContinuation R D
    (W.wall_gap m).le (W.chart_subset m) (c := c) (k := k) ⟨(hSide c hc).le,hcm.le⟩
  obtain ⟨F,hFeq,_,hC⟩ := exists_regularAbsorbingLeft_CEntry_closed_backward_jets X Y G R R' D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd D
  obtain ⟨JC,_,hCwall⟩ := hC m
  let O := oneWallRegularExtendedInterval true wall (W.cutoff m)
  let C (z : I) (t x : ℝ) := F z t (oneWallRegularArgument true wall x)
  let Fv (z : I) (t x : ℝ) := M x * C z t x
  let Fvt (z : I) (t x : ℝ) := M x * (JC.jets z).time t x
  let A (z : I) (t x : ℝ) := 0 - ∫ y in wall..x, Fv z t y
  let At (z : I) (t x : ℝ) := -(∫ y in wall..x, Fvt z t y)
  let Ax (z : I) (t x : ℝ) := -Fv z t x
  let Axx (z : I) (t x : ℝ) :=
    -((-Rext x * M x) * C z t x + M x * (JC.jets z).space t x 1)
  have hKO : K ⊆ O := fun x hx => by
    change 2*wall-W.cutoff m < x ∧ x < W.cutoff m
    have hx₁ : 2*wall-r ≤ x := hx.1
    exact ⟨by linarith,hx.2.trans_lt hrr⟩
  have hOpenO : IsOpen O := isOpen_Ioo
  have hMul : Continuous (fun p : (ℝ × ℝ) × I => M p.1.2) :=
    hM.comp continuous_fst.snd
  have hMv : ContinuousOn (fun p : (ℝ × ℝ) × I => Fv p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ) :=
    hMul.continuousOn.mul JC.value
  obtain ⟨J,hEval⟩ : ∃ J : C12JointFamilyOn Q A, ∀ z t x,
      (J.jets z).time t x = At z t x ∧ (J.jets z).space t x 1 = Ax z t x ∧
      (J.jets z).hessian t x 1 1 = Axx z t x :=
    exists_absorbingLeft_weightedPrimitiveC12 hlr hOpenO hKO M (fun x => -Rext x * M x) hM
      (hRext.neg.mul hM) hDxM C JC 0
  have ht (z : I) (t x : ℝ) (hx : (t,x) ∈ Q) :
      HasDerivAt (fun s => A z s x) (At z t x) t := by
    rw [← (hEval z t x).1]
    exact (J.jets z).hasDerivAt_time t x hx
  have hxx (z : I) (t x : ℝ) (hx : (t,x) ∈ Q) :
      HasDerivAt (Ax z t) (Axx z t x) x :=
    ((hDxM x).mul ((JC.jets z).scalar_hasDerivAt_space ⟨hx.1,hKO hx.2⟩)).neg
  obtain ⟨Jp,_,hJp⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets X R hNull hc hk
  have hPhys (x : ℝ) (hx : x ∈ Ico wall (W.cutoff m)) : x ∈ Icc wall (W.cutoff m) :=
    ⟨hx.1,hx.2.le⟩
  have hPhysO (x : ℝ) (hx : x ∈ Ico wall (W.cutoff m)) : x ∈ O := by
    change 2*wall-W.cutoff m < x ∧ x < W.cutoff m
    exact ⟨by linarith [hx.1,W.wall_gap m],hx.2⟩
  have hPdiff (z : I) (t : ℝ) (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo wall (W.cutoff m)) :
      HasDerivAt (fun y => actualP t y z.val) (Ax z t x) x := by
    have hxI := W.inside m ⟨hx.1,hx.2.le⟩
    have hdiff := actualLifetimeRegularDensity_differentiableAt_start X R hNull hc hk
      (Real.toNNReal_pos.mpr ht) hxI z
    apply hdiff.hasDerivAt.congr_deriv
    have hFphys : C z t x = scalarBlockCEntry a b c k (fun t x => actualP t x z.val) t x := by
      change F z t (lowerNeumannArgument wall x) = _
      rw [lowerNeumannArgument_of_le hx.1.le,hFeq z t ht hxI]
    change deriv (fun y => actualP t y z.val) x = -(M x * C z t x)
    rw [hMphys (hPhys x (Ioo_subset_Ico_self hx)),hFphys]
    unfold scalarBlockCEntry
    field_simp [(scalarScaleDensity_pos a b c hk x).ne']
  have hEq (z : I) (t : ℝ) (ht : 0 < t) :
      EqOn (A z t) (fun x => actualP t x z.val) (Ico wall (W.cutoff m)) := by
    intro x hx
    have hPwall := actualLifetimeRegularDensityReal_dirichlet_continuousWithinAt_regularAbsorbingLeft
      X R D hWall hSide hNull hc hk ht q₀ z
    have hCpt : ContinuousOn (fun x => actualP t x z.val) (Icc wall x) := by
      intro y hy
      by_cases hye : y = wall
      · subst y
        have hsub : Icc wall x ⊆ insert wall I := by
          intro y hy
          exact W.chart_subset_state m ⟨hy.1,hy.2.trans hx.2.le⟩
        exact (hPwall.2.insert).mono hsub
      · have hyI := W.inside m ⟨lt_of_le_of_ne hy.1 (Ne.symm hye),hy.2.trans hx.2.le⟩
        exact ((actualLifetimeRegularDensity_differentiableAt_start X R hNull hc hk
          (Real.toNNReal_pos.mpr ht) hyI z).continuousAt).continuousWithinAt
    have hCont : ContinuousOn (Fv z t) (Icc wall x) :=
      hMv.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        (fun y hy => ⟨⟨ht,hPhysO y ⟨hy.1,hy.2.trans_lt hx.2⟩⟩,mem_univ z⟩)
    have hIntegrable : IntervalIntegrable (fun y => Ax z t y) volume wall x :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx.1]; exact hCont.neg)
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hCpt
      (fun y hy => hPdiff z t ht ⟨hy.1,hy.2.trans hx.2⟩) hIntegrable
    change (∫ y in wall..x, -(Fv z t y)) = _ at hInt
    rw [intervalIntegral.integral_neg,hPwall.1,sub_zero] at hInt
    simpa only [A,zero_sub] using hInt
  let U := S ×ˢ oneWallRegularExtendedInterval true wall (W.cutoff n)
  have hUK : U ⊆ Q := prod_mono Subset.rfl Ioo_subset_Icc_self
  refine ⟨A,fun z t ht x hx => hEq z t ht ⟨hx.1,hx.2.trans_lt hrr⟩,J.mono hUK,?_,?_⟩
  · intro z t ht₀ x hx₀
    have hQ : (t,x) ∈ Q :=
      ⟨ht₀,le_trans hwK.1 hx₀.1,hx₀.2⟩
    obtain ⟨h₀,h₁,h₂⟩ := hEval z t x
    change (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1
    rw [h₀,h₁,h₂]
    by_cases hxe : x = wall
    · subst x
      unfold At Ax Axx Fv
      rw [intervalIntegral.integral_same,neg_zero,hCwall z t ht₀,hRphys ⟨le_rfl,(W.wall_gap m).le⟩]
      field_simp [D.positive.ne']
      ring
    · have hx' : x ∈ Ioo wall (W.cutoff m) :=
        ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hxe),hx₀.2.trans_lt hrr⟩
      have hxI := W.inside m ⟨hx'.1,hx'.2.le⟩
      have hTE : (Jp.jets z).time t x = At z t x := by
        apply ((Jp.jets z).hasDerivAt_time t x ⟨ht₀,hxI⟩).unique
        apply (ht z t x hQ).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds ht₀] with s hs
        exact (hEq z s hs ⟨hx'.1.le,hx'.2⟩).symm
      have hXE (y : ℝ) (hy : y ∈ Ioo wall (W.cutoff m)) :
          (Jp.jets z).space t y 1 = Ax z t y :=
        ((Jp.jets z).scalar_hasDerivAt_space ⟨ht₀,W.inside m ⟨hy.1,hy.2.le⟩⟩).unique
          (hPdiff z t ht₀ hy)
      have hXXE : (Jp.jets z).hessian t x 1 1 = Axx z t x := by
        apply ((Jp.jets z).scalar_hasDerivAt_second (isOpen_Ioi.prod R.isOpen) ⟨ht₀,hxI⟩).unique
        apply (hxx z t x hQ).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
        exact (hPdiff z t ht₀ hy).deriv
      rw [← hTE,← hXE x hx',← hXXE]
      exact hJp z t x ⟨ht₀,hxI⟩
  · intro z t ht
    refine ⟨by simp [A],?_⟩
    change (J.jets z).time t wall = 0
    rw [(hEval z t wall).1]
    simp [At]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
