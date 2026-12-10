module

public import InterlacingDiffusions.Stochastic.FoldedBrownianSpatialExit

/-! The capped inverse has continuous sample paths in physical time.
Stopping in the original spatial clock keeps the actual path in the whole
closed chart, with the required right absorption. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

theorem capped_clock_inverse_continuous {Ω : Type*} (A : Ω → C(ℝ≥0,ℝ)) (ω : Ω)
    (hA0 : A ω 0 = 0) (hA : StrictMono (A ω)) (T : ℝ≥0) :
    Continuous (fun u : ℝ => boundedClosedExitTime (fun t ω => u - A ω t) T ω) := by
  let C (u : ℝ) := boundedClosedExitTime (fun t ω => u - A ω t) T ω
  have hAT : 0 ≤ A ω T := hA0 ▸ hA.monotone (show 0 ≤ T from bot_le)
  have hM : MonotoneOn (A ω) (Icc 0 T) := hA.monotone.monotoneOn _
  have hImage : (A ω) '' Icc 0 T = Icc 0 (A ω T) := by
    rw [(A ω).continuous.continuousOn.image_Icc_of_monotoneOn (show (0 : ℝ≥0) ≤ T from bot_le) hM,hA0]
  let Q : Icc (0 : ℝ≥0) T → Icc (0 : ℝ) (A ω T) := fun s => ⟨A ω s, hImage ▸ mem_image_of_mem _ s.2⟩
  have hQ : Continuous Q := ((A ω).continuous.comp continuous_subtype_val).subtype_mk _
  have hBij : Bijective Q := by
    refine ⟨fun s t h => Subtype.ext (hA.injective (congrArg Subtype.val h)), ?_⟩
    intro z
    have hz : (z : ℝ) ∈ (A ω) '' Icc 0 T := (Set.ext_iff.mp hImage (z : ℝ)).mpr z.2
    obtain ⟨s,hs,he⟩ := hz
    exact ⟨⟨s,hs⟩,Subtype.ext he⟩
  let _ : CompactSpace (Icc (0 : ℝ≥0) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : Icc (0 : ℝ≥0) T ≃ₜ Icc (0 : ℝ) (A ω T) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Q hBij) hQ
  let U (u : ℝ) : Icc (0 : ℝ) (A ω T) :=
    ⟨max 0 (min u (A ω T)),le_max_left _ _,max_le hAT (min_le_right _ _)⟩
  have hU : Continuous U := (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  have hComp : Continuous (fun u => ((F.symm (U u)).val : ℝ≥0)) :=
    continuous_subtype_val.comp (F.symm.continuous.comp hU)
  have hEq : C = fun u => (F.symm (U u)).val := by
    funext u
    apply hA.injective
    have hF : A ω (F.symm (U u)).val = (U u).val := congrArg Subtype.val (F.apply_symm_apply (U u))
    rw [hF]
    by_cases hu : 0 ≤ u
    · simpa only [C,U,max_eq_right (le_min hu hAT)] using capped_clock_inverse_apply_min A ω hA0 hA T hu
    · have hu0 : u ≤ 0 := (lt_of_not_ge hu).le
      have h0 : C u = 0 := by
        apply le_antisymm _ bot_le
        by_contra! hp
        have hBefore := boundedClosedExitTime_before (fun t ω => u - A ω t) T ω 0 hp
        rw [hA0,sub_zero] at hBefore
        exact (not_lt_of_ge hu0) hBefore
      dsimp only [U]
      rw [h0,hA0,max_eq_left ((min_le_left _ _).trans hu0)]
  change Continuous C
  rw [hEq]
  exact hComp

theorem foldedBrownianTimeChanged_continuous {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (A : Ω → C(ℝ≥0,ℝ)) (T : ℝ≥0) (ω : Ω)
    (hBc : Continuous (B · ω)) (hA0 : A ω 0 = 0) (hA : StrictMono (A ω)) :
    Continuous (fun u => foldedBrownianTimeChangedPath B x A T u ω) :=
  continuous_abs.comp (continuous_const.add (hBc.comp (capped_clock_inverse_continuous A ω hA0 hA T)))

/-- Up to the actual spatial exit, the time-changed observation stays
in the natural-scale chart. -/
theorem foldedBrownianTimeChanged_in_spatialChart {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {x d : ℝ}
    (A : Ω → C(ℝ≥0,ℝ)) (T : ℝ≥0) (ω : Ω)
    (hBc : Continuous (B · ω)) (hA : StrictMono (A ω)) (hStart : |x + B 0 ω| ≤ d)
    {u : ℝ} (hu : u ≤ A ω (foldedBrownianSpatialExit B x d T ω)) :
    foldedBrownianTimeChangedPath B x A T u ω ∈ Icc 0 d := by
  let σ := foldedBrownianSpatialExit B x d T ω
  let τ (u : ℝ) := boundedClosedExitTime (fun t ω => u - A ω t) T ω
  have hSame : τ (A ω σ) = σ := capped_clock_inverse_eq_of_level A ω hA
    (foldedBrownianSpatialExit_le B x d T ω) rfl
  have ht : τ u ≤ σ := ((capped_clock_inverse_monotone A ω T) hu).trans_eq hSame
  exact ⟨abs_nonneg _,foldedBrownianSpatialExit_through T ω hBc hStart ht⟩

theorem foldedBrownianTimeChanged_spatialExit_eq_right {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {x d : ℝ}
    (A : Ω → C(ℝ≥0,ℝ)) (T : ℝ≥0) (ω : Ω)
    (hBc : Continuous (B · ω)) (hA : StrictMono (A ω)) (hStart : |x + B 0 ω| ≤ d)
    (hHit : foldedBrownianSpatialExit B x d T ω < T) :
    foldedBrownianTimeChangedPath B x A T (A ω (foldedBrownianSpatialExit B x d T ω)) ω = d := by
  let σ := foldedBrownianSpatialExit B x d T ω
  change |x + B (boundedClosedExitTime (fun t η => A ω σ - A η t) T ω) ω| = d
  have hσT : σ ≤ T := foldedBrownianSpatialExit_le B x d T ω
  rw [capped_clock_inverse_eq_of_level A ω hA hσT rfl]
  refine le_antisymm (foldedBrownianSpatialExit_through T ω hBc hStart le_rfl) ?_
  exact sub_nonpos.mp (boundedClosedExitTime_touch (fun t ω => d - |x + B t ω|) T ω
    (continuous_const.sub (continuous_abs.comp (continuous_const.add hBc))) hHit)

end InterlacingDiffusions.Stochastic
