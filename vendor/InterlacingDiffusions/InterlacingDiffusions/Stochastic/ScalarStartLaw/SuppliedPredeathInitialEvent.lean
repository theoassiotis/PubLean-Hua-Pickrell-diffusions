module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedLiveUpperComparison

/-! The supplied predeath upper comparison on a time-zero branch.
All stochastic equations remain on the original probability and Brownian
basis, including for branches of probability zero. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Switch a bounded clock off on a time-zero event's complement. -/
theorem isStoppingTime_initialEventClock {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[ℱ 0] A)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    IsStoppingTime ℱ (fun ω => (A.piecewise r (fun _ => 0) ω : WithTop ℝ≥0)) := by
  classical
  intro t
  have hAt := ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le) A hA
  have he : {ω | (A.piecewise r (fun _ => 0) ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      (A ∩ {ω | (r ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) ∪ Aᶜ := by
    ext ω
    by_cases hm : ω ∈ A <;> simp [hm]
  rw [he]
  exact (hAt.inter (hr t)).union hAt.compl

namespace RandomInitialTwoLevelCompactStage

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {y y' : Ω → Fin (n+1) → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))} {x : ι → I}
  {G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
    (hBa (.inr i)) (hind (.inr i)) a (fun v => deriv a v-b v) E (fun ω => y' ω i)}
  (C : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G w x)

set_option quotPrecheck false
local notation "F" => RandomInitialDualClock.prefixes G
local notation "τY" => RandomInitialDualClock.stageClock F
local notation "τ" => lifetime F w x C.outer C.inner C.prefixes
local notation "κ" => clock F w x C.outer C.inner C.prefixes
local notation "Xref" => path F w x C.outer C.prefixes
local notation "Yref" => RandomInitialDualClock.path G

/-- Compare the original upper equations on one branch of the countable
initial partition. The supplied path is only read through the branch's
actual lower cutoff. Off the branch its equation is used at time zero. -/
theorem InteriorStageConstruction.supplied_pair_agreement_on_initial_event
    (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b w x y)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hy' : ∀ ω, StrictMono (y' ω))
    (hlife : ∀ᵐ ω ∂P, ω ∈ A → S.lifetime ω = RandomInitialDualClock.lifetime G ω)
    (hLower : ∀ j, ∀ᵐ ω ∂P, ω ∈ A → (τY j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ τY j ω, S.lower t ω = RandomInitialDualClock.raw F j t ω)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    ∀ᵐ ω ∂P, ω ∈ A → S.lifetime ω = τ ω ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → S.observation t ω = (Xref t ω,Yref t ω) := by
  classical
  have hStage (j : ℕ) : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ κ j ω,
      S.observation t ω = (Xref t ω,Yref t ω) := by
    let T := scalarInteriorHorizon j
    let r := A.piecewise (τY j) (fun _ => (0 : ℝ≥0))
    have hR : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) :=
      isStoppingTime_initialEventClock hA (RandomInitialDualClock.stageClock_isStoppingTime F j)
    have hRcap (ω : Ω) : r ω ≤ T := by
      by_cases ho : ω ∈ A
      · simpa only [r,piecewise_eq_of_mem _ _ _ ho] using
          RandomInitialDualClock.stageClock_le_horizon F j ω
      · rw [show r ω = (0 : ℝ≥0) from piecewise_eq_of_notMem _ _ _ ho]
        exact (scalarInteriorHorizon_pos j).le
    have hRlt : ∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < S.lifetime ω := by
      filter_upwards [hLower j,S.ae_lifetime_pos] with ω hl hp
      by_cases hm : ω ∈ A
      · simpa only [r,piecewise_eq_of_mem _ _ _ hm] using (hl hm).1
      · simpa only [r,piecewise_eq_of_notMem _ _ _ hm,WithTop.coe_zero] using hp
    obtain ⟨U⟩ := S.upper_prefix r hR ⟨T,hRcap⟩ hRlt
    let X (t : ℝ≥0) (ω : Ω) (i : ι) := (U.equation i).path t ω
    let V : SuppliedRankedReflectedPrefix P (fun i => B (.inl i)) (fun i => hB (.inl i))
        ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i))
        (fun z => Real.sqrt (2*a z)) b w X S.lower r := {
      lower := U.lower
      upper := U.upper
      equation := U.equation
      path_eq := Eventually.of_forall fun _ _ _ _ => rfl
      lower_rank := fun i => by
        filter_upwards [U.lower_rank i,U.path_eq] with ω hc he
        filter_upwards [hc,ae_restrict_mem measurableSet_Iic] with t h ht
        obtain ⟨k,hk,hc⟩ := h
        exact ⟨k,hk,(he t ht i).trans hc⟩
      upper_rank := fun i => by
        filter_upwards [U.upper_rank i,U.path_eq] with ω hc he
        filter_upwards [hc,ae_restrict_mem measurableSet_Iic] with t h ht
        obtain ⟨k,hk,hc⟩ := h
        exact ⟨k,hk,(he t ht i).trans hc⟩ }
    have hXA : StronglyAdapted ℱ X := fun t => by
      let : MeasurableSpace Ω := ℱ t
      exact (Measurable.of_eval fun i => ((U.equation i).adapted t).measurable).stronglyMeasurable
    have hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
      filter_upwards [ae_all_iff.mpr (fun i => (U.equation i).continuous_path)] with ω h
      exact continuous_pi h
    have hX₀ : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = (x i).val := by
      filter_upwards [U.path_eq,S.upper_initial] with ω hp h i
      exact (hp 0 bot_le i).trans (h i)
    let q := RandomInitialDualClock.stageSensor F j
    have hStartY (ω : Ω) (i : Fin (n+1)) : y' ω i ∈ Ioo (E.lower j) (E.upper j) :=
      (G i).initial_mem j ω
    have hq0 : ∀ᵐ ω ∂P, ω ∈ A → 0 ≤ q 0 ω :=
      Eventually.of_forall fun ω _ => (RandomInitialDualClock.stageSensor_pos_initial F j ω
        (hy' ω) (hStartY ω)).le
    have hSep (i : ι) (ω : Ω) (t : ℝ≥0) :
      lower F w C.outer j i ω t < upper F w C.outer j i ω t :=
      lower_lt_upper F w C.outer C.inner C.padded C.y_inside hy'
        (fun j ω i => (G i).initial_mem j ω) j ω t i
    have hCover : ∀ᵐ ω ∂P, ω ∈ A → boundedClosedExitTime q T ω ≤ r ω :=
      Eventually.of_forall fun ω hm => by
        change τY j ω ≤ _
        rw [show r ω = τY j ω from piecewise_eq_of_mem _ _ _ hm]
    have hInc : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ boundedClosedExitTime q T ω,
      (∀ i k, w.lower i = some k → S.lower t ω k ≤ X t ω i) ∧
      (∀ i k, w.upper i = some k → X t ω i ≤ S.lower t ω k) := by
      filter_upwards [U.path_eq,hLower j,S.ranked_incidence] with ω hP hY hi hm t ht
      have hl := (WithTop.coe_le_coe.mpr ht).trans_lt (hY hm).1
      change t ≤ τY j ω at ht
      have htr : t ≤ r ω := by simpa only [r,piecewise_eq_of_mem _ _ _ hm] using ht
      exact ⟨fun i k hk => (hi t hl).1 i k hk |>.trans_eq (hP t htr i).symm,
        fun i k hk => (hP t htr i).trans_le ((hi t hl).2 i k hk)⟩
    have hWalls : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ≤ boundedClosedExitTime q T ω, ∀ i,
      lower F w C.outer j i ω t = (w.lower i).elim (C.outer.lower j) (fun k => S.lower t ω k) ∧
        upper F w C.outer j i ω t = (w.upper i).elim (C.outer.upper j) (fun k => S.lower t ω k) := by
      filter_upwards [hLower j] with ω hl hm t ht i
      change t ≤ τY j ω at ht
      have h := (RandomInitialDualClock.walls_eq_raw F j ω ht).trans ((hl hm).2 t ht).symm
      constructor
      · cases hi : w.lower i <;>
          simp [lower,InterlacingWallIndices.wall,hi,RandomInitialDualClock.wallPath_apply,h]
      · cases hi : w.upper i <;>
          simp [upper,InterlacingWallIndices.wall,hi,RandomInitialDualClock.wallPath_apply,h]
    have h := V.compact_live_upper_agreement (C.prefixes j) hA
      (RandomInitialDualClock.stageSensor_adapted F j)
      (Eventually.of_forall (RandomInitialDualClock.stageSensor_continuous F j)) hq0
      hXA hXC hX₀ (fun i => Ioo_subset_Icc_self (C.x_inside j i)) (C.padded j).1 (C.padded j).2
      (fun i ω t _ => hSep i ω t) hCover hInc hWalls L K (hb.mono (C.outer.inside j)) hρ
      (fun s hs r hr => hnoise s (C.outer.inside j hs) r (C.outer.inside j hr))
    filter_upwards [h,C.patch,U.path_eq,hLower j,
      RandomInitialDualClock.path_eq_raw_on_common_prefix G] with ω hh hp he hl hRaw hm t ht
    obtain ⟨hClock,hX⟩ := hh hm
    have htX : t ≤ compactReflectedClock q T (C.inner.lower j) (C.inner.upper j) X ω :=
      ht.trans_eq hClock
    have htY : t ≤ τY j ω := ht.trans (clock_le_wall F w x C.outer C.inner C.prefixes j ω)
    have htr : t ≤ r ω := by simpa only [r,piecewise_eq_of_mem _ _ _ hm] using htY
    exact Prod.ext (funext fun i =>
      (he t htr i).symm.trans ((hX t htX i).1.symm.trans (hp j t ht i).1))
      (((hl hm).2 t htY).trans (hRaw j t (htY.trans
        (RandomInitialDualClock.stageClock_le_physical F j ω))).symm)
  filter_upwards [hlife,C.lifetime_eq,ae_all_iff.mpr hStage] with ω hl he hs hm
  refine ⟨(hl hm).trans he.symm,fun t ht => ?_⟩
  obtain ⟨j,hj⟩ := (lt_lifetime_iff F w x C.outer C.inner C.prefixes ω t).mp ht
  exact hs j hm t hj.le

end RandomInitialTwoLevelCompactStage
end InterlacingDiffusions.Stochastic
