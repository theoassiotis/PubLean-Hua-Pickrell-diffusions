module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularPairSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularTerminalProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperKernel
public import InterlacingDiffusions.Kernel.LiveYProjection
public import InterlacingDiffusions.Kernel.TerminalFibreTonelli

/-! The physical closed-pair projection onto the actual lower reflected
collision-killed kernel, from the signed compact terminal-gap identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option Elab.async false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

variable {n : ℕ}
local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "relation" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => twoRegularGreaterYBlockLiveSet l u n
local notation "Terminal" => interlacingLiveSet relation I I
local notation "Lower" => interiorStrictChamber J (n+1)
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "raw" => F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk (greaterYRankStep n)
local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "Q" => F.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull L hb R G hc hk
local notation "KY" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hb R
local notation "Π" => liveYProjectionKernel relation J J

/-- The nonnegative literal closed physical row projects to the actual
reflected Karlin--McGregor density on the interior lower chamber. -/
theorem map_snd_actualTwoRegularGreaterYBlockKernel
    {t : ℝ≥0} (ht : 0 < t) (w : Pair)
    (hNonneg : ∀ z ∈ O, 0 ≤ raw (t : ℝ) (Sum.elim w.val.1 w.val.2) z) :
    Measure.map (fun z : Pair => z.val.2)
      (F.actualTwoRegularGreaterYBlockKernel hlu hNull L hb R G hc hk ⟨t,ht⟩ w) =
      ((volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber I (n+1))).withDensity
        (fun z => ENNReal.ofReal (determinantKernel (p t) w.val.2 z)) := by
  let μx := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  let μy := Measure.pi (fun _ : Fin (n+1) => (volume : Measure ℝ))
  let W := interiorStrictChamber I (n+1)
  let q (z : (Fin n → ℝ) × (Fin (n+1) → ℝ)) :=
    raw (t : ℝ) (Sum.elim w.val.1 w.val.2) (Sum.elim z.1 z.2)
  have hS : MeasurableSet Terminal := interlacingLiveSet_measurableSet
    (isClosed_greaterYInterlacing n) isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hW : MeasurableSet W := (isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet
  have hSections (xp : Fin n → ℝ) (z : Fin (n+1) → ℝ) :
      (xp,z) ∈ Terminal ↔ xp ∈ fibre z ∧ z ∈ W := by
    constructor
    · intro h
      exact ⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,h.2.1,h.2.2.2⟩
    · rintro ⟨hxp,hz⟩
      refine ⟨fun i => ⟨hxp.1 i,hxp.2 i⟩,hz.1,?_,hz.2⟩
      intro i
      exact ordConnected_Ioo.out (hz.2 i.castSucc) (hz.2 i.succ) ⟨hxp.1 i,hxp.2 i⟩
  have hMeas : Measurable ((Terminal).indicator q) := by
    let e (z : (Fin n → ℝ) × (Fin (n+1) → ℝ)) :
        (ScalarPositiveTime × Pair) × ((Fin n → ℝ) × (Fin (n+1) → ℝ)) := ((⟨t,ht⟩,w),z)
    have he : Measurable e := (measurable_const.prodMk measurable_const).prodMk measurable_id
    have hm : Measurable q :=
      (F.measurable_reverseAbsorbedBlockDensity_joint hlu hNull L hb R G hc hk relation (greaterYRankStep n)).comp he
    exact hm.indicator hS
  have hN (z : Fin (n+1) → ℝ) (hz : z ∈ W) :
      ∀ᵐ xp ∂μx.restrict (fibre z), 0 ≤ q (xp,z) := by
    have hNe : ∀ᵐ xp ∂μx.restrict (fibre z), ∀ i j, xp i ≠ z j := by
      apply ae_restrict_of_ae
      exact ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
        Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i (z j))
    filter_upwards [ae_restrict_mem (μ := μx) (measurableSet_Icc (a := lower z) (b := upper z)),hNe]
      with xp hxp hn
    apply hNonneg
    refine ⟨strictMono_greaterYFlowRankEquiv xp z (fun i =>
      ⟨lt_of_le_of_ne (hxp.1 i) (hn i i.castSucc).symm,
        lt_of_le_of_ne (hxp.2 i) (hn i i.succ)⟩),?_⟩
    intro j
    rcases hj : greaterYFlowRankEquiv n j with i | i
    · simpa only [Function.comp_apply,hj,Sum.elim_inl] using
        (ordConnected_Ioo.out (hz.2 i.castSucc) (hz.2 i.succ) ⟨hxp.1 i,hxp.2 i⟩)
    · simpa only [Function.comp_apply,hj,Sum.elim_inr] using hz.2 i
  have hP (z : Fin (n+1) → ℝ) (hz : z ∈ W) :
      IntegrableOn (fun xp => q (xp,z)) (fibre z) μx ∧
      (∫ xp in fibre z, q (xp,z) ∂μx) = determinantKernel (p t) w.val.2 z := by
    have hh := F.integral_reverseAbsorbedBlockDensity_terminal hlu hNull L hb R G hc hk
      (NNReal.coe_pos.mpr ht) w.val.1 w.val.2 z w.property.2.2.1 w.property.2.2.2 hz.2 hz.1.monotone
    simpa only [q,μx,Real.toNNReal_coe,volume_pi] using hh
  have hMarg := map_snd_withDensity_restrict_of_terminal_fibres μx μy Terminal W fibre
    hS hW (fun _ _ => measurableSet_Icc) hSections q (determinantKernel (p t) w.val.2)
    hMeas hN hP
  rw [show (fun z : Pair => z.val.2) = Prod.snd ∘ Subtype.val from rfl,
    ← Measure.map_map measurable_snd measurable_subtype_coe]
  change Measure.map Prod.snd (Measure.map
    (Subtype.val : interlacingLiveSet relation J J → (Fin n → ℝ) × (Fin (n+1) → ℝ))
    (F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk relation
      (isClosed_greaterYInterlacing n) (greaterYRankStep n) ⟨t,ht⟩ w)) = _
  rw [F.map_actualReverseAbsorbedBlockKernel_apply hlu hNull L hb R G hc hk relation
      (isClosed_greaterYInterlacing n) (greaterYRankStep n) ⟨t,ht⟩ w]
  simpa only [terminalInterlacingVolume,μx,μy,q,W,volume_pi] using hMarg

/-- At every time, the actual closed pair row has the original physical
collision-killed lower transition as its second-coordinate marginal. -/
theorem map_snd_actualGreaterYTwoRegularPairSemigroup
    (hNonneg : ∀ (t : ℝ≥0), 0 < t → ∀ w : Pair, ∀ z ∈ O,
      0 ≤ raw (t : ℝ) (Sum.elim w.val.1 w.val.2) z)
    (t : ℝ≥0) (w : Pair) :
    Measure.map (fun z : Pair => z.val.2) (Q t w) =
      Measure.map (Subtype.val : Lower → (Fin (n+1) → ℝ)) (KY t (liveYProjection w)) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualGreaterYTwoRegularPairSemigroup_zero hlu hNull L hb R G hc hk,
      F.actualTwoRegularUpperKernel_zero hlu hNull L hb R,Kernel.id_apply,Kernel.id_apply]
    have hmap : Measurable (fun z : Pair => z.val.2) := measurable_snd.comp measurable_subtype_coe
    change Measure.map (fun z : Pair => z.val.2) (Measure.dirac w) =
      Measure.map (Subtype.val : Lower → _) (Measure.dirac
        (⟨w.val.2,w.property.2.1,w.property.2.2.2⟩ : Lower))
    rw [Measure.map_dirac' hmap,Measure.map_dirac' measurable_subtype_coe]
  rw [actualGreaterYTwoRegularPairSemigroup,dite_eq_left ht,
    F.map_snd_actualTwoRegularGreaterYBlockKernel hlu hNull L hb R G hc hk ht w (hNonneg t ht w),
    F.map_actualTwoRegularUpperKernel_pos hlu hNull L hb R ht (liveYProjection w)]
  rfl

/-- The literal two-regular greater-Y semigroup projects onto the actual
closed physical reflected collision-killed lower semigroup. -/
theorem actualGreaterYTwoRegularPairSemigroup_project_y
    (hNonneg : ∀ (t : ℝ≥0), 0 < t → ∀ w : Pair, ∀ z ∈ O,
      0 ≤ raw (t : ℝ) (Sum.elim w.val.1 w.val.2) z)
    (t : ℝ≥0) : Π ∘ₖ Q t = KY t ∘ₖ Π := by
  unfold liveYProjectionKernel
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap]
  ext1 w
  apply (MeasurableEmbedding.subtype_coe
    (measurableSet_twoRegularUpperState (l := l) (u := u) (m := n+1))).map_injective
  rw [Kernel.map_apply _ measurable_liveYProjection,Kernel.comap_apply,
    Measure.map_map measurable_subtype_coe measurable_liveYProjection]
  exact F.map_snd_actualGreaterYTwoRegularPairSemigroup hlu hNull L hb R G hc hk hNonneg t w


end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
