module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightAmbientBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYBlockTerminalDensity

/-! Regroup the genuine absorbing-right block into the typed physical
pair carrier used by the weighted and normalized links. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Weak greater-Y interlacing with a strict lower row on the original
half-closed interval. Both rows may contain a physical wall contact. -/
abbrev greaterYOneRegularRightPairState (n : ℕ) (I : Set ℝ) (wall : ℝ) :=
  interlacingLiveSet {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
    (insert wall I) (insert wall I)

variable {n : ℕ} {I : Set ℝ} {wall : ℝ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Pair" => (Fin n → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => greaterYOneRegularRightPairState n I wall
local notation "LiveSum" => greaterYOneRegularRightLiveState n I wall
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "e" => MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)

/-- Combine the coordinates of the two rows without changing their
indices or their physical starting positions. -/
def greaterYOneRegularRightPackLive (w : Live) : Idx → ℝ := Sum.elim w.val.1 w.val.2

theorem measurableSet_greaterYOneRegularRightPairState (hI : MeasurableSet I) :
    MeasurableSet Live := by
  have h := (measurableSet_greaterYOneRegularRightLiveState n hI wall).preimage (e).symm.measurable
  convert h using 1
  ext z
  change greaterYInterlaces z.1 z.2 ∧ StrictMono z.2 ∧
    (∀ i, z.1 i ∈ insert wall I) ∧ (∀ j, z.2 j ∈ insert wall I) ↔
    greaterYInterlaces z.1 z.2 ∧ StrictMono z.2 ∧ ∀ i, Sum.elim z.1 z.2 i ∈ insert wall I
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => Sum.rec h.1 h.2,
    fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩⟩

theorem measurableEmbedding_greaterYOneRegularRightPackLive (hI : MeasurableSet I) :
    MeasurableEmbedding (greaterYOneRegularRightPackLive (n := n) (I := I) (wall := wall)) :=
  (e).symm.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe
    (measurableSet_greaterYOneRegularRightPairState (n := n) (wall := wall) hI))

theorem range_greaterYOneRegularRightPackLive :
    range (greaterYOneRegularRightPackLive (n := n) (I := I) (wall := wall)) = LiveSum := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.property.1,z.property.2.1,Sum.rec z.property.2.2.1 z.property.2.2.2⟩
  · intro hw
    refine ⟨⟨e w,hw.1,hw.2.1,fun i => hw.2.2 (.inl i),fun i => hw.2.2 (.inr i)⟩,?_⟩
    exact (e).symm_apply_apply w

theorem rankedInteriorTerminal_subset_greaterYOneRegularRightLiveState : O ⊆ LiveSum := by
  intro w hw
  have hInter : greaterYInterlaces (fun i => w (.inl i)) (fun i => w (.inr i)) := by
    let r := greaterYFlowRankEquiv n
    have h := (mem_weakChamber_iff_rankedTerminalGreaterY (w ∘ r)).mp hw.1.monotone
    change greaterYInterlaces (rankedTerminalPairEquiv r (w ∘ r)).1
      (rankedTerminalPairEquiv r (w ∘ r)).2 at h
    have hX : (rankedTerminalPairEquiv r (w ∘ r)).1 = fun i => w (.inl i) := by
      funext i
      simp only [rankedTerminalPairEquiv_fst_apply,Function.comp_apply,Equiv.apply_symm_apply]
    have hY : (rankedTerminalPairEquiv r (w ∘ r)).2 = fun i => w (.inr i) := by
      funext i
      simp only [rankedTerminalPairEquiv_snd_apply,Function.comp_apply,Equiv.apply_symm_apply]
    simpa only [hX,hY] using h
  have hInjective : Injective w := by
    intro i j he
    apply (greaterYFlowRankEquiv n).symm.injective
    apply hw.1.injective
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he
  exact ⟨hInter,(monotone_greaterYInterlaces_Y hInter).strictMono_of_injective
    (hInjective.comp Sum.inr_injective),fun i =>
    mem_insert_of_mem wall (rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hw i)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "emb" => measurableEmbedding_greaterYOneRegularRightPackLive (n := n) (wall := wall) R.isOpen.measurableSet
local notation "pack" => greaterYOneRegularRightPackLive (n := n) (I := I) (wall := wall)
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

/-- The physical pair kernel is the actual ambient kernel read out on
the Borel product carrier. -/
def actualGreaterYOneRegularRightPairKernel (t : ℝ≥0) : Kernel Live Live :=
  ((K t).comap pack (emb).measurable).comapRight emb

local notation "Q" => actualGreaterYOneRegularRightPairKernel (n := n) X Y G R R' D' hNull
  hc hk L hbd hρ hNoise u v

@[simp] theorem actualGreaterYOneRegularRightPairKernel_zero : Q 0 = Kernel.id := by
  unfold actualGreaterYOneRegularRightPairKernel
  rw [actualGreaterYOneRegularRightAmbientBlockKernel_zero]
  apply Kernel.ext
  intro w
  apply (emb).map_injective
  rw [Kernel.comapRight_apply,(emb).map_comap,Kernel.comap_apply,
    Kernel.id_apply,Kernel.id_apply,Measure.map_dirac' (emb).measurable]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_dirac_iff ((emb).measurableSet_range)).mpr (mem_range_self w)

include D hd q₀ huv hN in
/-- The typed physical kernel has exactly the ambient sum-coordinate
law on every legal start and at every nonnegative time. -/
theorem map_actualGreaterYOneRegularRightPairKernel (t : ℝ≥0) (w : Live) :
    Measure.map pack (Q t w) = K t (pack w) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYOneRegularRightPairKernel_zero,actualGreaterYOneRegularRightAmbientBlockKernel_zero,
      Kernel.id_apply,Kernel.id_apply,Measure.map_dirac' (emb).measurable]
  rw [actualGreaterYOneRegularRightPairKernel,Kernel.comapRight_apply,(emb).map_comap,Kernel.comap_apply]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [range_greaterYOneRegularRightPackLive]
  have hTerm : ∀ᵐ z ∂K t (pack w), z ∈ O := by
    rw [ae_iff]
    exact actualGreaterYOneRegularRightAmbientBlockKernel_apply_terminalCompl X Y G R R' D D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hN ht (pack w)
  exact hTerm.mono fun _ hz => rankedInteriorTerminal_subset_greaterYOneRegularRightLiveState hz

include D hd q₀ huv hN in
/-- Mapping to the usual product coordinates regroups the two actual
ambient rows without a change of carrier or measure normalization. -/
theorem map_subtype_actualGreaterYOneRegularRightPairKernel (t : ℝ≥0) (w : Live) :
    Measure.map (Subtype.val : Live → Pair) (Q t w) = Measure.map e (K t (pack w)) := by
  rw [← map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hN t w,Measure.map_map (e).measurable (emb).measurable]
  rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
