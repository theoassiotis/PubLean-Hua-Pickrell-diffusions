module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularAmbientBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularConditionalProducts
public import InterlacingDiffusions.Kernel.ConditionalProductMeasure

/-! On each earlier event the literal Borel determinant gives the actual
conditional killed transition of the reflected greater-Y system. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 4
set_option Elab.async false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw GreaterYRegularCompactStage

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E)
  (hlu : l < u) (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (H : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hBa₀ hind₀)
  (hc : c ∈ Ioo l u) (hk : 0 < k)
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {primal dual : ℝ → ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u y)
  {x : Fin n → ℝ}
  (C : StageConstruction (b := primal) (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G x)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Q₀" => F.reverseAbsorbedProductBlockTest hlu hNull₀ L hb R H hc hk
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "sRank" => greaterYRankStep n
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Live" => greaterYTwoRegularLiveState n l u
local notation "K" => F.actualGreaterYTwoRegularAmbientBlockKernel (n := n) hlu hNull₀ L hb R H hc hk
local notation "d" => F.reverseAbsorbedBlockDensity hlu hNull₀ L hb R H hc hk sRank

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)
  (hPrimal : EqOn primal E.dualDrift (Icc l u))
  (hDual : EqOn dual E.drift (Icc l u))

open scoped BigOperators

local notation "boxMeasure" => fun (r z : ℝ) => Measure.pi (fun _ : Idx => volume.restrict (Icc r z))
local notation "prodTest" => fun (f : Idx → ℝ → ℝ) (w : Idx → ℝ) => ∏ j, f j (w j)

omit hNull hcross hjoint hInd hPrimal hDual in
theorem live_state_mem_twoRegular (hy : StrictMono y) :
    ∀ᵐ ω ∂P, ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < G.collisionTime ω → state C v ω ∈ Live := by
  filter_upwards [live_state_mem_observationSet C] with ω hw v hv
  obtain ⟨⟨_,hJ⟩,hXY⟩ := hw v hv
  have hOrd : StrictMono (G.path v ω) :=
    strictMono_of_no_collision (fun r => G.path r ω) (G.continuous ω)
      ((G.initial ω).symm ▸ hy) v (fun r hr => by
        by_contra hbad
        exact ((G.lt_collisionTime_iff ω v).mp hv) ⟨r,hr,hbad⟩)
  exact ⟨hXY,hOrd,mem_univ_pi.mp hJ⟩

omit C B hB ℱ hBa hind G hNull hcross hjoint hInd hPrimal hDual in
/-- Integrating an actual positive row against a test supported on a
strict terminal box recovers the signed determinant integral. -/
theorem reverseAbsorbed_ambientBlock_integral_box
    {t : ℝ≥0} (ht : 0 < t) {w : Idx → ℝ} (hw : w ∈ Live)
    (hNonneg : ∀ v ∈ O, 0 ≤ d t w v)
    {lo hi : Idx → ℝ} (hBox : Icc lo hi ⊆ O)
    (g : (Idx → ℝ) → ℝ) (hg : ∀ v ∉ Icc lo hi, g v = 0) :
    (∫ v, g v ∂K t w) = ∫ v in Icc lo hi, g v * d t w v := by
  have heq := F.actualGreaterYTwoRegularAmbientBlockKernel_apply hlu hNull₀ L hb R H hc hk ht hw
  let B₀ := Icc lo hi
  have hB₀ : MeasurableSet B₀ := measurableSet_Icc
  have hRestrict : (volume.restrict O).restrict B₀ = (volume : Measure (Idx → ℝ)).restrict B₀ := by
    rw [Measure.restrict_restrict hB₀,inter_eq_left.mpr hBox]
  have hc := (F.reverseAbsorbedBlockDensity_continuousOn_terminal hlu hNull₀ L hb R H hc hk sRank
    (NNReal.coe_pos.mpr ht) w hw.2.2).mono
      (fun v hv => mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates _ (hBox hv)))
  have hm : AEMeasurable (fun v => ENNReal.ofReal (d t w v)) ((volume.restrict O).restrict B₀) := by
    rw [hRestrict]
    exact (hc.aemeasurable hB₀).ennreal_ofReal
  calc
    _ = ∫ v in B₀, g v ∂K t w := (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = ∫ v in B₀, (ENNReal.ofReal (d t w v)).toReal • g v ∂volume.restrict O := by
      rw [heq]
      exact setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g hB₀
    _ = ∫ v in B₀, g v * d t w v := by
      rw [hRestrict]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hB₀] with v hv
      rw [ENNReal.toReal_ofReal (hNonneg v (hBox hv)),smul_eq_mul,mul_comm]

include hNull hcross hjoint hInd hPrimal hDual in
/-- The actual conditional killed SDER transition on the original
filtration. The density and its bounds are the same fixed-start rows
at the elapsed time. -/
theorem reverseAbsorbed_killedLawOn_eq_bind
    (hy : StrictMono y)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hRows : ∀ w ∈ Live, (∀ v ∈ O, 0 ≤ d (t-s : ℝ≥0) w v) ∧ K (t-s) w univ ≤ 1) :
    killedLawOn C A t = (killedLawOn C A s).bind (K (t-s)) := by
  let Δ := t-s
  have hΔ : 0 < Δ := tsub_pos_of_lt hst
  have hΔ' : (Δ : ℝ) = (t:ℝ)-s := NNReal.coe_sub hst.le
  let Alive (v : ℝ≥0) := {ω : Ω | (v : WithTop ℝ≥0) < G.collisionTime ω}
  have hAlive (v : ℝ≥0) : MeasurableSet (Alive v) :=
    ℱ.le v _ (measurableSet_survives (G := G) hNull v)
  have hZ (v : ℝ≥0) : Measurable (state C v) := ((state_adapted C v).mono (ℱ.le v)).measurable
  have hO : IsOpen O := isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) isOpen_Ioo
  have hMass (w : Idx → ℝ) : K Δ w univ ≤ 1 := by
    by_cases hw : w ∈ Live
    · exact (hRows w hw).2
    · rw [F.actualGreaterYTwoRegularAmbientBlockKernel_apply_of_notMem hlu hNull₀ L hb R H hc hk hΔ hw]
      exact zero_le
  let _ : IsFiniteKernel (K Δ) := ⟨⟨1,ENNReal.one_lt_top,hMass⟩⟩
  have hOutside (w : Idx → ℝ) : K Δ w Oᶜ = 0 :=
    F.actualGreaterYTwoRegularAmbientBlockKernel_apply_terminalCompl hlu hNull₀ L hb R H hc hk hΔ w
  have hObs : ∀ᵐ ω ∂P.restrict (A ∩ Alive t), state C t ω ∈ O := by
    have hMA : MeasurableSet A := ℱ.le s _ hA
    have hd : ContinuousOn dual J :=
      (E.regular.drift.mono (subset_univ J)).congr (fun _ hz => hDual hz)
    apply (ae_restrict_iff' (hMA.inter (hAlive t))).mpr
    have hp : ContinuousOn primal J :=
      (E.regular.dual.drift.mono (subset_univ J)).congr (fun _ hz => hPrimal hz)
    have he := state_mem_rankedInterior C E hlu hd hp hInd (zero_le.trans_lt hst)
    filter_upwards [he] with ω hw hv
    exact hw hv.2
  have hLaw (v : ℝ≥0) : killedLawOn C A v = (P.restrict (A ∩ Alive v)).map (state C v) := by
    rw [killedLawOn,Measure.restrict_restrict (hAlive v),inter_comm]
  rw [hLaw t,hLaw s]
  change _ = (K Δ ∘ₖ Kernel.const Unit ((P.restrict (A ∩ Alive s)).map (state C s))) ()
  apply measure_map_restrict_eq_kernelComp_of_smooth_products P (state C s) (state C t)
    (hZ s) (hZ t) (A ∩ Alive s) (A ∩ Alive t) _ rfl (K Δ) hO hObs hOutside
  intro lo hi hlt hBox f hf hfS
  obtain ⟨hOrd,r,z,hrz,hJ,hBoxes⟩ := rankedInteriorTerminal_box_geometry
    (greaterYFlowRankEquiv n) isOpen_Ioo ordConnected_Ioo (fun i => (hlt i).le) hBox
  let g := prodTest f
  have hzero (v : Idx → ℝ) (hv : v ∉ Icc lo hi) : g v = 0 := by
    obtain ⟨i,hi'⟩ : ∃ i, v i ∉ Icc (lo i) (hi i) := by
      by_contra! h
      exact hv ⟨fun i => (h i).1,fun i => (h i).2⟩
    have h₀ : f i (v i) = 0 := by
      by_contra ht
      exact hi' (hfS i (subset_tsupport _ ht))
    exact Finset.prod_eq_zero (f := fun j => f j (v j)) (Finset.mem_univ i) h₀
  have h := (F.reverseAbsorbed_conditional_product_terminal hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G C hcross hjoint hInd hPrimal hDual hrz hJ lo hi hBoxes hOrd f hf hfS hst A hA).2.2
  let gK (w : Idx → ℝ) := ∫ v, g v ∂K Δ w
  have hEq : ∀ᵐ ω ∂P, ω ∈ Alive s →
      gK (state C s ω) = Q₀ (boxMeasure r z) sRank g ((t:ℝ)-s) (state C s ω) := by
    filter_upwards [live_state_mem_twoRegular B hB ℱ hBa hind G C hy] with ω hw hs
    have hl : state C s ω ∈ Live := hw s hs
    rw [← hΔ']
    exact (F.reverseAbsorbed_ambientBlock_integral_box hlu hNull₀ L hb R H hc hk hΔ hl
      (hRows _ hl).1 hBox g hzero).trans
        (F.reverseAbsorbed_productTest_eq_box hlu hNull₀ L hb R H hc hk f lo hi hBoxes hfS Δ _).symm
  have hIndicator (v : ℝ≥0) (f : Ω → ℝ) :
      (∫ ω in A ∩ Alive v, f ω ∂P) =
        ∫ ω in A, (if (v : WithTop ℝ≥0) < G.collisionTime ω then f ω else 0) ∂P := by
    have he (ω : Ω) : (Alive v).indicator f ω =
        if (v : WithTop ℝ≥0) < G.collisionTime ω then f ω else 0 := by
      simp only [Set.indicator_apply,Alive,mem_ofPred_eq]
    simp_rw [← he]
    rw [integral_indicator (hAlive v),Measure.restrict_restrict (hAlive v),inter_comm]
  change (∫ ω in A ∩ Alive t, g (state C t ω) ∂P) =
      ∫ ω in A ∩ Alive s, gK (state C s ω) ∂P
  rw [hIndicator t,hIndicator s]
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hEq] with ω hω
  by_cases hs : (s : WithTop ℝ≥0) < G.collisionTime ω
  · simp only [killedTest,ite_eq_left hs]
    exact (hω hs).symm
  · simp only [killedTest,ite_eq_right hs]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
