module

public import InterlacingDiffusions.Stochastic.C12IntegratedReflectedRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRowsStopped
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageJoined

/-! The stopped signed kernel identity with the actual absorbing-right
primal rows and reflecting-right dual rows. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section Entries
variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P₀}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "Q₀" => absorbingRightProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

open GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (brownian : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hBr : ∀ i, IsBrownianReal (brownian i) P)
  (ℱr : Filtration ℝ≥0 mΩ) (hBar : ∀ i, StronglyAdapted ℱr (brownian i))
  (hindr : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => brownian i t ω-brownian i s ω) inferInstance) (ℱr s) P)
  (Wstage : ScalarOneWallExhaustion I false wall)
  {y : Ω → Fin (n+1) → ℝ}
  (F : ∀ i, ScalarOneWallFamily P (brownian (.inr i)) (hBr (.inr i)) ℱr
    (hBar (.inr i)) (hindr (.inr i)) (fun z => Real.sqrt (2*a z)) d Wstage (fun ω => y ω i))
  (Z : LowerRow ℱr n I wall y)
  (hmatch : ∀ᵐ ω ∂P, ∀ t i, Z.path t ω i = (F i).path t ω)
  (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)
  (hgap : ∀ j ω (i : Fin n), 2*δ j ≤ y ω i.succ-y ω i.castSucc)
  (hleft : ∀ j ω i, Wstage.cutoff j ≤ y ω i) (hside : ∀ z ∈ I, z < wall)
  {x : Fin n → ℝ}
  (S : ∀ j, CompactCoordinatePrefixFamily P (fun i => brownian (.inl i)) (fun i => hBr (.inl i))
    ℱr (fun i => hBar (.inl i)) (fun i => hindr (.inl i))
    (fun z => Real.sqrt (2*a z)) b (Wstage.cutoff j) wall (scalarInteriorHorizon j)
    (GreaterYOneRegularRightStage.lower Z (δ j) (Wstage.cutoff j) (scalarInteriorHorizon j))
    (GreaterYOneRegularRightStage.upper Z (δ j) (Wstage.cutoff j) (scalarInteriorHorizon j)) (fun i _ => x i))

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "κ" => (fun j => clock Z (δ j) (Wstage.cutoff j) (scalarInteriorHorizon j))

include D hd q₀ huv hEnd F hmatch hδ hgap hleft hside in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- The literal actual determinant has zero stopped increment on every
earlier event at the right-regular stage's actual common clock. The upper
coordinates use both adjacent lower walls; the lower coordinates retain
physical right reflection and have no artificial left regulator. The
stage exhaustion may differ from the analytic density exhaustion; a
larger analytic compact chart contains its whole stopped trace. -/
theorem absorbingRight_compactStage_product_block_setIntegral_increment_zero
    (hcross : ∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω-brownian i s ω)
        (fun ω => brownian k t ω-brownian k s ω) P)
    (hjoint : ∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω-brownian i s ω,brownian k t ω-brownian k s ω)) inferInstance) (ℱr s) P)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox n (n+1) KX KY))
    (rank : Matrix (Fin n) (Fin (n+1)) ℝ) (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (j : ℕ) (s t : ℝ≥0) (hst : s ≤ t) (hθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱr s] A₀) :
    let Q (r : ℝ) := Q₀ μ rank f (θ-r)
    let ρ (r : ℝ≥0) (ω : Ω) := min r (κ j ω)
    let w (r : ℝ≥0) (ω : Ω) := Sum.elim (fun i => ((S j).equation i).path r ω) (Z.path r ω)
    let Δ (ω : Ω) := Q (ρ t ω) (w (ρ t ω) ω) - Q (ρ s ω) (w (ρ s ω) ω)
    Integrable Δ P ∧ (∫ ω in A₀, Δ ω ∂P) = 0 := by
  let J := joinedEquation F Z hmatch δ hδ hgap hleft hside S t j
  let C : Set (ℝ × (Idx → ℝ)) := Icc 0 (t : ℝ) ×ˢ univ.pi (fun _ => Icc (Wstage.cutoff j) wall)
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨m,hm⟩ := W.covers (Wstage.cutoff j) (Wstage.cutoff_mem j)
  have hcutoff : W.cutoff m < Wstage.cutoff j := hm
  have hgeom : ∀ z ∈ C, 0 < θ-z.1 ∧ ∀ i, z.2 i ∈ Icc (W.lower m) (W.upper m) := by
    intro z hz
    refine ⟨sub_pos.mpr (hz.1.2.trans_lt hθ),?_⟩
    intro i
    have hi := mem_univ_pi.mp hz.2 i
    exact ⟨hcutoff.le.trans hi.1,hi.2⟩
  have htrace : ∀ᵐ ω ∂P, ∀ r ≤ min t (κ j ω), ((r : ℝ),fun i => (J i).path r ω) ∈ C := by
    filter_upwards [joinedEquation_trace F Z hmatch δ hδ hgap hleft hside S t j] with ω hm r hr
    exact ⟨⟨NNReal.coe_nonneg r,NNReal.coe_le_coe.mpr (hr.trans (min_le_left _ _))⟩,
      mem_univ_pi.mpr (hm r hr)⟩
  have hX : ∀ᵐ ω ∂P, ∀ r ≤ min t (κ j ω), ∀ i : Fin n,
      (J (.inl i)).path r ω = joinedLower (E := Wstage) Z δ j (.inl i) ω r ∨
      (J (.inl i)).path r ω = joinedUpper (E := Wstage) Z δ j (.inl i) ω r →
      ∃ k : Fin (n+1), (J (.inl i)).path r ω = (J (.inr k)).path r ω := by
    filter_upwards [joinedEquation_upper_contacts F Z hmatch δ hδ hgap hleft hside S t j] with ω hm r hr i hi
    exact hi.elim (hm r hr i).1 (hm r hr i).2
  have hY : ∀ᵐ ω ∂P, ∀ r ≤ min t (κ j ω), ∀ i : Fin (n+1),
      (J (.inr i)).path r ω = joinedLower (E := Wstage) Z δ j (.inr i) ω r ∨
      (J (.inr i)).path r ω = joinedUpper (E := Wstage) Z δ j (.inr i) ω r →
      (J (.inr i)).path r ω = wall := by
    filter_upwards [joinedEquation_lower_contacts F Z hmatch δ hδ hgap hleft hside S t j] with ω hm r hr i hi
    rcases hi with hi | hi
    · exact False.elim ((hm r hr i).1 hi)
    · exact (hm r hr i).2 hi
  let q := sensor Z (δ j) (Wstage.cutoff j)
  have hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q (scalarInteriorHorizon j) ω) ≤ min t (κ j ω) :=
    Eventually.of_forall fun _ => le_rfl
  have hm := absorbingRight_reflectedPrefix_product_block_closed_exit_setIntegral_increment_zero
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
    brownian hBr ℱr hBar hindr hcross hjoint J hKX hKXI hKY hKYI μ hμ rank f hf θ m C hC
    hgeom htrace hX hY q (sensor_adapted Z _ _) (Eventually.of_forall (sensor_continuous Z _ _))
    (scalarInteriorHorizon j) s t hst hcut A₀ hA₀
  let Q (r : ℝ) := Q₀ μ rank f (θ-r)
  let ρ (r : ℝ≥0) (ω : Ω) := min r (κ j ω)
  let w (r : ℝ≥0) (ω : Ω) := Sum.elim (fun i => ((S j).equation i).path r ω) (Z.path r ω)
  have hstate : ∀ᵐ ω ∂P, ∀ r ≤ min t (κ j ω), (fun i => (J i).path r ω) = w r ω := by
    filter_upwards [lowerOneWallEquation_path F Z hmatch δ] with ω hp r hr
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact hp j i r (hr.trans (min_le_right _ _))
  have heq : (fun ω => Q (ρ t ω) (fun i => (J i).path (ρ t ω) ω) -
      Q (ρ s ω) (fun i => (J i).path (ρ s ω) ω)) =ᵐ[P]
      (fun ω => Q (ρ t ω) (w (ρ t ω) ω) - Q (ρ s ω) (w (ρ s ω) ω)) := by
    filter_upwards [hstate] with ω h
    rw [h _ le_rfl,h _ (min_le_min hst le_rfl)]
  exact ⟨hm.1.congr heq,(integral_congr_ae (ae_restrict_of_ae heq)).symm.trans hm.2⟩

end Entries
end InterlacingDiffusions.Stochastic.ScalarStartLaw
