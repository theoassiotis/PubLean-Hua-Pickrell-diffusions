module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedConditionalLaw

/-! The all-time finite mixed transition on the ambient ranked coordinates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P₀) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind A)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "mid" => (l+u)/2
local notation "mhat" => scalarScaleDensity a b mid 1
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ' : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ' s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ' s) P}

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "Live" => finiteMixedEqualLiveCarrier (n+1) l u
local notation "p" => finiteMixedEqualAmbientDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "K" => finiteMixedEqualAmbientBlockKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

/-- At time zero the observation is unchanged. At positive times the
source determinant is the subprobability density on the strict chamber. -/
def finiteMixedEqualAmbientSemigroupKernel (t : ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) :=
  if t = 0 then Kernel.id else K t

local notation "Q" => finiteMixedEqualAmbientSemigroupKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

include F hYB hYBa hindY hXB hXBa hindX in
/-- Chapman–Kolmogorov at the actual lower killing time, including
at half-closed starts having contact with a genuine reflector. -/
theorem finiteMixedEqualAmbientSemigroupKernel_add [P.IsComplete]
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (s t : ℝ≥0) : Q (s+t) = Q t ∘ₖ Q s := by
  classical
  rcases eq_zero_or_pos s with rfl | hs
  · simp [finiteMixedEqualAmbientSemigroupKernel]
  rcases eq_zero_or_pos t with rfl | ht
  · simp [finiteMixedEqualAmbientSemigroupKernel]
  have hst : 0 < s+t := add_pos hs ht
  simp only [finiteMixedEqualAmbientSemigroupKernel,ite_eq_right hs.ne',ite_eq_right ht.ne',
    ite_eq_right hst.ne']
  ext1 w
  rw [Kernel.comp_apply]
  by_cases hw : w ∈ Live
  · obtain ⟨C,G,_,_,hLaw⟩ := F.exists_finiteMixed_equal_sder_with_sourceBlock
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      (hYB := hYB) (hYBa := hYBa) (hindY := hindY) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (x := fun i => w (.inl i)) (y := fun j => w (.inr j))
      hNull' hPaths hcross hjoint hInd (fun i => hw.2.2 (.inl i))
      (fun j => hw.2.2 (.inr j)) hw.2.1 hw.1
    have hc : mid ∈ I := ⟨by linarith,by linarith⟩
    obtain ⟨E⟩ := exists_scalarInteriorExhaustion isOpen_Ioo ordConnected_Ioo hc
    obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
      (fun N _ hn => hNull N hn) R hc E
    obtain ⟨V⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
      (fun N _ hn => hNull N hn) RY hc E
    have hw' : Sum.elim (fun i : Fin (n+1) => w (.inl i)) (fun j => w (.inr j)) = w := by
      funext i
      cases i <;> rfl
    have hRow (r : ℝ≥0) (hr : 0 < r) : C.killedLaw r = K r w := by
      have h := (hLaw r hr).2
      rw [hw'] at h
      rw [finiteMixedEqualAmbientBlockKernel_apply X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
        L hb LY hbY hρ hNoise X₀ hr hw]
      exact h
    have h := F.finiteMixed_equal_killedEventLaw_eq_bind X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
      L hb LY hbY hρ hNoise X₀ C G U V hNull' hPaths hcross hjoint hInd
      s (s+t) (lt_add_of_pos_right s ht) univ MeasurableSet.univ
    simp only [univ_inter,add_tsub_cancel_left] at h
    change C.killedLaw (s+t) = (C.killedLaw s).bind (K t) at h
    rwa [hRow (s+t) hst,hRow s hs] at h
  · have hzero (r : ℝ≥0) (hr : 0 < r) : K r w = 0 := by
      unfold finiteMixedEqualAmbientBlockKernel
      rw [densityKernel_apply _ (measurable_finiteMixedEqualAmbientDensity X Y hlu Dₗ Dᵤ Y₀
        hNull R RY DY L hb LY hbY hρ hNoise X₀ r hr)]
      have h : p r w = 0 := by
        funext z
        exact indicator_of_notMem (fun hz => hw hz.1) _
      rw [h,withDensity_zero]
    rw [hzero (s+t) hst,hzero s hs,Measure.bind_zero_left]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
