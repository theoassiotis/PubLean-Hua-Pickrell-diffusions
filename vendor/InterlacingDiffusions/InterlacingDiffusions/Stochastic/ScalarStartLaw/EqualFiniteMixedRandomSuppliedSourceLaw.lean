module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomSuppliedPredeath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomConditionalReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedKilledLawTransfer

/-! The actual conditional killed determinant law for supplied original
finite mixed paths and their physical lower-only death. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory Matrix Function
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw TwoRegularJointStage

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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ' : Filtration ℝ≥0 mΩ}
  {YB XB : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hYB : ∀ i, IsBrownianReal (YB i) P} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)} {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ' s) P}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ' s) P}
  {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (S : SuppliedFiniteMixedPredeathSystem P ℱ' XB YB hXB hYB hXBa hYBa hindX hindY
    a b A.dualDrift l u x y)

local notation "Idx" => Fin (n+1) ⊕ Fin (n+1)
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Ki" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "K" => finiteMixedEqualAmbientSemigroupKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Proc" => Construction (P := P) (𝒢 := ℱ') (ℱ := ℱ') (YB := YB) (hYB := hYB)
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    a b A.dualDrift l u x y

include R hlu Dₗ Dᵤ L hb LY hbY in
/-- The actual supplied system and its compact-stage construction give
the same physical lifetime and the same pair on every live prefix. -/
theorem suppliedFiniteMixedPredeath_agrees (C : Proc)
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N) :
    S.lifetime =ᵐ[P] C.lifetime ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
        C.observation t ω = S.observation t ω := by
  obtain ⟨Lσ,hσ⟩ := exists_compact_noise_lipschitz A
  have hd := dual_lipschitzOn_Icc A hlu LY hbY
  have hStages (j : ℕ) := C.supplied_lower_stages_agree
    (hYJ := hYBa) (hindYJ := hindY) Lσ LY hσ hd hNull' S.lifetime_isStoppingTime
    S.lower_adapted S.lower_initial S.lower_live S.lower_death S.lower_prefix j
  obtain ⟨hLife,hY⟩ := C.supplied_lower_lifetime_and_path_agree S.lower_live hStages
  obtain ⟨U,hPair,hPush⟩ := C.supplied_predeath_agreement_of_lower_path R Dₗ Dᵤ L hb
    hLife hY S.upper_initial S.upper_live S.interlaces S.upper_prefix
  exact ⟨hLife,hPair⟩

include F in
private theorem finiteMixed_equal_supplied_killedEventLaw_eq_bind_of_initialCap [P.IsComplete]
    {c : ℝ} (hc : c ∈ I) (hCap : ∀ ω i, y ω i < c)
    (hx : ∀ i, x i ∈ J) (hy : ∀ ω i, y ω i ∈ J)
    (hyM : Measurable[ℱ' 0] y) (hyRank : ∀ ω, StrictMono (y ω))
    (hxy : ∀ ω, equalInterlaces x (y ω))
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hcross : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (s t : ℝ≥0) (hst : s < t) (U₀ : Set Ω) (hU₀ : MeasurableSet[ℱ' s] U₀) :
    S.killedEventLaw U₀ t = (S.killedEventLaw U₀ s).bind (K (t-s)) := by
  obtain ⟨C⟩ := exists_construction_of_initialCap
    (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    A R Dₗ Dᵤ L LY hb hbY hNull' le_rfl hc hCap hx hy hyM hyRank hxy
  have hPatch := C.upperPatch_of_bcPlus R Dₗ Dᵤ L hb
  obtain ⟨hLife,hPair⟩ := suppliedFiniteMixedPredeath_agrees (hlu := hlu) (Dₗ := Dₗ) (Dᵤ := Dᵤ) (R := R)
    (L := L) (hb := hb) (LY := LY) (hbY := hbY) S C hNull'
  have hMid : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hMid
  obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ => hNull N) R hMid E
  obtain ⟨V₀⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ => hNull N) RY hMid E
  have hU₀' : MeasurableSet U₀ := ℱ'.le s _ hU₀
  rw [S.killedEventLaw_eq_constructed_of_agreement C hLife hPair U₀ hU₀' t,
    S.killedEventLaw_eq_constructed_of_agreement C hLife hPair U₀ hU₀' s]
  exact F.finiteMixed_equal_random_killedEventLaw_eq_bind X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
    L hb LY hbY hρ hNoise X₀ C (hYJ := hYBa) (hindYJ := hindY) hPatch U V₀
    hNull' hPaths hcross hjoint hInd s t hst U₀ hU₀

include F in
/-- The literal killed determinant is the transition on every earlier
event of the supplied original joint filtration. The statement uses
no coordinates of the supplied system at or after its lower death. -/
theorem finiteMixed_equal_random_supplied_killedEventLaw_eq_bind [P.IsComplete]
    (hx : ∀ i, x i ∈ I) (hy : ∀ ω i, y ω i ∈ Icc l u)
    (hyM : Measurable[ℱ' 0] y) (hyRank : ∀ ω, StrictMono (y ω))
    (hxy : ∀ ω, equalInterlaces x (y ω))
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hcross : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (s t : ℝ≥0) (hst : s < t) (U₀ : Set Ω) (hU₀ : MeasurableSet[ℱ' s] U₀) :
    S.killedEventLaw U₀ t = (S.killedEventLaw U₀ s).bind (K (t-s)) := by
  obtain ⟨c,hc,hCap⟩ := exists_initialCap_of_upperInterior hx hxy
  exact F.finiteMixed_equal_supplied_killedEventLaw_eq_bind_of_initialCap X Y hlu Dₗ Dᵤ Y₀
    hNull R RY DY L hb LY hbY hρ hNoise X₀ S hc hCap (fun i => Ioo_subset_Icc_self (hx i)) hy
    hyM hyRank hxy hNull' hPaths hcross hjoint hInd s t hst U₀ hU₀

include F in
/-- The supplied fixed-start killed law is the original block kernel, including
initial coordinates at their permitted reflecting endpoints. -/
theorem finiteMixed_equal_fixed_supplied_killedLaw_eq_kernel [P.IsComplete]
    {y₀ : Fin (n+1) → ℝ}
    (hyStart : ∀ ω, y ω = y₀)
    (hx : ∀ i, x i ∈ J) (hy : ∀ i, y₀ i ∈ Ico l u)
    (hyRank : StrictMono y₀) (hxy : equalInterlaces x y₀)
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hcross : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (t : ℝ≥0) : S.killedEventLaw univ t = K t (Sum.elim x y₀) := by
  have hLife : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < S.lifetime ω := by
    filter_upwards [S.lower_death] with ω hω
    by_contra! h
    have hZero : S.lifetime ω = (0 : WithTop ℝ≥0) := le_antisymm h bot_le
    exact (lt_irrefl (0 : ℝ≥0)) (hω 0 hZero).1
  have hSurvive : {ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < S.lifetime ω} =ᵐ[P] univ := by
    exact hLife.mono fun _ h => by simp [h]
  have hStart : S.blockPath 0 =ᵐ[P] (fun _ => Sum.elim x y₀) := by
    filter_upwards [S.upper_initial,S.lower_initial] with ω hu hl
    unfold SuppliedFiniteMixedPredeathSystem.blockPath
    rw [funext hu,hl,hyStart ω]
  have hPoint : S.killedEventLaw univ 0 = Measure.dirac (Sum.elim x y₀) := by
    unfold SuppliedFiniteMixedPredeathSystem.killedEventLaw
    rw [univ_inter,Measure.restrict_congr_set hSurvive,Measure.restrict_univ,
      Measure.map_congr hStart,Measure.map_const,measure_univ,one_smul]
  rcases eq_zero_or_pos t with rfl | ht
  · rw [hPoint,finiteMixedEqualAmbientSemigroupKernel,ite_eq_left rfl,Kernel.id_apply]
  let dmax := Finset.univ.sup' Finset.univ_nonempty y₀
  have hMax (i : Fin (n+1)) : y₀ i ≤ dmax := Finset.le_sup' y₀ (Finset.mem_univ i)
  have hMaxU : dmax < u :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => (hy i).2
  let c := (dmax+u)/2
  have hc : c ∈ I := ⟨by dsimp [c]; linarith only [(hy 0).1,hMax 0,hMaxU],
    by dsimp [c]; linarith only [hMaxU]⟩
  have hCap (ω : Ω) (i : Fin (n+1)) : y ω i < c := by
    rw [hyStart ω]
    dsimp [c]
    linarith only [hMax i,hMaxU]
  have hStep := F.finiteMixed_equal_supplied_killedEventLaw_eq_bind_of_initialCap
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ S hc hCap hx
    (fun ω i => by rw [hyStart ω]; exact ⟨(hy i).1,(hy i).2.le⟩)
    (show Measurable[ℱ' 0] y from by
      rw [show y = fun _ => y₀ from funext hyStart]
      exact measurable_const)
    (fun ω => hyStart ω ▸ hyRank) (fun ω => hyStart ω ▸ hxy)
    hNull' hPaths hcross hjoint hInd 0 t ht univ MeasurableSet.univ
  rw [tsub_zero,hPoint,Measure.dirac_bind (Kernel.measurable _)] at hStep
  exact hStep

include F in
/-- On the interior carrier at deterministic times, the supplied original
system has the literal killed transition on each earlier filtration event. -/
theorem finiteMixed_equal_random_supplied_killedCarrier_eq_bind [P.IsComplete]
    (hx : ∀ i, x i ∈ I) (hy : ∀ ω i, y ω i ∈ I)
    (hyM : Measurable[ℱ' 0] y) (hyRank : ∀ ω, StrictMono (y ω))
    (hxy : ∀ ω, equalInterlaces x (y ω))
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hcross : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (z₀ : Live) (s t : ℝ≥0) (hst : s < t) (U₀ : Set Ω) (hU₀ : MeasurableSet[ℱ' s] U₀) :
    nnrealKilledCarrierMeasure (P.restrict U₀) z₀ S.observation S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict U₀) z₀ S.observation S.lifetime s).bind (Ki (t-s)) := by
  have hyClosed (ω : Ω) (i : Fin (n+1)) : y ω i ∈ J := Ioo_subset_Icc_self (hy ω i)
  obtain ⟨C⟩ := exists_construction
    (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    A R Dₗ Dᵤ L LY hb hbY hNull' le_rfl hx hyClosed hyM hyRank hxy
  have hPatch := C.upperPatch_of_bcPlus R Dₗ Dᵤ L hb
  obtain ⟨hLife,hPair⟩ := suppliedFiniteMixedPredeath_agrees (hlu := hlu) (Dₗ := Dₗ) (Dᵤ := Dᵤ) (R := R)
    (L := L) (hb := hb) (LY := LY) (hbY := hbY) S C hNull'
  have hRead (r : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict U₀) z₀ C.observation C.lifetime r =
        nnrealKilledCarrierMeasure (P.restrict U₀) z₀ S.observation S.lifetime r :=
    nnrealKilledCarrierMeasure_congr_live z₀ hLife.symm hPair U₀ r
      (by simpa only [Real.toNNReal_coe] using
        ℱ'.le r _ (S.lifetime_isStoppingTime.measurableSet_gt r))
  rw [← hRead t,← hRead s]
  apply finiteMixed_equal_random_killedCarrier_eq_bind X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
    hρ hNoise X₀ C z₀ s t U₀
    (finiteMixed_random_fixedTime_live (hYJ := hYBa) (hindYJ := hindY) C hPatch hInd hx hy)
  have hAmbient := F.finiteMixed_equal_random_supplied_killedEventLaw_eq_bind X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ S hx hyClosed hyM hyRank hxy hNull' hPaths hcross hjoint
    hInd s t hst U₀ hU₀
  have hU₀' : MeasurableSet U₀ := ℱ'.le s _ hU₀
  rw [S.killedEventLaw_eq_constructed_of_agreement C hLife hPair U₀ hU₀' t,
    S.killedEventLaw_eq_constructed_of_agreement C hLife hPair U₀ hU₀' s] at hAmbient
  exact hAmbient

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
