module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedPredeathSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedKilledLawTransfer
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedKilledLaw
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalFibre
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibre

/-! The killed source block law from arbitrary fixed live pairs, including
initial upper and lower wall contact in the two nonregular orientations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialTwoLevelCompactStage

private theorem exists_rankedReference_of_fixedLowerStart
    {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} (E₀ : ScalarInteriorExhaustion I c)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k v : ℝ} (hk : 0 < k) (hv : v ∈ I)
    (w : InterlacingWallIndices ι (Fin (n+1)))
    (hL : (∀ i, ∃ l, w.lower i = some l) ∨ scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : (∀ i, ∃ u, w.upper i = some u) ∨ scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|)
    (x : ι → I) (y : Fin (n+1) → ℝ) (hyI : ∀ i, y i ∈ I) (hy : StrictMono y)
    (hInitL : ∀ i j, w.lower i = some j → y j ≤ (x i).val)
    (hInitU : ∀ i j, w.upper i = some j → (x i).val ≤ y j) :
    ∃ (E : ScalarInteriorExhaustion I c)
      (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
        (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun _ => y i)),
      Nonempty (InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
        (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G w x) := by
  obtain ⟨E,hE⟩ := E₀.exists_with_initial_compact (Set.finite_range y).isCompact (Set.range_subset_iff.mpr hyI)
  have hG (i : Fin (n+1)) :
      Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
        (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun _ => y i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i)) hNull
      R.dual Ly hyb hρ Kσ hnoise E _ stronglyMeasurable_const (fun _ => hE ⟨i,rfl⟩)
  let G := fun i => (hG i).some
  exact ⟨E,G,exists_interiorStageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G w x
    R hNull hc hk hv hL hU Lb Kσ hb hρ hnoise (fun _ => hy) (fun _ => hInitL) (fun _ => hInitU)⟩

private theorem fixedStart_killedLaw_eq_kernel_of_bind
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set V}
    (z : S) (Z : ℝ≥0 → Ω → V) (τ : Ω → WithTop ℝ≥0)
    (hz : ∀ᵐ ω ∂P, Z 0 ω = z.val) (hτ : ∀ᵐ ω ∂P, 0 < τ ω)
    (K : ℝ≥0 → Kernel S S) (hK₀ : K 0 = Kernel.id)
    (hBind : ∀ t : ℝ≥0, 0 < t → nnrealKilledCarrierMeasure P z Z τ t =
      (nnrealKilledCarrierMeasure P z Z τ 0).bind (K t)) (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z Z τ t = K t z := by
  have h0 := nnrealKilledCarrierMeasure_zero_eq_dirac P z Z τ hz hτ
  rcases eq_zero_or_pos t with rfl | ht
  · rw [NNReal.coe_zero,h0,hK₀,Kernel.id_apply]
  · rw [hBind t ht,h0,Measure.dirac_bind (Kernel.measurable _) z]

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

section Unequal

variable (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (z : UnequalInitialLive I (n+1))

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "X" => (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I))
local notation "Y" => z.val.2
local notation "K" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull₀ hc hk

variable (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b (InterlacingWallIndices.unequal (n+1))
    (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I)) (fun _ => z.val.2))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|)

include hv hLower hUpper hNull hInd hcross hjoint hb hyb hρ hnoise

/-- Proposition 2.9 in the nonregular regime for a supplied pair from
any fixed live configuration. All interlacing inequalities at the start are weak. -/
theorem suppliedFixedUnequal_killedLaw_eq_bind_block_of_nonregular_BC
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime s).bind (K (t-s)) := by
  have hInc := InterlacingWallIndices.unequal_weak_incidence z.property.1
  obtain ⟨E,G,⟨C⟩⟩ := exists_rankedReference_of_fixedLowerStart B hB ℱ hBa hind E₀ R hNull
    hc hk hv w (Or.inr hLower) (Or.inr hUpper) Lb Ly Kσ hb hyb hρ hnoise X Y
    z.property.2.2.2 z.property.2.1 hInc.1 hInc.2
  obtain ⟨hτ,hZ⟩ := suppliedPredeathSystem_agrees_with_ranked_reference S G C
    (fun _ => z.property.2.1) hNull Lb Ly Kσ hb hyb hρ hnoise
  let F := RandomInitialDualClock.prefixes G
  let Z := observation B hB ℱ hBa hind G w X C.outer C.prefixes
  let τ := lifetime F w X C.outer C.inner C.prefixes
  have hLive (u : ℝ≥0) : MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt_lifetime B hB ℱ hBa hind G w X C.outer C.inner C.prefixes u
  have he (u : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime u =
        nnrealKilledCarrierMeasure (P.restrict A) z Z τ u :=
    nnrealKilledCarrierMeasure_congr_live z hτ hZ A u (by simpa only [Real.toNNReal_coe] using hLive u)
  rw [he s,he t]
  exact unequal_killedLaw_eq_bind_block_of_nonregular_BC F₀ G₀ R hNull₀ hc hk
    B hB ℱ hBa hind G X C hv hLower hUpper (fun _ => z.property.2.1) hInd hcross hjoint z hst A hA

/-- The supplied unequal pair's fixed-time killed measure is the literal
source block kernel at its prescribed live start. -/
theorem suppliedFixedUnequal_killedLaw_eq_block_of_nonregular_BC (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z S.observation S.lifetime t = K t z := by
  have hz : ∀ᵐ ω ∂P, S.observation 0 ω = z.val := by
    filter_upwards [S.upper_initial,S.lower_initial] with ω hx hy
    exact Prod.ext (funext hx) hy
  have hK₀ : K 0 = Kernel.id := by
    unfold actualUnequalFellerBlockKernel
    exact actualFellerBlockKernel_zero F₀ G₀ R hNull₀ hc hk _ _ _
  apply fixedStart_killedLaw_eq_kernel_of_bind z S.observation S.lifetime hz S.ae_lifetime_pos K hK₀ _ t
  intro u hu
  have h := suppliedFixedUnequal_killedLaw_eq_bind_block_of_nonregular_BC F₀ G₀ R hNull₀ hc hk
    B hB ℱ hBa hind z S hv hLower hUpper hNull hInd hcross hjoint Lb Ly Kσ hb hyb hρ hnoise
    hu univ MeasurableSet.univ
  simpa only [Measure.restrict_univ,NNReal.coe_zero,tsub_zero] using h

end Unequal

section Equal

variable (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (z : EqualInitialLive I (n+1))

local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "X" => (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I))
local notation "Y" => z.val.2
local notation "K" => actualEqualFellerBlockKernel (n := n+1) F₀ G₀ R hNull₀ hc hk

variable (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b (InterlacingWallIndices.equal (n+1))
    (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I)) (fun _ => z.val.2))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|)

include hv hLower hUpper hNull hInd hcross hjoint hb hyb hρ hnoise

/-- Proposition 2.13 in the nonregular regime for a supplied pair from
any fixed live configuration, including initial wall contact. -/
theorem suppliedFixedEqual_killedLaw_eq_bind_block_of_nonregular_BC
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime s).bind (K (t-s)) := by
  have hInc := InterlacingWallIndices.equal_weak_incidence z.property.1
  obtain ⟨E,G,⟨C⟩⟩ := exists_rankedReference_of_fixedLowerStart B hB ℱ hBa hind E₀ R hNull
    hc hk hv w (Or.inl fun i => ⟨i,rfl⟩) (Or.inr hUpper) Lb Ly Kσ hb hyb hρ hnoise X Y
    z.property.2.2.2 z.property.2.1 hInc.1 hInc.2
  obtain ⟨hτ,hZ⟩ := suppliedPredeathSystem_agrees_with_ranked_reference S G C
    (fun _ => z.property.2.1) hNull Lb Ly Kσ hb hyb hρ hnoise
  let F := RandomInitialDualClock.prefixes G
  let Z := observation B hB ℱ hBa hind G w X C.outer C.prefixes
  let τ := lifetime F w X C.outer C.inner C.prefixes
  have hLive (u : ℝ≥0) : MeasurableSet {ω | (u : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt_lifetime B hB ℱ hBa hind G w X C.outer C.inner C.prefixes u
  have he (u : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict A) z S.observation S.lifetime u =
        nnrealKilledCarrierMeasure (P.restrict A) z Z τ u :=
    nnrealKilledCarrierMeasure_congr_live z hτ hZ A u (by simpa only [Real.toNNReal_coe] using hLive u)
  rw [he s,he t]
  exact equal_killedLaw_eq_bind_block_of_nonregular_BC F₀ G₀ R hNull₀ hc hk
    B hB ℱ hBa hind G X C hv hLower hUpper (fun _ => z.property.2.1) hInd hcross hjoint z hst A hA

/-- The supplied equal pair's fixed-time killed measure is the literal
source block kernel at its prescribed live start. -/
theorem suppliedFixedEqual_killedLaw_eq_block_of_nonregular_BC (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z S.observation S.lifetime t = K t z := by
  have hz : ∀ᵐ ω ∂P, S.observation 0 ω = z.val := by
    filter_upwards [S.upper_initial,S.lower_initial] with ω hx hy
    exact Prod.ext (funext hx) hy
  have hK₀ : K 0 = Kernel.id := by
    unfold actualEqualFellerBlockKernel
    exact actualFellerBlockKernel_zero F₀ G₀ R hNull₀ hc hk _ _ _
  apply fixedStart_killedLaw_eq_kernel_of_bind z S.observation S.lifetime hz S.ae_lifetime_pos K hK₀ _ t
  intro u hu
  have h := suppliedFixedEqual_killedLaw_eq_bind_block_of_nonregular_BC F₀ G₀ R hNull₀ hc hk
    B hB ℱ hBa hind z S hv hLower hUpper hNull hInd hcross hjoint Lb Ly Kσ hb hyb hρ hnoise
    hu univ MeasurableSet.univ
  simpa only [Measure.restrict_univ,NNReal.coe_zero,tsub_zero] using h

end Equal

section GreaterY

variable
  (B : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (z : GreaterYInitialLive I (n+1))

local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "X" => (fun i => (⟨z.val.1 i,z.property.2.2.1 i⟩ : I))
local notation "Y" => z.val.2

include R in
/-- With the larger autonomous row, every upper coordinate is confined
by two actual Y walls. The supplied pair agrees through its strict
lifetime with the ranked reference constructed on the same basis. -/
theorem suppliedFixedGreaterY_agrees_with_ranked_reference
    (E₀ : ScalarInteriorExhaustion I c)
    (S : SuppliedPredeathSystem P B hB ℱ hBa hind a b w X (fun _ => Y))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (Lb Ly Kσ : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (Kσ : ℝ)*ρ |s-r|) :
    ∃ (E : ScalarInteriorExhaustion I c)
      (G : ∀ i, RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i)) ℱ
        (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) E (fun _ => Y i))
      (C : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
        (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G w X),
      let F := RandomInitialDualClock.prefixes G
      let τ := lifetime F w X C.outer C.inner C.prefixes
      let Z := observation B hB ℱ hBa hind G w X C.outer C.prefixes
      S.lifetime =ᵐ[P] τ ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → S.observation t ω = Z t ω := by
  have hInc := InterlacingWallIndices.greaterY_weak_incidence_iff.mp z.property.1
  have hc' : c ∈ I := E₀.inside 0 ⟨(E₀.lower_initial 0).le,(E₀.upper_initial 0).le⟩
  obtain ⟨E,G,⟨C⟩⟩ := exists_rankedReference_of_fixedLowerStart B hB ℱ hBa hind E₀ R hNull
    hc' zero_lt_one hc' w (Or.inl fun i => ⟨i.castSucc,rfl⟩) (Or.inl fun i => ⟨i.succ,rfl⟩)
    Lb Ly Kσ hb hyb hρ hnoise X Y z.property.2.2.2 z.property.2.1 hInc.1 hInc.2
  exact ⟨E,G,C,suppliedPredeathSystem_agrees_with_ranked_reference S G C
    (fun _ => z.property.2.1) hNull Lb Ly Kσ hb hyb hρ hnoise⟩

end GreaterY

end InterlacingDiffusions.Stochastic.ScalarStartLaw
