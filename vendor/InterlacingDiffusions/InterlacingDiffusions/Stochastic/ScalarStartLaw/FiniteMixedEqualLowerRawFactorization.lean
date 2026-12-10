module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualTerminalWeight
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualLowerClusterMoment
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedRawTerminalDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKilledCappedPathIndependence
public import InterlacingDiffusions.Stochastic.PositiveTimeOscillationLimit
public import Mathlib.Probability.Independence.Integration

/-! Factorization of the genuine surviving finite mixed lower row into
its first scalar path and the original `Fin.succ` tail. No continuation
past the actual killing clock is used in the terminal weighted estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open PositiveTimePathLaw

abbrev MixedScalarCappedRecord := Bool × C(ℝ≥0,ℝ)

/-- Literal anchored exit of the capped first path, with its own genuine
scalar survival flag retained. -/
def mixedFirstCappedExit (ε : ℝ) (T : ℝ≥0) : Set MixedScalarCappedRecord :=
  {p | p.1=true ∧ p.2∈anchoredElapsedExit (ContinuousMap.id ℝ) ε T}

theorem measurableSet_mixedFirstCappedExit (ε : ℝ) (T : ℝ≥0) :
    MeasurableSet (mixedFirstCappedExit ε T) :=
  (measurableSet_eq_fun measurable_fst measurable_const).inter
    ((measurableSet_anchoredElapsedExit (ContinuousMap.id ℝ) ε T).preimage measurable_snd)

/-- The first weighted test used in the raw factorization. -/
def mixedFirstCappedWeight (ε : ℝ) (T : ℝ≥0) (w : ℝ → ℝ≥0∞)
    (p : MixedScalarCappedRecord) : ℝ≥0∞ :=
  (mixedFirstCappedExit ε T).indicator (fun p => w (p.2 T)) p

theorem measurable_mixedFirstCappedWeight (ε : ℝ) (T : ℝ≥0)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) : Measurable (mixedFirstCappedWeight ε T w) :=
  (hw.comp ((ContinuousMap.measurable_eval T).comp measurable_snd)).indicator
    (measurableSet_mixedFirstCappedExit ε T)

/-- Assemble the capped records of the original tail coordinates in their
unchanged `Fin.succ` order. -/
def mixedCappedTailPath {m : ℕ} (p : Fin m → MixedScalarCappedRecord) : C(ℝ≥0,Fin m → ℝ) :=
  ⟨fun t i => (p i).2 t,continuous_pi fun i => (p i).2.continuous⟩

theorem measurable_mixedCappedTailPath {m : ℕ} :
    Measurable (mixedCappedTailPath : (Fin m → MixedScalarCappedRecord) → C(ℝ≥0,Fin m → ℝ)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply measurable_pi_iff.mpr
  intro i
  exact (ContinuousMap.measurable_eval t).comp (measurable_snd.comp (measurable_pi_apply i))

/-- All tail scalar lives survive and the actual capped tail remains
strictly ordered in the picked compact chart through the horizon. -/
def mixedCappedTailStay {m : ℕ} (r s : ℝ) (T : ℝ≥0) : Set (Fin m → MixedScalarCappedRecord) :=
  {p | (∀ i, (p i).1=true) ∧ ∀ t≤T, mixedCappedTailPath p t∈interiorStrictChamber (Ioo r s) m}

theorem measurableSet_mixedCappedTailStay {m : ℕ} (r s : ℝ) (T : ℝ≥0) :
    MeasurableSet (mixedCappedTailStay (m := m) r s T) := by
  have hTime : IsCompact (Iic T : Set ℝ≥0) := by
    have he : (Iic T : Set ℝ≥0)=Icc 0 T := by ext t; simp
    rw [he]
    exact isCompact_Icc
  have hStay : MeasurableSet {p : C(ℝ≥0,Fin m → ℝ) | MapsTo p (Iic T) (interiorStrictChamber (Ioo r s) m)} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hTime (isOpen_interiorStrictChamber isOpen_Ioo m)).measurableSet
  have hLives : MeasurableSet {p : Fin m → MixedScalarCappedRecord | ∀ i, (p i).1=true} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i)) measurable_const
  exact hLives.inter (hStay.preimage measurable_mixedCappedTailPath)

/-- Tail survival, chart retention, and the actual terminal Vandermonde. -/
def mixedCappedTailVandermonde {m : ℕ} (r s : ℝ) (T : ℝ≥0)
    (p : Fin m → MixedScalarCappedRecord) : ℝ≥0∞ :=
  (mixedCappedTailStay r s T).indicator
    (fun p => ENNReal.ofReal (vandermonde (mixedCappedTailPath p T))) p

theorem measurable_mixedCappedTailVandermonde {m : ℕ} (r s : ℝ) (T : ℝ≥0) :
    Measurable (mixedCappedTailVandermonde (m := m) r s T) :=
  ((continuous_vandermonde.measurable.ennreal_ofReal.comp (ContinuousMap.measurable_eval T)).comp
    measurable_mixedCappedTailPath).indicator (measurableSet_mixedCappedTailStay r s T)

/-- The literal raw first-coordinate factor in the scalar weighted
oscillation theorem, retaining its own actual killing event. -/
def mixedRawFirstAnchoredExit {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ε : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | (T : WithTop ℝ≥0)<τ ω ∧ ∃ v≤T, ε < |Y v ω-Y 0 ω|}

private theorem mixedFirstCappedExit_iff_of_read {Ω : Type*}
    (Z : Ω → MixedScalarCappedRecord) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (ε : ℝ) (T : ℝ≥0) (ω : Ω)
    (hFlag : (Z ω).1=true ↔ (T : WithTop ℝ≥0)<τ ω)
    (hRead : (Z ω).1=true → ∀ t, (Z ω).2 t=Y (min t T) ω) :
    Z ω∈mixedFirstCappedExit ε T ↔ ω∈mixedRawFirstAnchoredExit Y τ ε T := by
  constructor
  · rintro ⟨hA,v,hv,hExit⟩
    refine ⟨hFlag.mp hA,v,hv,?_⟩
    change ε<dist ((Z ω).2 v) ((Z ω).2 0) at hExit
    simpa only [hRead hA v,hRead hA 0,min_eq_left hv,min_eq_left (show (0 : ℝ≥0)≤T from bot_le),
      Real.dist_eq] using hExit
  · rintro ⟨hA,v,hv,hExit⟩
    have hf := hFlag.mpr hA
    refine ⟨hf,v,hv,?_⟩
    change ε<dist ((Z ω).2 v) ((Z ω).2 0)
    simpa only [hRead hf v,hRead hf 0,min_eq_left hv,min_eq_left (show (0 : ℝ≥0)≤T from bot_le),
      Real.dist_eq] using hExit

/-- Reading a measurable capped record gives exactly the literal
surviving first-scalar weighted expectation, including its actual lifetime. -/
theorem lintegral_mixedFirstCappedWeight_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → MixedScalarCappedRecord) (hZ : Measurable Z)
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ε : ℝ) (T : ℝ≥0)
    (hRead : ∀ᵐ ω ∂P, ((Z ω).1=true ↔ (T : WithTop ℝ≥0)<τ ω) ∧
      ((Z ω).1=true → ∀ t, (Z ω).2 t=Y (min t T) ω))
    (w : ℝ → ℝ≥0∞) :
    (∫⁻ ω, mixedFirstCappedWeight ε T w (Z ω) ∂P) =
      ∫⁻ ω in mixedRawFirstAnchoredExit Y τ ε T, w (Y T ω) ∂P := by
  have hE : {ω | Z ω∈mixedFirstCappedExit ε T}=ᵐ[P] mixedRawFirstAnchoredExit Y τ ε T :=
    hRead.mono fun ω h => propext (mixedFirstCappedExit_iff_of_read Z Y τ ε T ω h.1 h.2)
  have hMeas : MeasurableSet {ω | Z ω∈mixedFirstCappedExit ε T} :=
    (measurableSet_mixedFirstCappedExit ε T).preimage hZ
  have hNull : NullMeasurableSet (mixedRawFirstAnchoredExit Y τ ε T) P :=
    hMeas.nullMeasurableSet.congr hE
  rw [← lintegral_indicator₀ hNull]
  apply lintegral_congr_ae
  filter_upwards [hRead] with ω h
  by_cases he : Z ω∈mixedFirstCappedExit ε T
  · have hRaw := (mixedFirstCappedExit_iff_of_read Z Y τ ε T ω h.1 h.2).mp he
    rw [mixedFirstCappedWeight,indicator_of_mem he,indicator_of_mem hRaw,h.2 he.1 T,min_self]
  · have hRaw : ω∉mixedRawFirstAnchoredExit Y τ ε T :=
      fun hm => he ((mixedFirstCappedExit_iff_of_read Z Y τ ε T ω h.1 h.2).mpr hm)
    rw [mixedFirstCappedWeight,indicator_of_notMem he,indicator_of_notMem hRaw]

private theorem mixedCappedTailStay_iff_of_read {Ω : Type*} {m : ℕ}
    (Z : Fin m → Ω → MixedScalarCappedRecord) (Y : ℝ≥0 → Ω → Fin m → ℝ)
    (τ : Fin m → Ω → WithTop ℝ≥0) (r s : ℝ) (T : ℝ≥0) (ω : Ω)
    (hRead : ∀ i, ((Z i ω).1=true ↔ (T : WithTop ℝ≥0)<τ i ω) ∧
      ((Z i ω).1=true → ∀ t, (Z i ω).2 t=Y (min t T) ω i)) :
    (fun i => Z i ω)∈mixedCappedTailStay r s T ↔
      (∀ i, (T : WithTop ℝ≥0)<τ i ω) ∧ ∀ t≤T, Y t ω∈interiorStrictChamber (Ioo r s) m := by
  have he (hFlag : ∀ i, (Z i ω).1=true) (t : ℝ≥0) (ht : t≤T) :
      mixedCappedTailPath (fun i => Z i ω) t=Y t ω := by
    funext i
    exact ((hRead i).2 (hFlag i) t).trans (by rw [min_eq_left ht])
  constructor
  · rintro ⟨hFlag,hStay⟩
    exact ⟨fun i => (hRead i).1.mp (hFlag i),fun t ht => (he hFlag t ht) ▸ hStay t ht⟩
  · rintro ⟨hFlag,hStay⟩
    have hf (i) := (hRead i).1.mpr (hFlag i)
    exact ⟨hf,fun t ht => (he hf t ht).symm ▸ hStay t ht⟩

/-- The actual full-row survival, first anchored excursion, and original
tail compact-chart retention event. -/
def mixedRawLowerWindow {Ω : Type*} {n : ℕ} (Y : ℝ≥0 → Ω → Fin (n+2) → ℝ)
    (τ : Ω → WithTop ℝ≥0) (r s ε : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | (T : WithTop ℝ≥0)<τ ω ∧ (∃ v≤T, ε < |Y v ω 0-Y 0 ω 0|) ∧
    ∀ v≤T, Fin.tail (Y v ω)∈interiorStrictChamber (Ioo r s) (n+1)}

/-- A genuine terminal lower-weight bound factors through the independent
first and tail capped records. The first factor is the literal surviving
scalar expectation, and no individual killing is discarded from it. -/
theorem mixedRawLowerWindow_terminal_factorization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} {I : Set ℝ}
    (Y : ℝ≥0 → Ω → Fin (n+2) → ℝ) (hY : ∀ t, Measurable (Y t))
    (τ : Ω → WithTop ℝ≥0) (τi : Fin (n+2) → Ω → WithTop ℝ≥0)
    (Z : Fin (n+2) → Ω → MixedScalarCappedRecord) (hZ : ∀ i, Measurable (Z i))
    (hInd : IndepFun (Z 0) (fun ω (j : Fin (n+1)) => Z j.succ ω) P)
    (r s ε : ℝ) (T : ℝ≥0) (C : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hbar : (Fin (n+2) → ℝ) → ℝ≥0∞)
    (hSurv : MeasurableSet {ω | (T : WithTop ℝ≥0)<τ ω})
    (hAlive : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0)<τ ω → ∀ i, (T : WithTop ℝ≥0)<τi i ω)
    (hTerminal : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0)<τ ω → Y T ω∈interiorStrictChamber I (n+2))
    (hAC : (P.restrict {ω | (T : WithTop ℝ≥0)<τ ω}).map (Y T) ≪ volume)
    (hRead : ∀ᵐ ω ∂P, ∀ i, ((Z i ω).1=true ↔ (T : WithTop ℝ≥0)<τi i ω) ∧
      ((Z i ω).1=true → ∀ t, (Z i ω).2 t=Y (min t T) ω i))
    (hWeight : ∀ᵐ y ∂(volume : Measure (Fin (n+2) → ℝ)),
      y∈interiorStrictChamber I (n+2) → Fin.tail y∈interiorStrictChamber (Ioo r s) (n+1) →
        hbar y≤C*w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y))) :
    NullMeasurableSet (mixedRawLowerWindow Y τ r s ε T) P ∧
      (∫⁻ ω in mixedRawLowerWindow Y τ r s ε T, hbar (Y T ω) ∂P) ≤
        C * (∫⁻ ω in mixedRawFirstAnchoredExit (fun t ω => Y t ω 0) (τi 0) ε T,
          w (Y T ω 0) ∂P) *
        (∫⁻ ω, {ω | ∀ t≤T, Fin.tail (Y t ω)∈interiorStrictChamber (Ioo r s) (n+1)}.indicator
          (fun ω => ENNReal.ofReal (vandermonde (Fin.tail (Y T ω)))) ω ∂P) := by
  classical
  let Ztail (ω : Ω) (j : Fin (n+1)) := Z j.succ ω
  have hZT : Measurable Ztail := measurable_pi_iff.mpr fun j => hZ j.succ
  have hTailRead (ω : Ω) (h : ∀ i, ((Z i ω).1=true ↔ (T : WithTop ℝ≥0)<τi i ω) ∧
      ((Z i ω).1=true → ∀ t, (Z i ω).2 t=Y (min t T) ω i)) :=
    mixedCappedTailStay_iff_of_read (fun j => Z j.succ) (fun t ω => Fin.tail (Y t ω))
      (fun j => τi j.succ) r s T ω (fun j => h j.succ)
  have hFirstRead (ω : Ω) (h : ∀ i, ((Z i ω).1=true ↔ (T : WithTop ℝ≥0)<τi i ω) ∧
      ((Z i ω).1=true → ∀ t, (Z i ω).2 t=Y (min t T) ω i)) :=
    mixedFirstCappedExit_iff_of_read (Z 0) (fun t ω => Y t ω 0) (τi 0) ε T ω (h 0).1 (h 0).2
  let G : Set Ω := {ω | (T : WithTop ℝ≥0)<τ ω ∧ Z 0 ω∈mixedFirstCappedExit ε T ∧
    Ztail ω∈mixedCappedTailStay r s T}
  have hG : MeasurableSet G := hSurv.inter
    (((measurableSet_mixedFirstCappedExit ε T).preimage (hZ 0)).inter
      ((measurableSet_mixedCappedTailStay r s T).preimage hZT))
  have hGE : G=ᵐ[P] mixedRawLowerWindow Y τ r s ε T := by
    filter_upwards [hRead,hAlive] with ω hr ha
    apply propext
    constructor
    · rintro ⟨hs,hf,ht⟩
      exact ⟨hs,((hFirstRead ω hr).mp hf).2,((hTailRead ω hr).mp ht).2⟩
    · rintro ⟨hs,hf,ht⟩
      exact ⟨hs,(hFirstRead ω hr).mpr ⟨ha hs 0,hf⟩,
        (hTailRead ω hr).mpr ⟨fun j => ha hs j.succ,ht⟩⟩
  have hNull : NullMeasurableSet (mixedRawLowerWindow Y τ r s ε T) P := hG.nullMeasurableSet.congr hGE
  have hAt : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0)<τ ω →
      Y T ω∈interiorStrictChamber I (n+2) → Fin.tail (Y T ω)∈interiorStrictChamber (Ioo r s) (n+1) →
      hbar (Y T ω)≤C*w (Y T ω 0)*ENNReal.ofReal (vandermonde (Fin.tail (Y T ω))) := by
    apply (ae_restrict_iff' hSurv).mp
    exact ae_of_ae_map (hY T).aemeasurable (hAC.ae_le hWeight)
  let f (ω : Ω) := mixedFirstCappedWeight ε T w (Z 0 ω)
  let g (ω : Ω) := mixedCappedTailVandermonde r s T (Ztail ω)
  have hfM : Measurable f := (measurable_mixedFirstCappedWeight ε T hw).comp (hZ 0)
  have hgM : Measurable g := (measurable_mixedCappedTailVandermonde r s T).comp hZT
  have hfg : IndepFun f g P := hInd.comp (measurable_mixedFirstCappedWeight ε T hw)
    (measurable_mixedCappedTailVandermonde r s T)
  have hFirst : (∫⁻ ω, f ω ∂P) = ∫⁻ ω in mixedRawFirstAnchoredExit (fun t ω => Y t ω 0) (τi 0) ε T,
      w (Y T ω 0) ∂P :=
    lintegral_mixedFirstCappedWeight_eq P (Z 0) (hZ 0) (fun t ω => Y t ω 0) (τi 0) ε T
      (hRead.mono fun _ h => h 0) w
  have hTail : (∫⁻ ω, g ω ∂P) ≤
      ∫⁻ ω, {ω | ∀ t≤T, Fin.tail (Y t ω)∈interiorStrictChamber (Ioo r s) (n+1)}.indicator
        (fun ω => ENNReal.ofReal (vandermonde (Fin.tail (Y T ω)))) ω ∂P := by
    apply lintegral_mono_ae
    filter_upwards [hRead] with ω hr
    by_cases ht : Ztail ω∈mixedCappedTailStay r s T
    · have hRaw := (hTailRead ω hr).mp ht
      have he : mixedCappedTailPath (Ztail ω) T=Fin.tail (Y T ω) := by
        funext j
        exact ((hr j.succ).2 (ht.1 j) T).trans (by simp only [min_self,Fin.tail])
      rw [show g ω=(mixedCappedTailStay r s T).indicator
        (fun p => ENNReal.ofReal (vandermonde (mixedCappedTailPath p T))) (Ztail ω) from rfl,
        indicator_of_mem ht,indicator_of_mem (show ω∈{ω | ∀ t≤T, Fin.tail (Y t ω)∈interiorStrictChamber (Ioo r s) (n+1)} from hRaw.2),he]
    · rw [show g ω=(mixedCappedTailStay r s T).indicator
        (fun p => ENNReal.ofReal (vandermonde (mixedCappedTailPath p T))) (Ztail ω) from rfl,
        indicator_of_notMem ht]
      exact bot_le
  refine ⟨hNull,?_⟩
  rw [← lintegral_indicator₀ hNull]
  calc
    _ ≤ ∫⁻ ω, C*(f ω*g ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hRead,hAlive,hTerminal,hAt] with ω hr ha hi hwAt
      by_cases he : ω∈mixedRawLowerWindow Y τ r s ε T
      · have hf := (hFirstRead ω hr).mpr ⟨ha he.1 0,he.2.1⟩
        have ht := (hTailRead ω hr).mpr ⟨fun j => ha he.1 j.succ,he.2.2⟩
        have hTailEq : mixedCappedTailPath (Ztail ω) T=Fin.tail (Y T ω) := by
          funext j
          exact ((hr j.succ).2 (ht.1 j) T).trans (by simp only [min_self,Fin.tail])
        have hfEq : f ω=w (Y T ω 0) := by
          rw [show f ω=(mixedFirstCappedExit ε T).indicator (fun p => w (p.2 T)) (Z 0 ω) from rfl,
            indicator_of_mem hf,(hr 0).2 hf.1 T,min_self]
        have hgEq : g ω=ENNReal.ofReal (vandermonde (Fin.tail (Y T ω))) := by
          rw [show g ω=(mixedCappedTailStay r s T).indicator
            (fun p => ENNReal.ofReal (vandermonde (mixedCappedTailPath p T))) (Ztail ω) from rfl,
            indicator_of_mem ht,hTailEq]
        rw [indicator_of_mem he,hfEq,hgEq,← mul_assoc]
        exact hwAt he.1 (hi he.1) (he.2.2 T le_rfl)
      · rw [indicator_of_notMem he]
        exact bot_le
    _ = C*((∫⁻ ω, f ω ∂P)*(∫⁻ ω, g ω ∂P)) := by
      rw [lintegral_const_mul C (show Measurable (fun ω => f ω*g ω) from hfM.mul hgM),lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hfM.aemeasurable hgM.aemeasurable hfg]
    _ ≤ C*((∫⁻ ω, f ω ∂P)*
        (∫⁻ ω, {ω | ∀ t≤T, Fin.tail (Y t ω)∈interiorStrictChamber (Ioo r s) (n+1)}.indicator
          (fun ω => ENNReal.ofReal (vandermonde (Fin.tail (Y T ω)))) ω ∂P)) := by gcongr
    _ = _ := by rw [hFirst,mul_assoc]

namespace OneWallLifetimeKernelFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {ℱ₀ : Filtration ℝ≥0 mΩ₀} {hB₀ : IsBrownianReal B₀ P₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall} {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (G : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ A)
  (hWall : wall=if isLower then l else u) (hlu : l<u)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x∈Ioo l u, ∀ y∈Ioo l u, x≠y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2≤ρ |x-y|)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+2) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s≤t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}

include F G hWall hlu hNull₀ R D L hb hρ hNoise in
/-- Factorization for the actual finite mixed collision/absorption clock.
All terminal absolute continuity and capped-record independence inputs are
derived from the original scalar families. -/
theorem finiteMixed_rawLowerWindow_factorization
    (V : ∀ i, OneWallLifetimeKernelFamily a b W (hB i) ℱ (hBa i) (hind i))
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (y : interiorStrictChamber (Ioo l u) (n+2)) (r s ε : ℝ) {T : ℝ≥0} (hT : 0<T)
    (C : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hbar : (Fin (n+2) → ℝ) → ℝ≥0∞)
    (hWeight : ∀ᵐ z ∂(volume : Measure (Fin (n+2) → ℝ)), z∈interiorStrictChamber (Ioo l u) (n+2) →
      Fin.tail z∈interiorStrictChamber (Ioo r s) (n+1) →
        hbar z≤C*w (z 0)*ENNReal.ofReal (vandermonde (Fin.tail z))) :
    let z (i : Fin (n+2)) : ↑(insert wall (Ioo l u)) := ⟨y.val i,mem_insert_of_mem _ (y.property.2 i)⟩
    let Y := oneWallUpperVectorPath V z
    let τ := oneWallUpperJointClock V z
    NullMeasurableSet (mixedRawLowerWindow Y τ r s ε T) P ∧
      (∫⁻ ω in mixedRawLowerWindow Y τ r s ε T, hbar (Y T ω) ∂P) ≤
        C * (∫⁻ ω in mixedRawFirstAnchoredExit (fun t ω => Y t ω 0)
          (((V 0).actual (z 0)).lifetime) ε T, w (Y T ω 0) ∂P) *
        (∫⁻ ω, {ω | ∀ t≤T, Fin.tail (Y t ω)∈interiorStrictChamber (Ioo r s) (n+1)}.indicator
          (fun ω => ENNReal.ofReal (vandermonde (Fin.tail (Y T ω)))) ω ∂P) := by
  intro z Y τ
  have Cref := finiteMixedUpperKilledCarrierReference F G hWall hlu hNull₀ R D L hb hρ hNoise
    hNull hPaths hVector V y
  obtain ⟨Z,hZ,hInd,hRead⟩ := exists_oneWallKilledCappedPaths_first_tail_indep V hNull hPaths R D L hb hρ hNoise z T
  have hAlive : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0)<τ ω →
      ∀ i, (T : WithTop ℝ≥0)<((V i).actual (z i)).lifetime ω := by
    filter_upwards [ae_lt_oneWallUpperJointClock_iff V z R D L hb hρ hNoise T] with ω h ha
    exact (h.mp ha).2
  exact mixedRawLowerWindow_terminal_factorization P Y Cref.path_measurable τ
    (fun i => ((V i).actual (z i)).lifetime) Z hZ hInd r s ε T C w hw hbar
    (Cref.survival_measurable T) hAlive (Cref.fixedTime_interior T)
    (F.finiteMixed_surviving_terminal_absolutelyContinuous G hWall hlu hNull₀ R D L hb hρ hNoise Cref hT)
    hRead hWeight

include F G hWall hlu hNull₀ R D L hb hρ hNoise in
/-- Factorization for the actual finite mixed collision/absorption clock.
All terminal absolute continuity and capped-record independence inputs are
derived from the original scalar families. -/
theorem finiteMixed_rawLowerWindow_h_factorization
    (V : ∀ i, OneWallLifetimeKernelFamily a b W (hB i) ℱ (hBa i) (hind i))
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (hVector : ∀ s t, s≤t → Indep
      (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (y : interiorStrictChamber (Ioo l u) (n+2)) (r s ε : ℝ) {T : ℝ≥0} (hT : 0<T)
    (C : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hbar : (Fin (n+2) → ℝ) → ℝ≥0∞)
    (h : interiorStrictChamber (Ioo l u) (n+2) → ℝ≥0∞)
    (hAgree : ∀ y, hbar y.val=h y)
    (hWeight : ∀ᵐ z ∂(volume : Measure (Fin (n+2) → ℝ)), z∈interiorStrictChamber (Ioo l u) (n+2) →
      Fin.tail z∈interiorStrictChamber (Ioo r s) (n+1) →
        hbar z≤C*w (z 0)*ENNReal.ofReal (vandermonde (Fin.tail z))) :
    let z (i : Fin (n+2)) : ↑(insert wall (Ioo l u)) := ⟨y.val i,mem_insert_of_mem _ (y.property.2 i)⟩
    let Y := oneWallUpperVectorPath V z
    let τ := oneWallUpperJointClock V z
    NullMeasurableSet (mixedRawLowerWindow Y τ r s ε T) P ∧
      (∫⁻ ω in mixedRawLowerWindow Y τ r s ε T, h (liveCarrierPath y Y (T : ℝ) ω) ∂P) ≤
        C * (∫⁻ ω in mixedRawFirstAnchoredExit (fun t ω => Y t ω 0)
          (((V 0).actual (z 0)).lifetime) ε T, w (Y T ω 0) ∂P) *
        (∫⁻ ω, {ω | ∀ t≤T, Fin.tail (Y t ω)∈interiorStrictChamber (Ioo r s) (n+1)}.indicator
          (fun ω => ENNReal.ofReal (vandermonde (Fin.tail (Y T ω)))) ω ∂P) := by
  intro z Y τ
  have Cref := finiteMixedUpperKilledCarrierReference F G hWall hlu hNull₀ R D L hb hρ hNoise
    hNull hPaths hVector V y
  obtain ⟨hNullWindow,hBound⟩ := F.finiteMixed_rawLowerWindow_factorization G hWall hlu hNull₀ R D L hb hρ hNoise
    V hNull hPaths hVector y r s ε hT C w hw hbar hWeight
  refine ⟨hNullWindow,?_⟩
  have he : (∫⁻ ω in mixedRawLowerWindow Y τ r s ε T, h (liveCarrierPath y Y (T : ℝ) ω) ∂P) =
      ∫⁻ ω in mixedRawLowerWindow Y τ r s ε T, hbar (Y T ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem₀ hNullWindow,ae_restrict_of_ae (Cref.fixedTime_interior T)] with ω hWin hi
    rw [← hAgree (liveCarrierPath y Y (T : ℝ) ω)]
    apply congrArg hbar
    have hYI : Y T ω∈interiorStrictChamber (Ioo l u) (n+2) := by
      simpa only [Y,z,regularInteriorUpperInclusion_apply] using hi hWin.1
    simpa only [Real.toNNReal_coe] using liveCarrierPath_coe_of_mem y Y (T : ℝ) ω
      (by simpa only [Real.toNNReal_coe] using hYI)
  rw [he]
  exact hBound

end OneWallLifetimeKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
