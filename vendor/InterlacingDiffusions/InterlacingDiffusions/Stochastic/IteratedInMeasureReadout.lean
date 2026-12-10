module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! On two spaces with the same observable law, iterated in-probability
limits of the same measurable observable functions are recovered by
one common measurable readout. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace InterlacingDiffusions.Stochastic

variable {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
  (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure Q]
  (Z : Ω → S) (Z' : Ω' → S) (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' Q)
  (hLaw : P.map Z = Q.map Z')

include hZ hZ' hLaw in
/-- A common measurable sequence has a common measurable version of
its probability limits whenever the observable laws are equal. -/
theorem exists_common_measurable_readout_of_tendstoInMeasure
    (F : ℕ → S → ℝ) (hF : ∀ n, Measurable (F n))
    (g : Ω → ℝ) (g' : Ω' → ℝ)
    (hG : TendstoInMeasure P (fun n => F n ∘ Z) atTop g)
    (hG' : TendstoInMeasure Q (fun n => F n ∘ Z') atTop g') :
    ∃ R : S → ℝ, Measurable R ∧ R ∘ Z =ᵐ[P] g ∧ R ∘ Z' =ᵐ[Q] g' := by
  obtain ⟨n,hn,hnω⟩ := hG.exists_seq_tendsto_ae
  let R (s : S) := limUnder atTop (fun m => F (n m) s)
  have hR : Measurable R :=
    (StronglyMeasurable.limUnder fun m => (hF (n m)).stronglyMeasurable).measurable
  have hRP : R ∘ Z =ᵐ[P] g := hnω.mono fun _ h => h.limUnder_eq
  let T := {s | Tendsto (fun m => F (n m) s) atTop (𝓝 (R s))}
  have hT : MeasurableSet T := measurableSet_tendsto_fun (fun m => hF (n m)) hR
  have hPT : ∀ᵐ ω ∂P, Z ω ∈ T := by
    filter_upwards [hnω,hRP] with ω hnω he
    change Tendsto (fun m => F (n m) (Z ω)) atTop (𝓝 (R (Z ω)))
    change R (Z ω) = g ω at he
    rwa [he]
  have hQT : ∀ᵐ ω ∂Q, Z' ω ∈ T := by
    have hM := (ae_map_iff hZ hT).2 hPT
    exact (ae_map_iff hZ' hT).1 (hLaw ▸ hM)
  have hRQ : TendstoInMeasure Q (fun m => F (n m) ∘ Z') atTop (R ∘ Z') :=
    tendstoInMeasure_of_tendsto_ae
      (fun m => ((hF (n m)).comp_aemeasurable hZ').aestronglyMeasurable) hQT
  exact ⟨R,hR,hRP,tendstoInMeasure_ae_unique hRQ (hG'.comp hn.tendsto_atTop)⟩

include hZ hZ' hLaw in
/-- Both inner and outer limits can be taken independently in each
probability space. The readout still depends on the same observation. -/
theorem exists_common_measurable_readout_of_iterated_inMeasure_limits
    (F : ℕ → ℕ → S → ℝ) (hF : ∀ n m, Measurable (F n m))
    (G : ℕ → Ω → ℝ) (G' : ℕ → Ω' → ℝ) (g : Ω → ℝ) (g' : Ω' → ℝ)
    (hG : ∀ n, TendstoInMeasure P (fun m => F n m ∘ Z) atTop (G n))
    (hG' : ∀ n, TendstoInMeasure Q (fun m => F n m ∘ Z') atTop (G' n))
    (hg : TendstoInMeasure P G atTop g) (hg' : TendstoInMeasure Q G' atTop g') :
    ∃ R : S → ℝ, Measurable R ∧ R ∘ Z =ᵐ[P] g ∧ R ∘ Z' =ᵐ[Q] g' := by
  choose f hf h1 h2 using fun n => exists_common_measurable_readout_of_tendstoInMeasure
    P Q Z Z' hZ hZ' hLaw (F n) (hF n) (G n) (G' n) (hG n) (hG' n)
  exact exists_common_measurable_readout_of_tendstoInMeasure P Q Z Z' hZ hZ' hLaw
    f hf g g' (TendstoInMeasure.congr_left (fun n => (h1 n).symm) hg)
    (TendstoInMeasure.congr_left (fun n => (h2 n).symm) hg')

end InterlacingDiffusions.Stochastic
