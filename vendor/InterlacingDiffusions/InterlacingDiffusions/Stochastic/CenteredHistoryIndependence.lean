module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Independence from positive-time centered histories gives independence
from the complete zero-start record. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

variable {Ω E G : Type*} [MeasurableSpace E] [MeasurableSpace G]

/-- The positions and additive increments have exactly this initial
history on a positive restart interval. -/
@[instance_reducible]
def centeredHistory [Sub G] (R : ℝ≥0 → Ω → E × G) (a s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ t : Icc a s, MeasurableSpace.comap (fun ω => ((R t.val ω).1,(R t.val ω).2-(R a ω).2))
    (inferInstance : MeasurableSpace (E × G))

/-- Centering at times approaching zero does not lose past information
when the full record extends continuously and starts at a deterministic
position and zero additive coordinates. Independence therefore passes
from the centered histories to the original natural filtration. -/
theorem indep_natural_of_indep_centered_restarts
    [mΩ : MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    [MetricSpace G] [SecondCountableTopology G] [BorelSpace G]
    [AddCommGroup G] [ContinuousSub G]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℝ≥0 → Ω → E × G) (hR : ∀ t, StronglyMeasurable (R t))
    (hCont : ∀ ω, Continuous (fun t => R t ω))
    (x₀ : E) (hInit : ∀ ω, R 0 ω = (x₀,0))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))
    (s : ℝ≥0)
    {A : Type*} [MeasurableSpace A] (F : Ω → A) (hF : Measurable F)
    (hInd : ∀ n, a n ≤ s → Indep (MeasurableSpace.comap F inferInstance)
        (centeredHistory R (a n) s) P) :
    Indep (MeasurableSpace.comap F inferInstance) (Filtration.natural R hR s) P := by
  let m (n : ℕ) := centeredHistory R (a n) s
  let mF := MeasurableSpace.comap F inferInstance
  let Z (n : ℕ) (t : ℝ≥0) (ω : Ω) :=
    ((R t ω).1,(R t ω).2-(R (a n) ω).2)
  have hZm (n : ℕ) (t : ℝ≥0) (ht : t ∈ Icc (a n) s) :
      Measurable[m n] (Z n t) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun u : Icc (a n) s => MeasurableSpace.comap (Z n u.val) inferInstance) ⟨t,ht⟩
  have hm (n : ℕ) : m n ≤ mΩ := by
    apply iSup_le
    intro t
    exact ((hR t.val).measurable.fst.prodMk
      ((hR t.val).measurable.snd.sub (hR (a n)).measurable.snd)).comap_le
  have hMono : Monotone m := by
    intro n j hnj
    apply iSup_le
    intro t
    have ht : t.val ∈ Icc (a j) s := ⟨(hAnti hnj).trans t.property.1,t.property.2⟩
    have hStart : a n ∈ Icc (a j) s := ⟨hAnti hnj,t.property.1.trans t.property.2⟩
    have hEq : Z n t.val = fun ω => ((Z j t.val ω).1,(Z j t.val ω).2-(Z j (a n) ω).2) := by
      funext ω
      apply Prod.ext
      · rfl
      · dsimp only [Z]
        abel
    change MeasurableSpace.comap (Z n t.val) inferInstance ≤ m j
    rw [hEq]
    exact ((hZm j _ ht).fst.prodMk ((hZm j _ ht).snd.sub (hZm j _ hStart).snd)).comap_le
  have hEach (n : ℕ) : Indep (m n) mF P := by
    by_cases han : a n ≤ s
    · exact (hInd n han).symm
    · let : IsEmpty (Icc (a n) s) := ⟨fun t => han (t.property.1.trans t.property.2)⟩
      have he : m n = ⊥ := by
        unfold m centeredHistory
        exact iSup_of_empty _
      rw [he]
      exact indep_bot_left _
  have hAll : Indep mF (⨆ n, m n) P :=
    (indep_iSup_of_monotone hEach hm hF.comap_le hMono).symm
  have hEvery (t : ℝ≥0) (ht : t ≤ s) :
      Measurable[(⨆ n, m n)] (R t) := by
    by_cases ht₀ : 0 < t
    · obtain ⟨N,hN⟩ := (hLim.eventually (Iio_mem_nhds ht₀)).exists
      let W (n : ℕ) := Z (n+N) t
      have hMeas (n : ℕ) : Measurable[(⨆ n, m n)] (W n) :=
        (hZm (n+N) t ⟨(hAnti (Nat.le_add_left N n)).trans hN.le,ht⟩).mono
          (le_iSup m (n+N)) le_rfl
      let : MeasurableSpace Ω := ⨆ n, m n
      apply measurable_of_tendsto_metrizable hMeas
      apply tendsto_pi_nhds.mpr
      intro ω
      have hG : Tendsto (fun n => (R (a (n+N)) ω).2) atTop (𝓝 (0 : G)) := by
        have hG₀ := ((continuous_snd.comp (hCont ω)).continuousAt (x := 0)).tendsto.comp
          (hLim.comp (tendsto_add_atTop_nat N))
        change Tendsto (fun n => (R (a (n+N)) ω).2) atTop (𝓝 (R 0 ω).2) at hG₀
        rw [hInit] at hG₀
        exact hG₀
      exact tendsto_const_nhds.prodMk_nhds (by simpa only [sub_zero] using tendsto_const_nhds.sub hG)
    · have he : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht₀)
      rw [he,show R 0 = (fun _ => (x₀,0)) from funext hInit]
      exact measurable_const
  apply indep_of_indep_of_le_right hAll
  change (⨆ t ≤ s, MeasurableSpace.comap (R t) inferInstance) ≤ _
  exact iSup₂_le fun t ht => (hEvery t ht).comap_le

end InterlacingDiffusions.Stochastic
