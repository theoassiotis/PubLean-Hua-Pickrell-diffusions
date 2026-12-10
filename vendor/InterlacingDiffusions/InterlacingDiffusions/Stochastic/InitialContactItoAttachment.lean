module

public import MatrixBougerol.CanonicalItoTimeShift
public import InterlacingDiffusions.Reflection.Restart
public import InterlacingDiffusions.Reflection.StieltjesMesh

/-! Zero-time attachment of the literal Itô equation and Stieltjes
contact conditions from compatible positive-time restarts. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}

/-- If every positive restart gives the original-coefficient stochastic
equation with the literal future increments, then the continuous
position, drift primitive and individual pushes satisfy the equation
through zero. The stochastic integral is the original local Itô
integral, identified by the checked deterministic time-shift theorem. -/
theorem continuousLocalIto_equation_of_delayed_restarts
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (X A L U : ℝ≥0 → Ω → ℝ)
    (hC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ Continuous (fun t => A t ω) ∧
      Continuous (fun t => L t ω) ∧ Continuous (fun t => U t ω))
    (a : ℕ → ℝ≥0) (hLim : Tendsto a atTop (𝓝 0))
    (hRestart : ∀ n, ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      X (a n+s) ω - X (a n) ω =
        (A (a n+s) ω - A (a n) ω) + (L (a n+s) ω - L (a n) ω) -
          (U (a n+s) ω - U (a n) ω) +
        continuousLocalIto (shiftedBrownian_isBrownian hB (a n)) (shiftedFiltration ℱ (a n))
          (shiftedBrownian_adapted ℱ B hBa (a n)) (shiftedBrownian_increment_indep ℱ B hind (a n))
          (shiftedIntegrand K (a n)) (shiftedIntegrand_adapted ℱ K hKa (a n))
          (shiftedIntegrand_continuous K hKc (a n)) s ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω - X 0 ω = (A t ω - A 0 ω) + (L t ω - L 0 ω) - (U t ω - U 0 ω) +
        continuousLocalIto hB ℱ hBa hind K hKa hKc t ω := by
  let M := continuousLocalIto hB ℱ hBa hind K hKa hKc
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1
  have hM₀ : M 0 =ᵐ[P] 0 := continuousLocalIto_zero_time hB ℱ hBa hind K hKa hKc
  have hS := ae_all_iff.mpr fun n => continuousLocalIto_timeShift hB ℱ hBa hind K hKa hKc (a n)
  filter_upwards [hC,hMc,hM₀,ae_all_iff.mpr hRestart,hS] with ω hc hm hm₀ hR hShift
  let F (t : ℝ≥0) := X t ω - A t ω - L t ω + U t ω - M t ω
  have hF : Continuous F := (((hc.1.sub hc.2.1).sub hc.2.2.1).add hc.2.2.2).sub hm
  have hIdentity (n : ℕ) (s : ℝ≥0) : F (a n+s) = F (a n) := by
    have h := hR n s
    rw [← hShift n s] at h
    change _ = _ + (M (a n+s) ω - M (a n) ω) at h
    dsimp only [F]
    linarith
  intro t
  by_cases ht : 0 < t
  · have hNear : ∀ᶠ n in atTop, a n < t := hLim.eventually (Iio_mem_nhds ht)
    have hSame : ∀ᶠ n in atTop, F (a n) = F t := hNear.mono fun n hn => by
      have h := hIdentity n (t-a n)
      rwa [add_tsub_cancel_of_le hn.le,eq_comm] at h
    have hLimit : Tendsto (fun n => F (a n)) atTop (𝓝 (F 0)) :=
      (hF.continuousAt (x := 0)).tendsto.comp hLim
    have hCon : Tendsto (fun n => F (a n)) atTop (𝓝 (F t)) :=
      tendsto_const_nhds.congr' (hSame.mono fun _ h => h.symm)
    have he := tendsto_nhds_unique hCon hLimit
    dsimp only [F] at he
    change X t ω - X 0 ω = _ + M t ω
    have hm0 : M 0 ω = 0 := hm₀
    linarith
  · have h₀ : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst t
    change X 0 ω - X 0 ω = _ + M 0 ω
    have hm0 : M 0 ω = 0 := hm₀
    simp [hm0]

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Reflection

/-- A continuous Stieltjes push acquires no atom at the common start.
If every delayed restart gives zero mass to noncontact, the original
zero-normalized push has the same contact support on the whole time line. -/
theorem stieltjes_contact_null_of_delayed_restarts
    (K : StieltjesFunction ℝ≥0) (hK : Continuous K)
    (a : ℕ → ℝ≥0) (hLim : Tendsto a atTop (𝓝 0))
    {A : Set ℝ≥0} (hA : MeasurableSet A)
    (hDelay : ∀ n, (restartStieltjes K hK (a n)).measure ((fun s => a n+s) ⁻¹' A) = 0) :
    K.measure A = 0 := by
  have hAfter (n : ℕ) : K.measure (A ∩ Ici (a n)) = 0 := by
    have h := hDelay n
    have hPre : MeasurableSet ((fun s : ℝ≥0 => a n+s) ⁻¹' A) :=
      hA.preimage (continuous_const.add continuous_id).measurable
    rw [restartStieltjes_measure, Measure.comap_apply _ (fun _ _ hxy => add_left_cancel hxy)
      (fun _ hMeas => measurableSet_add_nnreal_image (a n) hMeas) _ hPre] at h
    have hImage : (fun s : ℝ≥0 => a n+s) '' ((fun s => a n+s) ⁻¹' A) =
        A ∩ Ici (a n) := by
      ext t
      constructor
      · rintro ⟨s,hs,rfl⟩
        exact ⟨hs,show a n ≤ a n+s from le_self_add⟩
      · intro ht
        have hle : a n ≤ t := ht.2
        have he : a n + (t-a n) = t := add_tsub_cancel_of_le hle
        refine ⟨t-a n,?_,he⟩
        change a n+(t-a n) ∈ A
        rw [he]
        exact ht.1
    rw [hImage] at h
    exact h
  have hCover : A ⊆ ({0} : Set ℝ≥0) ∪ ⋃ n, A ∩ Ici (a n) := by
    intro t ht
    by_cases hz : t = 0
    · exact Or.inl hz
    · have hPos : 0 < t := pos_iff_ne_zero.mpr hz
      obtain ⟨n,hn⟩ := (hLim.eventually (Iio_mem_nhds hPos)).exists
      exact Or.inr (mem_iUnion.mpr ⟨n,ht,hn.le⟩)
  apply measure_mono_null hCover
  exact measure_union_null (stieltjes_measure_singleton_zero K) (measure_iUnion_null hAfter)

end InterlacingDiffusions.Reflection
