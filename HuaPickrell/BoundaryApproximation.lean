module

public import HuaPickrell.OrbitalBoundary
public import OrbitalBeta.Foundations.WeightedTraceLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Internal prerequisites for arXiv:1703.01813v3, §5.1, Proposition 5.4.
The positive rank is `k + 1`; source particle indices start at one, whereas
the sequence coordinates here start at zero. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace HuaPickrell.BoundaryApproximation

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations
open HuaPickrell.OrbitalBoundary

/-- An auxiliary array with the prescribed row at level `k + 1`.
Its other rows have no mathematical role. -/
def rowArray (k : ℕ) (x : Row (k + 1)) : Array :=
  Function.update (fun n => (⟨fun _ => 0, antitone_const⟩ : Row (n + 1))) k x

@[simp] theorem rowArray_self (k : ℕ) (x : Row (k + 1)) : rowArray k x k = x := by
  exact Function.update_self ..

theorem continuous_rowArray (k : ℕ) : Continuous (rowArray k) := by
  apply continuous_pi
  intro j
  by_cases h : j = k
  · subst j
    exact continuous_id.congr (fun x => (rowArray_self k x).symm)
  · have he : (fun x : Row (k + 1) => rowArray k x j) =
        fun _ => (⟨fun _ => 0, antitone_const⟩ : Row (j + 1)) := by
      funext x
      exact Function.update_of_ne h ..
    rw [he]
    exact continuous_const

/-- The native decreasing-row version of the paper's finite-row embedding. -/
def nativeRowEmbedding (k : ℕ) (x : Row (k + 1)) : Omega :=
  rowBoundary (rowArray k x) k

theorem nativeRowEmbedding_row (a : Array) (k : ℕ) :
    nativeRowEmbedding k (a k) = rowBoundary a k := by
  apply deltaCoordinates_injective
  simp only [nativeRowEmbedding, rowBoundary_coordinates, statisticCoordinates]
  congr 1
  · funext j
    simp only [alphaPlusAt, rowArray_self]
  · congr 1
    · funext j
      simp only [alphaMinusAt, rowArray_self]
    · simp only [gamma1At, deltaAt, rowArray_self]

theorem continuous_nativeRowEmbedding (k : ℕ) : Continuous (nativeRowEmbedding k) := by
  apply isEmbedding_deltaCoordinates.continuous_iff.mpr
  simp only [Function.comp_def, nativeRowEmbedding, rowBoundary_coordinates]
  exact (continuous_pi fun j => (continuous_alphaPlusAt k j).comp (continuous_rowArray k)).prodMk
    ((continuous_pi fun j => (continuous_alphaMinusAt k j).comp (continuous_rowArray k)).prodMk
      (((continuous_gamma1At k).comp (continuous_rowArray k)).prodMk
        ((continuous_deltaAt k).comp (continuous_rowArray k))))

/-- The exact §5.1 embedding `r_(k+1)` in the source's increasing chambers. -/
def rowEmbedding (k : ℕ) (x : Chamber (k + 1)) : Boundary :=
  boundaryHomeomorph (nativeRowEmbedding k ((rowHomeomorph (k + 1)).symm x))

theorem continuous_rowEmbedding (k : ℕ) : Continuous (rowEmbedding k) :=
  boundaryHomeomorph.continuous.comp
    ((continuous_nativeRowEmbedding k).comp (rowHomeomorph (k + 1)).symm.continuous)

@[simp] theorem rowEmbedding_native (a : Array) (k : ℕ) :
    rowEmbedding k (rowHomeomorph (k + 1) (a k)) =
      boundaryHomeomorph (rowBoundary a k) := by
  simp [rowEmbedding, nativeRowEmbedding_row]

theorem rowEmbedding_alphaPlus (k j : ℕ) (x : Chamber (k + 1)) :
    (rowEmbedding k x).val.1 j =
      if h : j < k + 1 then max (x.val (Fin.rev ⟨j, h⟩)) 0 / (k + 1 : ℕ) else 0 := by
  simp only [rowEmbedding, boundaryHomeomorph_deltaCoordinates, nativeRowEmbedding,
    rowBoundary_coordinates, statisticCoordinates, alphaPlusAt, rowArray_self]
  rfl

theorem rowEmbedding_alphaMinus (k j : ℕ) (x : Chamber (k + 1)) :
    (rowEmbedding k x).val.2.1 j =
      if h : j < k + 1 then max (-x.val ⟨j, h⟩) 0 / (k + 1 : ℕ) else 0 := by
  simp only [rowEmbedding, boundaryHomeomorph_deltaCoordinates, nativeRowEmbedding,
    rowBoundary_coordinates, statisticCoordinates, alphaMinusAt, rowArray_self]
  split_ifs with h
  · change max (-x.val (Fin.rev ⟨k - j, by omega⟩)) 0 / _ = _
    congr 3
    apply congrArg x.val
    apply Fin.ext
    simp [Fin.rev]
    omega
  · rfl

theorem rowEmbedding_gamma2 (k : ℕ) (x : Chamber (k + 1)) :
    (rowEmbedding k x).gamma2 = 0 := by
  rw [rowEmbedding, boundaryHomeomorph_gamma2, nativeRowEmbedding, rowBoundary_gamma2]

theorem rowEmbedding_gamma1 (k : ℕ) (x : Chamber (k + 1)) :
    (rowEmbedding k x).val.2.2.1 = (∑ i, x.val i) / (k + 1 : ℕ) := by
  simp only [rowEmbedding, boundaryHomeomorph_deltaCoordinates, nativeRowEmbedding,
    rowBoundary_coordinates, statisticCoordinates, gamma1At, rowArray_self, rowSum]
  congr 1
  exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k + 1))) x.val

theorem rowEmbedding_delta (k : ℕ) (x : Chamber (k + 1)) :
    (rowEmbedding k x).val.2.2.2 = (∑ i, x.val i ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  simp only [rowEmbedding, boundaryHomeomorph_deltaCoordinates, nativeRowEmbedding,
    rowBoundary_coordinates, statisticCoordinates, deltaAt, rowArray_self]
  change (∑ i : Fin (k + 1), (x.val i.rev / (k + 1 : ℕ)) ^ 2) = _
  rw [Finset.sum_div]
  simp only [div_pow]
  exact
    (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k + 1)))
      (fun i => x.val i ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2))

/-- Finite source particles can be recovered continuously from the two spike
coordinate sequences. This auxiliary map is defined on the whole boundary. -/
def rowRetraction (k : ℕ) (w : Boundary) : Chamber (k + 1) :=
  ⟨fun i => (k + 1 : ℕ) * (w.val.1 i.rev.val - w.val.2.1 i.val), by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sub_le_sub (w.property.1 (Fin.rev_le_rev.mpr hij)) (w.property.2.1 hij)⟩

theorem continuous_rowRetraction (k : ℕ) : Continuous (rowRetraction k) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact continuous_const.mul
    (((continuous_apply i.rev.val).comp (continuous_fst.comp continuous_subtype_val)).sub
      ((continuous_apply i.val).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))

theorem rowRetraction_leftInverse (k : ℕ) :
    Function.LeftInverse (rowRetraction k) (rowEmbedding k) := by
  intro x
  apply Subtype.ext
  funext i
  change (k + 1 : ℕ) * ((rowEmbedding k x).val.1 i.rev.val -
    (rowEmbedding k x).val.2.1 i.val) = x.val i
  rw [rowEmbedding_alphaPlus, rowEmbedding_alphaMinus]
  simp only [dite_eq_left i.rev.is_lt, dite_eq_left i.is_lt, Fin.eta, Fin.rev_rev]
  rw [← sub_div, max_zero_sub_max_neg_zero_eq_self]
  have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel₀ _ hn

theorem rowEmbedding_isEmbedding (k : ℕ) : Topology.IsEmbedding (rowEmbedding k) :=
  (rowRetraction_leftInverse k).isEmbedding (continuous_rowRetraction k)
    (continuous_rowEmbedding k)

/-- The rowwise embedding converges along every array with an O–V limit. -/
theorem rowEmbedding_tendsto_of_ovLimit {a : Array} {w : Omega} (h : OVLimit a w) :
    Tendsto (fun k => rowEmbedding k (rowHomeomorph (k + 1) (a k))) atTop
      (𝓝 (boundaryHomeomorph w)) := by
  simp only [rowEmbedding_native]
  exact boundaryHomeomorph.continuous.continuousAt.tendsto.comp
    (tendsto_rowBoundary_of_ovLimit h)

/-- Almost-sure convergence of random variables yields weak convergence of their
laws. This elementary bounded-test bridge requires no metric on the target. -/
theorem tendsto_map_of_ae_tendsto {A B : Type*} [MeasurableSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    (M : ProbabilityMeasure A) (f : ℕ → A → B) (g : A → B)
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (hlim : ∀ᵐ a ∂(M : Measure A), Tendsto (fun k => f k a) atTop (𝓝 (g a))) :
    Tendsto (fun k => M.map (f k)) atTop (𝓝 (M.map g)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro test
  simp only [ProbabilityMeasure.toMeasure_map]
  simp_rw [integral_map (hf _).aemeasurable test.continuous.aestronglyMeasurable,
    integral_map hg.aemeasurable test.continuous.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖test‖)
  · intro k
    exact (test.continuous.measurable.comp (hf k)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun a => test.norm_coe_le_norm _
  · exact hlim.mono fun a ha => test.continuous.continuousAt.tendsto.comp ha

/-- Prescribed O–V recovery gives the full boundary weak limit, retaining all
coordinates jointly rather than only the separate scalar marginal limits. -/
theorem nativeMixture_embedded_rows_tendsto (μ : ProbabilityMeasure Omega) :
    Tendsto (fun k => (lawRowMarginals (betaBoundary.mix μ) k).map
      (fun x => boundaryHomeomorph (nativeRowEmbedding k x))) atTop
      (𝓝 (μ.map boundaryHomeomorph)) := by
  obtain ⟨limit, hlimit, _, hrecovery⟩ := betaBoundary.recovery
  have hc (k : ℕ) : Continuous (fun a : Array =>
      boundaryHomeomorph (nativeRowEmbedding k (a k))) :=
    boundaryHomeomorph.continuous.comp
      ((continuous_nativeRowEmbedding k).comp (continuous_apply k))
  have h := tendsto_map_of_ae_tendsto (betaBoundary.mix μ)
    (fun k a => boundaryHomeomorph (nativeRowEmbedding k (a k)))
    (fun a => boundaryHomeomorph (limit a)) (fun k => (hc k).measurable)
    (boundaryHomeomorph.measurable.comp hlimit)
    ((hrecovery μ).1.mono fun a ha => by
      simp only [nativeRowEmbedding_row]
      exact boundaryHomeomorph.continuous.continuousAt.tendsto.comp
        (tendsto_rowBoundary_of_ovLimit ha))
  have htarget : (betaBoundary.mix μ).map (fun a => boundaryHomeomorph (limit a)) =
      μ.map boundaryHomeomorph := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change Measure.map (boundaryHomeomorph ∘ limit) _ = _
    rw [← Measure.map_map boundaryHomeomorph.measurable hlimit, (hrecovery μ).2]
  rw [htarget] at h
  convert h using 1
  funext k
  apply ProbabilityMeasure.toMeasure_injective
  simp only [lawRowMarginals, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure]
  exact Measure.map_map (boundaryHomeomorph.continuous.comp
    (continuous_nativeRowEmbedding k)).measurable (measurable_pi_apply k)

theorem nativeLink_comp_measure (k : ℕ) (μ : ProbabilityMeasure Omega) :
    (nativeLink k) ∘ₘ (μ : Measure Omega) =
      (lawRowMarginals (betaBoundary.mix μ) k : Measure (Row (k + 1))) := by
  have hpure : nativePure ∘ₘ (μ : Measure Omega) =
      (betaBoundary.mix μ : Measure Array) := by
    ext S hS
    rw [Measure.bind_apply hS nativePure.aemeasurable, (betaBoundary.mixture.2.1 μ).2 S hS]
    rfl
  rw [nativeLink, ← Measure.comp_assoc, hpure, nativeRowProjection,
    Measure.deterministic_comp_eq_map]
  rfl

theorem orbitalLink_comp_measure (k : ℕ) (μ : ProbabilityMeasure Boundary) :
    (orbitalLink k) ∘ₘ (μ : Measure Boundary) =
      Measure.map (rowHomeomorph (k + 1))
        (lawRowMarginals (betaBoundary.mix (μ.map boundaryHomeomorph.symm)) k :
          Measure (Row (k + 1))) := by
  unfold orbitalLink
  rw [← Measure.comp_assoc, ← Measure.comp_assoc]
  have hb : parameterBack ∘ₘ (μ : Measure Boundary) =
      ((μ.map boundaryHomeomorph.symm : ProbabilityMeasure Omega) : Measure Omega) := by
    rw [parameterBack, pushKernel, Measure.deterministic_comp_eq_map]
    rfl
  rw [hb, nativeLink_comp_measure, rowForward, pushKernel,
    Measure.deterministic_comp_eq_map]
  rfl

/-- Full weak recovery of a coherent family's prescribed boundary law. The
projection premise expresses precisely the source's "corresponding measure". -/
theorem embedded_rows_tendsto (ν : LevelLaws) (μ : ProbabilityMeasure Boundary)
    (hμ : ProjectsTo orbitalLink μ ν) :
    Tendsto (fun k => (ν k).map (rowEmbedding k)) atTop (𝓝 μ) := by
  have h := nativeMixture_embedded_rows_tendsto (μ.map boundaryHomeomorph.symm)
  have htarget : (μ.map boundaryHomeomorph.symm).map boundaryHomeomorph = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map boundaryHomeomorph.measurable boundaryHomeomorph.symm.measurable]
    rw [show (boundaryHomeomorph : Omega → Boundary) ∘ boundaryHomeomorph.symm = id by
      funext w
      exact boundaryHomeomorph.apply_symm_apply w, Measure.map_id]
  rw [htarget] at h
  convert h using 1
  funext k
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [← hμ k, orbitalLink_comp_measure,
    Measure.map_map (continuous_rowEmbedding k).measurable
      (rowHomeomorph (k + 1)).measurable]
  congr 1
  funext x
  simp [rowEmbedding]

/-- The boundary law at a fixed time. -/
def boundaryEvolution (Q : MarkovSemigroup Boundary) (t : Time)
    (μ : ProbabilityMeasure Boundary) : ProbabilityMeasure Boundary := by
  letI := Q.isMarkov t
  exact ⟨(Q.kernel t) ∘ₘ (μ : Measure Boundary), inferInstance⟩

/-- The measure-valued conclusion of Proposition 5.4 for the canonical links.
The kernel intertwining expresses that `Q` is the boundary lift of `P`. -/
theorem evolved_embedded_rows_tendsto (P : FiniteFamily) (Q : MarkovSemigroup Boundary)
    (hQ : ∀ k t, (orbitalLink k).comp (Q.kernel t) =
      ((P k).kernel t).comp (orbitalLink k))
    (ν : LevelLaws) (μ : ProbabilityMeasure Boundary)
    (hμ : ProjectsTo orbitalLink μ ν) (t : Time) :
    Tendsto (fun k => (BoundaryLift.evolve P t ν k).map (rowEmbedding k)) atTop
      (𝓝 (boundaryEvolution Q t μ)) := by
  apply embedded_rows_tendsto
  intro k
  change (orbitalLink k) ∘ₘ ((Q.kernel t) ∘ₘ (μ : Measure Boundary)) = _
  rw [BoundaryLift.compatible_evolution_projects hQ, hμ k]
  rfl

/-- The operator form of boundary compatibility is sufficient for the same
fixed-time weak limit. -/
theorem evolved_embedded_rows_tendsto_of_compatible
    (P : FiniteFamily) (Q : MarkovSemigroup Boundary)
    (hQ : BoundaryCompatible orbitalLink P Q)
    (ν : LevelLaws) (μ : ProbabilityMeasure Boundary)
    (hμ : ProjectsTo orbitalLink μ ν) (t : Time) :
    Tendsto (fun k => (BoundaryLift.evolve P t ν k).map (rowEmbedding k)) atTop
      (𝓝 (boundaryEvolution Q t μ)) :=
  evolved_embedded_rows_tendsto P Q
    ((BoundaryHP.boundaryCompatible_iff_kernel (fun _ => inferInstance) Q).mp hQ)
    ν μ hμ t

end HuaPickrell.BoundaryApproximation
