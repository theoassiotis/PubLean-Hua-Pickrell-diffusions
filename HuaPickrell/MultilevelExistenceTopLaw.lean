module

public import HuaPickrell.MultilevelExistence

/-! A completed independent product realizes any top-row initial law
and the original reflected array with Hua–Pickrell Gibbs initialization. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

local notation "GRow" => GTInteriorRow (univ : Set ℝ)

abbrev HPInitialArray (N : ℕ) := GRow N × LowerRows GRow N
abbrev HPArrayDriverIndex (N : ℕ) := Σ j : Fin (N + 1), Fin (j.val + 1)

private def referencePoint (n : ℕ) : GRow n :=
  ⟨fun i => (i.val : ℝ), ⟨fun i j h => by
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from h), fun _ => mem_univ _⟩⟩

private def initialRow (N n : ℕ) (p : HPInitialArray N) : GRow n :=
  if h : n ≤ N then (restrictRowArray n N h p).1 else referencePoint n

private theorem measurable_initialRow (N n : ℕ) : Measurable (initialRow N n) := by
  unfold initialRow
  split
  · exact measurable_fst.comp (measurable_restrictRowArray n N _)
  · exact measurable_const

private theorem lowerRowsAt_initialRow_congr {V : Type*} {x y : ∀ n, Time → V → GRow n}
    {N : ℕ} {p : V} (h : ∀ n < N, x n 0 p = y n 0 p) :
    lowerRowsAt x 0 N p = lowerRowsAt y 0 N p := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact Prod.ext (h N (Nat.lt_succ_self N))
      (ih (fun n hn => h n (hn.trans (Nat.lt_succ_self N))))

private theorem initialRow_top (N : ℕ) (p : HPInitialArray N) : initialRow N N p = p.1 := by
  cases N <;> simp [initialRow, restrictRowArray]

set_option backward.isDefEq.respectTransparency false in
private theorem initialRow_lower {V : Type*} (N : ℕ) (p : V → HPInitialArray N) (v : V) :
    lowerRowsAt (fun n _ v => initialRow N n (p v)) 0 N v = (p v).2 := by
  induction N with
  | zero =>
    change PUnit.unit = (p v).2
    cases (p v).2
    rfl
  | succ N ih =>
    change (initialRow (N + 1) N (p v),
      lowerRowsAt (fun n _ v => initialRow (N + 1) n (p v)) 0 N v) = (p v).2
    have hRead (n : ℕ) (hn : n ≤ N) : initialRow (N + 1) n (p v) = initialRow N n (p v).2 := by
      simp [initialRow, restrictRowArray, hn, hn.trans (Nat.le_succ N)]
    refine Prod.ext ?_ ?_
    · rw [hRead N le_rfl]
      exact initialRow_top N (p v).2
    · rw [lowerRowsAt_initialRow_congr (y := fun n _ v => initialRow N n (p v).2)
          (fun n hn => hRead n hn.le), ih (fun v => (p v).2)]

private def relevantDriver (N n : ℕ) (i : Fin (n + 1)) : HPArrayDriverIndex N :=
  if h : n ≤ N then ⟨⟨n, Nat.lt_succ_of_le h⟩, i⟩ else ⟨0, 0⟩

@[simp] private theorem relevantDriver_readout {N : ℕ} (i : HPArrayDriverIndex N) :
    relevantDriver N i.1.val i.2 = i := by
  cases i with
  | mk j i => simp [relevantDriver, Nat.le_of_lt_succ j.isLt]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Build an original reflected array with arbitrary strict top-row initial
probability. The finitely many physical drivers are mutually independent
and independent of the actual Gibbs-distributed initial array. -/
theorem exists_hp_reflected_array_from_top_law (s : ℂ) (N : ℕ)
    (ν : Measure (GRow N)) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (hμ : @IsProbabilityMeasure Ω mΩ μ),
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hμ
    ∃ (ℱ : Filtration Time mΩ) (B : ∀ n, Fin (n + 1) → Time → Ω → ℝ)
      (hB : ∀ n i, IsBrownianReal (B n i) μ) (hBa : ∀ n i, StronglyAdapted ℱ (B n i))
      (hind : ∀ n i r t, r ≤ t →
        Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ)
      (ξ : ∀ n, Ω → GRow n) (z : ∀ n, GRow n) (X : GTReferenceFamily μ ℱ),
      (∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A) ∧
      (∀ n, Measurable[ℱ 0] (ξ n)) ∧
      (μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
        ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j + 1)) N) ∧
      iIndepFun (fun (i : HPArrayDriverIndex N) ω t => B i.1.val i.2 t ω) μ ∧
      IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
        (fun ω (i : HPArrayDriverIndex N) t => B i.1.val i.2 t ω) μ ∧
      GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        ξ (rowCoefficients s) N a (drift s 1) X.raw X.lowerPush X.upperPush ∧
      HasHPMultilevelLaws μ s N z ν X.raw (fun n t => ((X n).adapted t).mono (ℱ.le t)) := by
  classical
  let J := HPArrayDriverIndex N
  let e := Fintype.equivFin J
  obtain ⟨Ξ, mΞ, P, hP, ⟨D⟩⟩ := exists_brownianBasis.{0} (Fintype.card J)
  let : MeasurableSpace Ξ := mΞ
  let : IsProbabilityMeasure P := hP
  let η : Measure (HPInitialArray N) := ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j + 1)) N
  let Ω := InitialProductSpace η P
  let μ : Measure Ω := (η.prod P).completion
  let : IsProbabilityMeasure μ := completion_probability (η.prod P)
  let ℱ := initialProductCompleteFiltration η P D.filtration
  let driver (j : J) := D.B (e j)
  let B (n : ℕ) (i : Fin (n + 1)) (t : Time) (ω : Ω) : ℝ :=
    D.B (e (relevantDriver N n i)) t ω.2
  let ξ (n : ℕ) (ω : Ω) := initialRow N n ω.1
  have hBm (j : J) (t : Time) : Measurable (driver j t) :=
    (((D.adapted (e j)) t).mono (D.filtration.le t)).measurable
  have hCopied (n : ℕ) (i : Fin (n + 1)) := initialProductComplete_brownian η P D.filtration
    (driver (relevantDriver N n i)) (D.brownian (e (relevantDriver N n i)))
    (D.adapted (e (relevantDriver N n i)))
  have hB (n : ℕ) (i : Fin (n + 1)) : IsBrownianReal (B n i) μ := (hCopied n i).1
  have hBa (n : ℕ) (i : Fin (n + 1)) : StronglyAdapted ℱ (B n i) := (hCopied n i).2
  have hind (n : ℕ) (i : Fin (n + 1)) (r t : Time) (hrt : r ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ := by
    let j := relevantDriver N n i
    exact indep_initialProductComplete η P D.filtration r (fun ω => driver j t ω - driver j r ω)
      ((hBm j t).sub (hBm j r)) (D.coordinateIncrementIndependent (e j) r t hrt)
  have hNull := initialProductCompleteFiltration_null_initial η P D.filtration
  have hξ (n : ℕ) : Measurable[ℱ 0] (ξ n) := (measurable_initialRow N n).comp
    (initialProductCompleteFiltration_initial_measurable η P D.filtration)
  have hReadInitial : (fun ω : Ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      (fun ω : Ω => ω.1) := by
    funext ω
    exact Prod.ext (initialRow_top N ω.1) (initialRow_lower N (fun p : Ω => p.1) ω)
  have hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) = η := by
    rw [hReadInitial]
    exact (initialProductCompleteFiltration_initial_hasLaw η P).map_eq
  have hPaths : iIndepFun (fun j ω t => driver j t ω) P :=
    D.independentPaths.precomp e.injective
  have hCopyPaths := initialProductComplete_iIndepFun_paths η P driver hBm hPaths
  have hDriverInd : iIndepFun (fun (j : J) (ω : Ω) t => B j.1.val j.2 t ω) μ := by
    simpa only [B, relevantDriver_readout, driver] using hCopyPaths
  have hIndependent : IndepFun (fun ω : Ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (j : J) t => B j.1.val j.2 t ω) μ := by
    rw [hReadInitial]
    simpa only [B, relevantDriver_readout, driver, Function.comp_def, id] using
      (initialProductComplete_indep_projections η P).comp measurable_id
        (Measurable.of_eval fun j : J => Measurable.of_eval fun t => hBm j t)
  obtain ⟨X, S, H⟩ := exists_hp_reflected_array (hB := hB) (hBa := hBa) (hind := hind)
    s N referencePoint ξ hNull hξ ν hInit hDriverInd hIndependent
  exact ⟨Ω, inferInstance, μ, inferInstance, ℱ, B, hB, hBa, hind, ξ, referencePoint, X,
    hNull, hξ, hInit, hDriverInd, hIndependent, S, H⟩

end HuaPickrell.Multilevel
