module

public import HuaPickrell.CayleySemigroup

/-! Actual path and invariant-law readouts for the Cayley angle semigroup. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace HuaPickrell.Cayley

/-- Transport the actual transition-law identity through the angle map,
retaining every past event of the original Brownian filtration. -/
theorem angle_transitionLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (D : BrownianBasis n Ω μ) (P : MarkovSemigroup (Chamber n))
    (X : Time → Ω → Chamber n) (hX : ∀ t, Measurable (X t)) (h : HasTransitionLaw D P X) :
    HasTransitionLaw D (angleSemigroup P) (fun t ω => angleEquiv n (X t ω)) := by
  intro t u A hA U hU
  have hMap : Measurable (angleEquiv n) := (angleEquiv n).continuous.measurable
  change ((μ.restrict A).map ((angleEquiv n) ∘ (X (t+u)))) U = _
  rw [← Measure.map_map hMap (hX (t+u)), Measure.map_apply hMap hU,
    h t u A hA ((angleEquiv n) ⁻¹' U) (hMap hU)]
  apply lintegral_congr_ae
  filter_upwards [] with ω
  rw [angleSemigroup_kernel, (angleEquiv n).symm_apply_apply, Measure.map_apply hMap hU]

/-- The canonical angle process exists on the supplied Brownian basis,
obeys (18), and has the actual Cayley-conjugate transition kernel. -/
theorem exists_canonical_angle_path {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : ℂ) (k : ℕ) (D : BrownianBasis (k+1) Ω μ)
    (x : AngleChamber (k+1)) :
    ∃ Y : Time → Ω → AngleChamber (k+1),
      IsItôTrajectory D (fun i θ => θ i) (fun i θ => angleNoise (θ i))
        (angleDrift s (k+1)) x.val (fun t ω => (Y t ω).val) ∧
      HasTransitionLaw D (angleSemigroup (canonicalFiniteFamily s k)) Y ∧
      (∀ᵐ ω ∂μ, ∀ t, 0 < t → StrictMono (Y t ω).val) := by
  obtain ⟨_, _, _, _, hRealizes⟩ := canonicalFiniteFamily_isFinite s k
  obtain ⟨X, hX, hQ⟩ := hRealizes Ω μ D ((angleEquiv (k+1)).symm x)
  refine ⟨fun t ω => angleEquiv (k+1) (X t ω), ?_, ?_, ?_⟩
  · have hA := angles_ito_of_isHPSolution s D _ X hX.1
    have he : angles ((angleEquiv (k+1)).symm x) = x.val :=
      congrArg Subtype.val ((angleEquiv (k+1)).apply_symm_apply x)
    rw [he] at hA
    exact hA
  · exact angle_transitionLaw D _ X (fun t => ((hX.1.1.adapted t).mono (D.filtration.le t)).measurable) hQ
  · exact hX.2.1.mono fun _ he t ht => angles_strict (he t ht)

/-- The canonical finite Hua–Pickrell law for the realized row semigroup. -/
theorem canonical_finite_uniqueInvariant (s : ℂ) (k : ℕ) (hs : -(1/2 : ℝ) < s.re) :
    IsUniqueInvariant (canonicalFiniteFamily s k) (finiteHPLaw s (k+1) (Nat.succ_pos k) hs) := by
  obtain ⟨ν, hLaw, hInv⟩ := proposition44.{0} s (k+1) (Nat.succ_pos k) hs _ (canonicalFiniteFamily_isFinite.{0} s k)
  have he := hLaw.unique (isFiniteHPLaw_finiteHPLaw s (k+1) (Nat.succ_pos k) hs)
  rw [← he]
  exact hInv

theorem canonical_finite_invariant (s : ℂ) (k : ℕ) (hs : -(1/2 : ℝ) < s.re) :
    IsInvariant (canonicalFiniteFamily s k) (finiteHPLaw s (k+1) (Nat.succ_pos k) hs) :=
  (canonical_finite_uniqueInvariant s k hs).1

/-- The canonical finite law in the parameter range of Proposition 4.4
remains invariant in the Cayley angle coordinate. -/
theorem canonical_angle_invariant (s : ℂ) (k : ℕ) (hs : -(1/2 : ℝ) < s.re) :
    IsInvariant (angleSemigroup (canonicalFiniteFamily s k))
      ((finiteHPLaw s (k+1) (Nat.succ_pos k) hs).map (angleEquiv (k+1))) :=
  angleSemigroup_invariant _ _ (canonical_finite_invariant s k hs)

end HuaPickrell.Cayley
