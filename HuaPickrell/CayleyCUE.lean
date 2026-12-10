module

public import HuaPickrell.CayleyLaw
public import HuaPickrell.CayleyDensityLaw
public import HuaPickrell.MultilevelEquation15Assembly
public import HuaPickrell.MultilevelExistenceJointRowLaw

/-! The CUE density and the finite multilevel Gibbs law in angle coordinates. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon
  HuaPickrell.Multilevel

namespace HuaPickrell.Cayley

theorem zero_parameter_admissible : -(1/2 : ℝ) < (0 : ℂ).re := by norm_num

/-- The `s=0` finite Hua–Pickrell probability, in the real coordinate. -/
def cueRealLaw (k : ℕ) : ProbabilityMeasure (Chamber (k+1)) :=
  finiteHPLaw 0 (k+1) (Nat.succ_pos k) zero_parameter_admissible

/-- The CUE probability on the ordered angle carrier. -/
def cueAngleLaw (k : ℕ) : ProbabilityMeasure (AngleChamber (k+1)) :=
  (cueRealLaw k).map (angleEquiv (k+1))

theorem cueRealLaw_isHPLaw (k : ℕ) : IsFiniteHPLaw 0 (k+1) (cueRealLaw k) :=
  isFiniteHPLaw_finiteHPLaw 0 (k+1) (Nat.succ_pos k) zero_parameter_admissible

/-- The invariant probability really has the normalized ordered CUE
angle density on `(-π,π)`, with respect to ordinary Lebesgue measure. -/
theorem cueAngleLaw_density (k : ℕ) :
    (cueAngleLaw k : Measure (AngleChamber (k+1))).map Subtype.val =
      ((volume : Measure (Fin (k+1) → ℝ)).restrict (orderedCut (k+1))).withDensity
        (fun θ => (cueAngleNormalizer (k+1))⁻¹ * ENNReal.ofReal (cueAngleWeight θ)) := by
  change (((cueRealLaw k : Measure (Chamber (k+1))).map (angleEquiv (k+1))).map Subtype.val) = _
  rw [Measure.map_map measurable_subtype_coe (angleEquiv (k+1)).continuous.measurable]
  exact map_finiteHP_zero_eq_cue (k+1) (cueRealLaw k) (cueRealLaw_isHPLaw k)

/-- The canonical process from (18) at `s=0` preserves CUE. -/
theorem cueAngleLaw_invariant (k : ℕ) :
    IsInvariant (angleSemigroup (canonicalFiniteFamily 0 k)) (cueAngleLaw k) :=
  canonical_angle_invariant 0 k zero_parameter_admissible

/-- The real preimages of the CUE laws form a coherent family for the
actual orbital links. -/
theorem cueRealLaws_coherent : Coherent OrbitalBoundary.orbitalAdjacent cueRealLaw :=
  BoundaryLift.invariant_laws_coherent
    (fun k => (OrbitalBoundary.orbitalAdjacent_isSpectralLink k).1)
    (BoundaryHP.finiteCompatible_of_theorem51 theorem51.{0} 0 (canonicalFiniteFamily 0)
      OrbitalBoundary.orbitalAdjacent (canonicalFiniteFamily_isFinite.{0} 0)
      OrbitalBoundary.orbitalAdjacent_isSpectralLink) cueRealLaw
    (fun k => canonical_finite_uniqueInvariant 0 k zero_parameter_admissible)

/-- The exact composed lower link sends the invariant top law to the
invariant law at the requested lower level. -/
theorem cueRealLaw_composed (n N : ℕ) (hn : n ≤ N) :
    composedAdjacentLink (A := fun j => Chamber (j+1)) OrbitalBoundary.orbitalAdjacent n N hn ∘ₘ
      (cueRealLaw N : Measure (Chamber (N+1))) = (cueRealLaw n : Measure (Chamber (n+1))) := by
  induction N with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rw [composedAdjacentLink, Measure.id_comp]
  | succ N ih =>
    by_cases h : n ≤ N
    · rw [composedAdjacentLink, dite_eq_left h, ← Measure.comp_assoc, cueRealLaws_coherent N]
      exact ih h
    · obtain rfl := Nat.le_antisymm hn (Nat.succ_le_of_lt (lt_of_not_ge h))
      rw [composedAdjacentLink, dite_eq_right (Nat.not_succ_le_self N), Measure.id_comp]

/-- Push forward the exact central real array law coordinate by coordinate.
Its top marginal is the normalized CUE law above. -/
def cueGibbsLaw (N : ℕ) : Measure (GTPhysicalRow N × LowerRows GTPhysicalRow N) :=
  (((cueRealLaw N : Measure (Chamber (N+1))) ⊗ₘ
    lowerRowsLink (Row := fun n => Chamber (n+1)) OrbitalBoundary.orbitalAdjacent N)).map
      (mapRowArray (fun n => @angles (n+1)) N)

/-- The full angle Gibbs law has the exact normalized CUE top marginal. -/
theorem cueGibbsLaw_top (N : ℕ) : (cueGibbsLaw N).map Prod.fst =
    (cueAngleLaw N : Measure (AngleChamber (N+1))).map Subtype.val := by
  let read := mapRowArray (Row := fun n => Chamber (n+1)) (Physical := GTPhysicalRow)
    (fun n => @angles (n+1)) N
  have hRead : Measurable read := measurable_mapRowArray _ (fun n => (continuous_angles (n+1)).measurable) N
  unfold cueGibbsLaw
  change (((cueRealLaw N : Measure (Chamber (N+1))) ⊗ₘ lowerRowsLink (Row := fun n => Chamber (n+1))
    OrbitalBoundary.orbitalAdjacent N).map read).map Prod.fst = _
  rw [Measure.map_map measurable_fst hRead]
  change _ = (((cueRealLaw N : Measure (Chamber (N+1))).map (angleEquiv (N+1))).map Subtype.val)
  rw [Measure.map_map measurable_subtype_coe (angleEquiv (N+1)).continuous.measurable]
  change _ = (cueRealLaw N : Measure (Chamber (N+1))).map (@angles (N+1))
  change (((cueRealLaw N : Measure (Chamber (N+1))) ⊗ₘ lowerRowsLink (Row := fun n => Chamber (n+1))
    OrbitalBoundary.orbitalAdjacent N).map ((@angles (N+1)) ∘ Prod.fst)) = _
  rw [← Measure.map_map (continuous_angles (N+1)).measurable measurable_fst]
  change Measure.map (@angles (N+1)) (((cueRealLaw N : Measure (Chamber (N+1))) ⊗ₘ
    lowerRowsLink (Row := fun n => Chamber (n+1)) OrbitalBoundary.orbitalAdjacent N).fst) = _
  rw [Measure.fst_compProd]

/-- Dropping the largest row of the full angle array preserves the same
central law at the next lower level. -/
theorem cueGibbsLaw_dropTop (N : ℕ) :
    (cueGibbsLaw (N+1)).map Prod.snd = cueGibbsLaw N := by
  let read (j : ℕ) := mapRowArray (Row := fun n => Chamber (n+1)) (Physical := GTPhysicalRow)
    (fun n => @angles (n+1)) j
  have hRead (j : ℕ) : Measurable (read j) :=
    measurable_mapRowArray _ (fun n => (continuous_angles (n+1)).measurable) j
  let law (j : ℕ) : Measure (Chamber (j+1) × LowerRows (fun n => Chamber (n+1)) j) :=
    (cueRealLaw j : Measure (Chamber (j+1))) ⊗ₘ lowerRowsLink (Row := fun n => Chamber (n+1))
      OrbitalBoundary.orbitalAdjacent j
  change ((law (N+1)).map (read (N+1))).map Prod.snd = (law N).map (read N)
  rw [Measure.map_map measurable_snd (hRead (N+1))]
  change (law (N+1)).map (read N ∘ Prod.snd) = (law N).map (read N)
  have hSnd : Measurable (Prod.snd : Chamber (N+2) × LowerRows (fun n => Chamber (n+1)) (N+1) →
      Chamber (N+1) × LowerRows (fun n => Chamber (n+1)) N) := measurable_snd
  calc
    _ = ((law (N+1)).map Prod.snd).map (read N) := (Measure.map_map (hRead N) hSnd).symm
    _ = _ := by
      unfold law
      rw [map_initial_lowerRows (Row := fun n => Chamber (n+1)) OrbitalBoundary.orbitalAdjacent
        N (cueRealLaw (N+1) : Measure (Chamber (N+2))), cueRealLaws_coherent N]

private theorem mapLowerRows_angles_comp (n : ℕ) (x : LowerRows (fun j => Chamber (j+1)) n) :
    mapLowerRows (fun _ y => angle ∘ y) n (mapLowerRows (fun _ y => Subtype.val y) n x) =
      mapLowerRows (fun _ y => angles y) n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih x.2)

/-- The full physical array, transformed by the same angle map on all
rows, preserves the Gibbs pushforward of the stationary real array. -/
theorem cueGibbsLaw_preserved {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {z : ∀ n, GTInteriorRow (univ : Set ℝ) n}
    {ν : Measure (GTInteriorRow (univ : Set ℝ) N)}
    {X : ∀ n, Time → Ω → GTPhysicalRow n} {hX : ∀ n t, StronglyMeasurable (X n t)}
    (h : HasHPMultilevelLaws μ 0 N z ν X hX)
    (hν : ν.map (closedRowReadout (N+1)) = (cueRealLaw N : Measure (Chamber (N+1))))
    (t : Time) :
    let Y := fun n t ω => angle ∘ X n t ω
    μ.map (fun ω => (Y N t ω, lowerRowsAt Y t N ω)) = cueGibbsLaw N := by
  intro Y
  let raw := fun ω => (X N t ω, lowerRowsAt X t N ω)
  let readReal := mapRowArray (Row := fun n => Chamber (n+1)) (Physical := GTPhysicalRow)
    (fun _ => Subtype.val) N
  let readAngles := mapRowArray (Row := GTPhysicalRow) (Physical := GTPhysicalRow) (fun _ y => angle ∘ y) N
  have hm : Measurable raw := (hX N t).measurable.prodMk
    (measurable_lowerRowsAt X (fun n t => (hX n t).measurable) t N)
  have hr : Measurable readReal := measurable_mapRowArray _ (fun _ => measurable_subtype_coe) N
  have ha : Measurable readAngles := measurable_mapRowArray _ (fun _ =>
    (continuous_pi fun i => contDiff_angle.continuous.comp (continuous_apply i)).measurable) N
  have he : (fun ω => (Y N t ω, lowerRowsAt Y t N ω)) = readAngles ∘ raw := by
    funext ω
    change (Y N t ω, lowerRowsAt Y t N ω) =
      (angle ∘ X N t ω, mapLowerRows (fun _ y => angle ∘ y) N (lowerRowsAt X t N ω))
    rw [mapLowerRows_lowerRowsAt (fun _ y => angle ∘ y) X t ω N]
  rw [he, ← Measure.map_map ha hm]
  have hG := h.physical_gibbs t
  change μ.map raw = ((((canonicalFiniteFamily 0 N).kernel t) ∘ₘ
    (ν.map (closedRowReadout (N+1)))) ⊗ₘ lowerRowsLink (Row := fun n => Chamber (n+1))
      OrbitalBoundary.orbitalAdjacent N).map readReal at hG
  have hTop : IsInvariant (canonicalFiniteFamily 0 N) (cueRealLaw N) :=
    canonical_finite_invariant 0 N zero_parameter_admissible
  rw [hG, hν, hTop t, Measure.map_map ha hr]
  unfold cueGibbsLaw
  congr 1
  funext x
  exact Prod.ext rfl (mapLowerRows_angles_comp N x.2)

/-- The invariant real CUE preimage is carried by strictly ordered rows,
so it provides an initial top law for the reflected array. -/
theorem exists_cueStrictTopLaw (N : ℕ) :
    ∃ ν : ProbabilityMeasure (GTInteriorRow (univ : Set ℝ) N),
      (ν : Measure (GTInteriorRow (univ : Set ℝ) N)).map (closedRowReadout (N+1)) =
        (cueRealLaw N : Measure (Chamber (N+1))) := by
  let z : GTInteriorRow (univ : Set ℝ) N :=
    ⟨fun i => (i.val : ℝ), ⟨fun i j hij => by
      change (i.val : ℝ) < (j.val : ℝ)
      exact_mod_cast (show i.val < j.val from hij), fun _ => mem_univ _⟩⟩
  let read : Chamber (N+1) → GTInteriorRow (univ : Set ℝ) N := fun x => observationIn z id x.val
  have hr : Measurable read :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_univ (N+1)).measurableSet
      z measurable_id).comp measurable_subtype_coe
  refine ⟨(cueRealLaw N).map read, ?_⟩
  change (((cueRealLaw N : Measure (Chamber (N+1))).map read).map (closedRowReadout (N+1))) = _
  rw [Measure.map_map (measurable_closedRowReadout (N+1)) hr]
  have he : ∀ᵐ x ∂(cueRealLaw N : Measure (Chamber (N+1))), (closedRowReadout (N+1) ∘ read) x = id x := by
    filter_upwards [(cueRealLaw_isHPLaw N).strict_ae] with x hx
    apply Subtype.ext
    change (observationIn z id x.val).val = x.val
    exact observationIn_coe_of_mem z id _ ⟨hx, fun _ => mem_univ _⟩
  rw [Measure.map_congr he, Measure.map_id]

/-- For every finite depth, the actual angle image of a reflected solution
of (15) preserves the multilevel CUE Gibbs probability at every time. -/
theorem exists_cueGibbs_evolution (N : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (hμ : @IsProbabilityMeasure Ω mΩ μ),
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hμ
    ∃ (ℱ : Filtration Time mΩ) (B : ∀ n, Fin (n+1) → Time → Ω → ℝ)
      (hB : ∀ n i, IsBrownianReal (B n i) μ) (hBa : ∀ n i, StronglyAdapted ℱ (B n i))
      (hind : ∀ n i r t, r ≤ t → Indep
        (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ)
      (X : GTReferenceFamily μ ℱ),
      iIndepFun (fun (i : HPArrayDriverIndex N) ω t => B i.1.val i.2 t ω) μ ∧
      HasHPEquation15 (hB := hB) (hBa := hBa) (hind := hind) 0 N X.raw X.lowerPush X.upperPush ∧
      ∀ t : Time,
        let Y := fun n t ω => angle ∘ X.raw n t ω
        μ.map (fun ω => (Y N t ω, lowerRowsAt Y t N ω)) = cueGibbsLaw N := by
  obtain ⟨ν, hν⟩ := exists_cueStrictTopLaw N
  obtain ⟨Ω, mΩ, μ, hμ, ℱ, B, hB, hBa, hind, ξ, z, X, hNull, hξ, hInit, hInd, hInitialInd, S, hEq, hLaw⟩ :=
    exists_hp_reflected_equation15_from_top_law 0 N (ν : Measure (GTInteriorRow (univ : Set ℝ) N))
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hμ
  exact ⟨Ω, mΩ, μ, hμ, ℱ, B, hB, hBa, hind, X, hInd, hEq, fun t => cueGibbsLaw_preserved hLaw hν t⟩

end HuaPickrell.Cayley
