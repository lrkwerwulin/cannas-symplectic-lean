import CannasHarness.CodexAIGCUnnumbered17CompactTopIntegral

set_option autoImplicit false
noncomputable section
open Module Set MeasureTheory
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.Smooth.Ch17TopIntegralPositivity
open Ch17TopFormChartIntegral Ch17TopFormPartition Ch17CompactTopIntegral Ch17HodgeOverlap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ}

/-- Compact smooth atlases admit the genuine finite cutoffs with nonnegative weights. -/
theorem exists_nonneg_finiteChartCutoffs :
    ∃ s : Finset M, ∃ P : FiniteChartCutoffs (↥s) E M, ∀ i x, 0 ≤ P.weight i x := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ,E) M
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  let s := hfin.toFinset
  refine ⟨s, {
    center := Subtype.val
    weight := fun i => ρ i.val
    smooth := fun i => (ρ i.val).contMDiff
    compact := fun _ => isClosed_closure.isCompact
    subordinate := fun i => hρ i.val
    total := ?_ }, fun i x => ρ.nonneg i.val x⟩
  intro x
  rw [Finset.sum_coe_sort s (fun i : M => ρ i x)]
  apply ρ.sum_finsupport' x (mem_univ x)
  intro i hi
  apply hfin.mem_toFinset.mpr
  exact ⟨x, (ρ.mem_finsupport x).mp hi⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- A smooth top form with nonnegative oriented chart coefficients has nonnegative integral. -/
theorem compactTopIntegral_nonneg_of_coeff (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (hA : A.IsSmooth)
    (hpos : ∀ p y, y ∈ (chartAt E p).target → 0 ≤ topFormCoefficient b A p y) :
    0 ≤ compactTopIntegral μ b A := by
  obtain ⟨s, P, hP⟩ := exists_nonneg_finiteChartCutoffs (E := E) (M := M)
  rw [compactTopIntegral_eq_partition μ b ho A hA P, finiteTopIntegral]
  apply Finset.sum_nonneg
  intro i _
  apply setIntegral_nonneg (chartAt E (P.center i)).open_target.measurableSet
  intro y hy
  rw [topFormCoefficient_weight]
  exact mul_nonneg (hP i _) (hpos _ _ hy)

/-- If each oriented chart coefficient is nonnegative and strictly positive at
the image of one point of the manifold, the actual compact top integral is positive. -/
theorem compactTopIntegral_pos_of_coeff (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (hA : A.IsSmooth)
    (hpos : ∀ p y, y ∈ (chartAt E p).target → 0 ≤ topFormCoefficient b A p y)
    (x : M)
    (hx : ∀ p, x ∈ (chartAt E p).source → 0 < topFormCoefficient b A p (chartAt E p x)) :
    0 < compactTopIntegral μ b A := by
  classical
  obtain ⟨s, P, hP⟩ := exists_nonneg_finiteChartCutoffs (E := E) (M := M)
  obtain ⟨i, hi⟩ : ∃ i, 0 < P.weight i x := by
    by_contra h
    push Not at h
    have hh (i : ↥s) : P.weight i x = 0 := le_antisymm (h i) (hP i x)
    simpa [hh] using P.total x
  rw [compactTopIntegral_eq_partition μ b ho A hA P, finiteTopIntegral]
  apply Finset.sum_pos' ?_ ⟨i, Finset.mem_univ _, ?_⟩
  · intro j _
    apply setIntegral_nonneg (chartAt E (P.center j)).open_target.measurableSet
    intro y hy
    rw [topFormCoefficient_weight]
    exact mul_nonneg (hP j _) (hpos _ _ hy)
  let p := P.center i
  let e := chartAt E p
  let f := topFormCoefficient b (weightForm (P.weight i) A) p
  have hi0 : x ∈ e.source := P.subordinate i (subset_tsupport _ hi.ne')
  have hfi : IntegrableOn f e.target μ := weighted_fullChart_integrable μ b A hA p _
    (P.smooth i) (P.compact i) (P.subordinate i)
  have hnn : 0 ≤ᵐ[μ.restrict e.target] f := by
    apply (ae_restrict_iff' e.open_target.measurableSet).mpr
    filter_upwards with y hy
    dsimp only [f]
    rw [topFormCoefficient_weight]
    exact mul_nonneg (hP i _) (hpos p y hy)
  have hh : 0 < f (e x) := by
    dsimp only [f]
    rw [topFormCoefficient_weight, e.left_inv hi0]
    exact mul_pos hi (hx p hi0)
  change 0 < ∫ y in e.target, f y ∂μ
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hfi]
  let U := e.target ∩ f ⁻¹' Ioi (0 : ℝ)
  have hU : IsOpen U := (topFormCoefficient_isSmooth b _
    (weightForm_isSmooth _ (P.smooth i) A hA) p).continuousOn.isOpen_inter_preimage
      e.open_target isOpen_Ioi
  have hne : U.Nonempty := ⟨e x, e.map_source hi0, hh⟩
  have hsub : U ⊆ Function.support f ∩ e.target := fun y hy => ⟨hy.2.ne', hy.1⟩
  exact lt_of_lt_of_le (hU.measure_pos μ hne) (measure_mono hsub)

#print axioms exists_nonneg_finiteChartCutoffs
#print axioms compactTopIntegral_nonneg_of_coeff
#print axioms compactTopIntegral_pos_of_coeff

end CannasHarness.Smooth.Ch17TopIntegralPositivity
