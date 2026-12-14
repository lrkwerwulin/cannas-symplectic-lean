import CannasHarness.Chapter28ActualOriginalFiniteHullReciprocalEdge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
open CannasHarness.Chapter28ActualWholeEdgeReciprocalGerms
open CannasHarness.Chapter28ActualOriginalFiniteHullReciprocalEdge

theorem raw_original_equal_hull_two_actual_vertex_ends {G M E ι κ : Type*}
    [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x) (hμ : Continuous μ)
    (hC : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (p q : M) (B : Module.Basis ι ℝ E) (B' : Module.Basis κ ℝ E)
    (hpG : ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Metric.ball (0:E) ε,
      ((∃ x : M, μ x = μ p+d) ↔ ∀ i : ι, 0 ≤ B.repr d i))
    (hqG : ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Metric.ball (0:E) ε,
      ((∃ x : M, μ x = μ q+d) ↔ ∀ j : κ, 0 ≤ B'.repr d j))
    (i : ι) (s : ℝ) (hs : 0 < s) (hS : μ q = μ p+s • B i) :
    ∃ V : Finset E, (V : Set E) = originalRangeExtremePoints (range μ) ∧
      range μ = convexHull ℝ (V : Set E) ∧ μ p ∈ V ∧ μ q ∈ V ∧
      (range μ ∩ {x | actualVertexAxisSupport B i (x-μ p) = 0} = segment ℝ (μ p) (μ q)) ∧
      ∃! j : κ, ∃ t : ℝ, 0 < t ∧ μ p = μ q+t • B' j ∧ s • B i = -(t • B' j) := by
  obtain ⟨V,hV,hP,hp,hq,_,hE,hR⟩ :=
    actualOriginalFiniteMomentHull_twoEndpoint_wholeEdge μ hInv hμ hC w p q B B' hpG hqG i s hs hS
  exact ⟨V,hV,hP,hp,hq,hE,hR⟩

private abbrev EdgeTestIndex := PUnit.{1}
private def edgeTestUnit : EdgeTestIndex := PUnit.unit

private def intervalLeftBasis : Module.Basis EdgeTestIndex ℝ ℝ :=
  Module.Basis.singleton EdgeTestIndex ℝ

private def intervalRightBasis : Module.Basis EdgeTestIndex ℝ ℝ :=
  intervalLeftBasis.map (LinearEquiv.smulOfNeZero ℝ ℝ (-2) (by norm_num))

private theorem intervalRightBasis_value (i : EdgeTestIndex) : intervalRightBasis i = -2 := by
  rw [intervalRightBasis,Module.Basis.map_apply,intervalLeftBasis,Module.Basis.singleton_apply]
  change (-2:ℝ)*1 = -2
  ring

private theorem intervalRightBasis_coordinate (d : ℝ) (i : EdgeTestIndex) :
    intervalRightBasis.repr d i = -d/2 := by
  have he := intervalRightBasis.sum_repr d
  rw [Fintype.sum_unique,intervalRightBasis_value] at he
  have hi : i = default := Subsingleton.elim _ _
  rw [hi]
  change intervalRightBasis.repr d default * (-2) = d at he
  linarith

private theorem intervalLeftBasis_true_germ :
    ActualFullInwardVertexGerm (Icc (0:ℝ) 1) 0 intervalLeftBasis := by
  refine ⟨1,zero_lt_one,fun d hd => ?_⟩
  have h : |d| < 1 := by
    simpa only [Real.norm_eq_abs] using (mem_ball_zero_iff.mp hd)
  rw [zero_add]
  simp only [intervalLeftBasis,Module.Basis.singleton_repr]
  exact ⟨fun hx _ => hx.1,fun hx => ⟨hx edgeTestUnit,(abs_lt.mp h).2.le⟩⟩

private theorem intervalRightBasis_true_germ :
    ActualFullInwardVertexGerm (Icc (0:ℝ) 1) 1 intervalRightBasis := by
  refine ⟨1,zero_lt_one,fun d hd => ?_⟩
  have h : |d| < 1 := by
    simpa only [Real.norm_eq_abs] using (mem_ball_zero_iff.mp hd)
  simp only [intervalRightBasis_coordinate,mem_Icc]
  refine ⟨fun hd' _ => ?_,fun hB => ?_⟩
  · linarith [hd'.2]
  · constructor
    · linarith [(abs_lt.mp h).1]
    · linarith [hB edgeTestUnit]

/-- A literal same edge can have unequal positive lengths in real
basis coordinates. The opposite physical displacements still agree
with exactly the negative sign. -/
theorem raw_actual_whole_edge_unequal_real_coordinate_lengths :
    ∃ (B B' : Module.Basis EdgeTestIndex ℝ ℝ) (s t : ℝ),
      ActualFullInwardVertexGerm (Icc (0:ℝ) 1) 0 B ∧
      ActualFullInwardVertexGerm (Icc (0:ℝ) 1) 1 B' ∧
      ActualExposedWholeEdge (Icc (0:ℝ) 1) 0 1 ∧
      0 < s ∧ 0 < t ∧ s ≠ t ∧ (1:ℝ) = 0+s • B edgeTestUnit ∧
      (0:ℝ) = 1+t • B' edgeTestUnit ∧ s • B edgeTestUnit = -(t • B' edgeTestUnit) := by
  have hQ : (1:ℝ) = 0+(1:ℝ) • intervalLeftBasis edgeTestUnit := by
    simp [intervalLeftBasis]
  obtain ⟨hEdge,_,_⟩ := actualEndpointGerms_sameWholeEdge_two_positive_axes
    (convex_Icc (0:ℝ) 1) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
    intervalLeftBasis intervalRightBasis intervalLeftBasis_true_germ intervalRightBasis_true_germ
    edgeTestUnit 1 zero_lt_one hQ
  refine ⟨intervalLeftBasis,intervalRightBasis,1,1/2,intervalLeftBasis_true_germ,
    intervalRightBasis_true_germ,hEdge,zero_lt_one,by norm_num,by norm_num,hQ,?_,?_⟩
  · norm_num [intervalRightBasis_value,smul_eq_mul]
  · norm_num [intervalLeftBasis,intervalRightBasis_value,smul_eq_mul]

#print axioms raw_original_equal_hull_two_actual_vertex_ends
#print axioms raw_actual_whole_edge_unequal_real_coordinate_lengths
