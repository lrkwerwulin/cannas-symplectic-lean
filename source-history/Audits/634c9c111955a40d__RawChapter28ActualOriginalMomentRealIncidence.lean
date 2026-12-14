import CannasHarness.Chapter28ActualOriginalMomentRealIncidence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
open CannasHarness.Chapter28ActualInwardAxisAttainedEndpoint
open CannasHarness.Chapter28ActualExposedNeighborsOfFiniteHull
open CannasHarness.Chapter28ActualOriginalMomentRealIncidence

theorem raw_original_all_whole_neighbors_are_reached_with_opposite_axis {G M E ι : Type*}
    [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x) (hμ : Continuous μ)
    (hC : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (B : originalRangeExtremePoints (range μ) → Module.Basis ι ℝ E)
    (hG : ∀ p : originalRangeExtremePoints (range μ), ∃ ε : ℝ, 0 < ε ∧
      ∀ d ∈ Metric.ball (0:E) ε,
        ((∃ x : M, μ x = p.val+d) ↔ ∀ i : ι, 0 ≤ (B p).repr d i))
    (p : originalRangeExtremePoints (range μ)) :
    ∃ e : ι ≃ {q : E // ActualExposedWholeEdge (range μ) p.val q},
      ∀ i : ι, ∃ (q : originalRangeExtremePoints (range μ)) (x : M) (s : ℝ),
        μ x = q.val ∧ (e i).val = μ x ∧ 0 < s ∧ μ x = p.val+s • B p i ∧
          ∃! j : ι, ∃ t : ℝ, 0 < t ∧ p.val = μ x+t • B q j ∧ s • B p i = -(t • B q j) := by
  obtain ⟨e,hE⟩ := actualOriginalMoment_complete_real_exposed_neighbors μ hInv hμ hC w B hG p
  refine ⟨e,fun i => ?_⟩
  obtain ⟨q,s,he,hs,hf,hb⟩ := hE i
  obtain ⟨x,hx⟩ := q.property.1
  exact ⟨q,x,s,hx,he.trans hx.symm,hs,hx.trans hf,by simpa only [hx] using hb⟩

private abbrev TestIndex := PUnit.{1}
private def testIndex : TestIndex := PUnit.unit
private def intervalForward : Module.Basis TestIndex ℝ ℝ := Module.Basis.singleton TestIndex ℝ

theorem raw_literal_finite_interval_initial_axis_finds_actual_one :
    ∃ q : ({0,1} : Finset ℝ), q.val = 1 ∧
      (∃ s : ℝ, 0 < s ∧ q.val = (0:ℝ)+s • intervalForward testIndex) ∧
      ∀ v : ({0,1} : Finset ℝ), (∃ s : ℝ, 0 < s ∧ v.val = (0:ℝ)+s • intervalForward testIndex) →
        v = q := by
  classical
  let V : Finset ℝ := {0,1}
  let P := Icc (0:ℝ) 1
  have hHull : P = convexHull ℝ (V : Set ℝ) := by
    have hCast : (V : Set ℝ) = {0,1} := by simp [V]
    rw [hCast,convexHull_pair,segment_eq_Icc zero_le_one]
  have hE : ActualExposedWholeEdge P 0 1 := by
    refine ⟨zero_ne_one,0,fun _ _ => ?_,?_⟩
    · simp
    · rw [segment_eq_Icc zero_le_one]
      ext x
      simp [P]
  have hV : (V : Set ℝ) ⊆ originalRangeExtremePoints P := by
    intro x hx
    have h : x = 0 ∨ x = 1 := by simpa [V] using hx
    rcases h with rfl | rfl
    · exact actualExposedWholeEdge_target_extreme (actualExposedWholeEdge_symm hE)
    · exact actualExposedWholeEdge_target_extreme hE
  have hG : ActualFullInwardVertexGerm P 0 intervalForward := by
    refine ⟨1,zero_lt_one,fun d hd => ?_⟩
    have h : |d| < 1 := by simpa only [Real.norm_eq_abs] using (mem_ball_zero_iff.mp hd)
    rw [zero_add]
    simp only [intervalForward,Module.Basis.singleton_repr]
    exact ⟨fun hx _ => hx.1,fun hx => ⟨hx testIndex,(abs_lt.mp h).2.le⟩⟩
  obtain ⟨v,hv,hU⟩ := actualFiniteHull_inwardAxis_unique_vertex P V hHull hV
    ⟨le_rfl,zero_le_one⟩ intervalForward hG testIndex
  have hvOne : v.val = 1 := by
    have hCases : v.val = 0 ∨ v.val = 1 := by
      have hMem : v.val ∈ ({0,1} : Finset ℝ) := v.property
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hMem
    rcases hCases with hZero | hOne
    · obtain ⟨s,hs,hvEq⟩ := hv
      have hBad : (0:ℝ) = s := by
        simpa only [hZero,zero_add,intervalForward,Module.Basis.singleton_apply,smul_eq_mul,mul_one]
          using hvEq
      exact (hs.ne' hBad.symm).elim
    · exact hOne
  exact ⟨v,hvOne,hv,hU⟩

#print axioms raw_original_all_whole_neighbors_are_reached_with_opposite_axis
#print axioms raw_literal_finite_interval_initial_axis_finds_actual_one
