import CannasHarness.Chapter28ActualSmoothAssociatedTube

/-! A genuine invariant balanced/star-shaped normal window, constructed
inside an arbitrary accepted associated tube. This supplies the domain
needed for actual fiberwise relative homotopy, not a symplectic model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28InvariantRadialNormalWindow
open CannasHarness.NativeInvariantNeighborhood

section Generic
variable {H V : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction H V]

/-- Compact linear isotropy yields a genuinely open invariant radial
window. It is not falsely assumed that the arbitrary previous window
was star-shaped or that the original action preserves its Euclidean norm. -/
theorem exists_invariant_balanced_window
    (hc : Continuous (fun z : H × V ↦ z.1 • z.2))
    (hzero : ∀ h : H, h • (0 : V) = 0)
    (hlin : ∀ (h : H) (t : ℝ) (v : V), h • (t • v) = t • (h • v))
    (O : Set V) (hO : IsOpen O) (h0 : (0 : V) ∈ O) :
    ∃ W : Set V, IsOpen W ∧ (0 : V) ∈ W ∧ W ⊆ O ∧
      (∀ (h : H) (v : V), h • v ∈ W ↔ v ∈ W) ∧
      ∀ (t : ℝ), |t| ≤ 1 → ∀ v ∈ W, t • v ∈ W := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0)
  let W := invariantCore (G := H) (Metric.ball (0 : V) r)
  refine ⟨W,isOpen_invariantCore hc Metric.isOpen_ball,?_,
    (invariantCore_subset _).trans hball,fun h v ↦ smul_mem_invariantCore_iff _ h v,?_⟩
  · intro h
    rw [hzero]
    simpa only [Metric.mem_ball,dist_self] using hr
  · intro t ht v hv h
    rw [hlin]
    have hvh : ‖h • v‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hv h
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht) hvh
end Generic

section Actual
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The actual derivative H action commutes with normal radial scaling. -/
theorem actual_normal_radial_commutes (h : ↥(ψ.stabilizer p)) (t : ℝ) (v : N) :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    h • (t • v) = t • (h • v) := by
  apply Subtype.ext
  change stabilizerRepresentation ψ p h (t • v.val) = t • stabilizerRepresentation ψ p h v.val
  exact map_smul _ _ _

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Inside the ACTUAL tube domain, construct an open actual-H-invariant
radial domain valid for all |t|≤1. No H Lie atlas or invariant norm is supplied. -/
theorem exists_actual_radial_normal_window (T : ActualTopologicalAssociatedTube ψ p C) :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    ∃ W : Set N, IsOpen W ∧ (0 : N) ∈ W ∧ W ⊆ T.normalDomain ∧
      (∀ (h : ↥(ψ.stabilizer p)) (v : N), h • v ∈ W ↔ v ∈ W) ∧
      ∀ (t : ℝ), |t| ≤ 1 → ∀ v ∈ W, t • v ∈ W := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  exact exists_invariant_balanced_window (normalAction_continuous ψ p C)
    (normalAction_zero ψ p C) (actual_normal_radial_commutes) T.normalDomain T.normal_open T.normal_zero
end Actual
end CannasHarness.Chapter28InvariantRadialNormalWindow
