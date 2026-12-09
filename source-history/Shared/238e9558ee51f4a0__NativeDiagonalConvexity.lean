import CannasHarness.NativeWeightedTransfer
import CannasHarness.NativeConvexFibers

noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace CannasHarness.NativeDiagonalConvexity
open NativeConicSparse NativeWeightedTransfer NativeLocalConeGlobal NativeConvexFibers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- These coefficient rules do not require independent or nonzero weights. -/
theorem finiteWeightCone_zero (w : ι → E) : (0 : E) ∈ finiteWeightCone w :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem finiteWeightCone_add (w : ι → E) {y z : E}
    (hy : y ∈ finiteWeightCone w) (hz : z ∈ finiteWeightCone w) :
    y + z ∈ finiteWeightCone w := by
  obtain ⟨a,ha,hay⟩ := hy
  obtain ⟨b,hb,hbz⟩ := hz
  refine ⟨fun i => a i + b i,fun i => add_nonneg (ha i) (hb i),?_⟩
  simp only [add_smul, Finset.sum_add_distrib, hay, hbz]

theorem finiteWeightCone_smul (w : ι → E) {t : ℝ} (ht : 0 ≤ t) {y : E}
    (hy : y ∈ finiteWeightCone w) : t • y ∈ finiteWeightCone w := by
  obtain ⟨a,ha,hay⟩ := hy
  refine ⟨fun i => t * a i, fun i => mul_nonneg ht (ha i),?_⟩
  simp only [mul_smul, ← Finset.smul_sum,hay]

theorem finiteWeightCone_convex (w : ι → E) : Convex ℝ (finiteWeightCone w) := by
  intro y hy z hz a b ha hb _
  exact finiteWeightCone_add w (finiteWeightCone_smul w ha hy) (finiteWeightCone_smul w hb hz)

/-- All local image and fiber hypotheses of the global theorem are
obtained from actual diagonal charts. The remaining scalar assumption
is explicitly globality of each local minimum, not convexity itself. -/
theorem convex_range_and_connected_fibers_of_diagonalCharts
    {X : Type*} [FiniteDimensional ℝ E] [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {f : X → E} (hf : Continuous f) (d : ∀ x, DiagonalChartAt f x)
    (hmin : localMinimumGlobal f) :
    Convex ℝ (range f) ∧ ∀ y, (f ⁻¹' {y}).Nonempty → IsConnected (f ⁻¹' {y}) :=
  convex_range_and_connected_fibers_of_closed_cone_germs hf (fun x => (d x).cone)
    (fun _ => finiteWeightCone_convex _)
    (fun _ => finiteWeightCone_isClosed _)
    (fun _ => finiteWeightCone_zero _)
    (fun _ _ ht _ hy => finiteWeightCone_smul _ ht hy)
    (fun x => eventually_mem_cone_of_diagonalCharts hf (d x))
    (coneNeighborhoodImage_of_diagonalCharts d) hmin (hasFiberChartBasis_range_of_diagonalCharts d)

end CannasHarness.NativeDiagonalConvexity
