import CannasHarness.NativeScalarGlobalCharts
import CannasHarness.NativeConePolytope

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeMomentConeAssembly
open NativeConePolytope NativeScalarGlobalCharts NativeWeightedTransfer NativeDiagonalConvexity
open NativeConvexFibers NativeLocalConeGlobal

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompactSpace X]

omit [FiniteDimensional ℝ E] in
/-- When a compact convex image has local cone patches, its own extreme
points are finite and generate it, not merely an unspecified finite set. -/
theorem extreme_points_finite_and_hull
    {f : X → E} (hf : Continuous f) (hconv : Convex ℝ (range f))
    (C : X → Set E)
    (hs : ∀ x (t : ℝ), 0 ≤ t → ∀ v ∈ C x, t • v ∈ C x)
    (hg : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ v in 𝓝 (0 : E), f x + v ∈ f '' U ↔ v ∈ C x) :
    ((range f).extremePoints ℝ).Finite ∧ convexHull ℝ ((range f).extremePoints ℝ) = range f := by
  obtain ⟨A,hAf,_,hAs⟩ := exists_finite_centers_cover_extreme hf C hs hg
  have hfin := hAf.subset hAs
  exact ⟨hfin, by
    have hc := closure_convexHull_extremePoints (isCompact_range hf) hconv
    rwa [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at hc⟩

/-- Given actual local diagonal charts and scalar-fiber preconnectedness,
the map has compact convex polytope image with a finite vertex set and
every nonempty vector fiber is connected. The geometric charts and
scalar-fiber input are explicit; no polytope or global minimum is assumed. -/
theorem finite_polytope_and_connected_fibers_of_diagonalCharts
    [ConnectedSpace X] [T2Space X] {f : X → E} (hf : Continuous f)
    (d : ∀ x, DiagonalChartAt f x)
    (hconn : ∀ (l : E →L[ℝ] ℝ) a, IsPreconnected ((l ∘ f) ⁻¹' ({a} : Set ℝ))) :
    ((range f).extremePoints ℝ).Finite ∧
      convexHull ℝ ((range f).extremePoints ℝ) = range f ∧
      ∀ y, (f ⁻¹' {y}).Nonempty → IsConnected (f ⁻¹' {y}) := by
  obtain ⟨hc,hfibs⟩ := convex_range_and_connected_fibers_of_charts_of_connected_levels hf d hconn
  obtain ⟨hfin,hhull⟩ := extreme_points_finite_and_hull hf hc (fun x => (d x).cone)
    (fun _ _ ht _ hv => finiteWeightCone_smul _ ht hv) (fun x => by
      obtain ⟨B,hBo,hxB,_,_,hg⟩ := (d x).neighborhoods isOpen_univ (mem_univ x)
      exact ⟨B,hBo,hxB,hg⟩)
  exact ⟨hfin,hhull,hfibs⟩

end CannasHarness.NativeMomentConeAssembly
