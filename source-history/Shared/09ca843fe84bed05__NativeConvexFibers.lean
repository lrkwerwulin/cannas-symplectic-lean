import CannasHarness.NativeOneSheet
import CannasHarness.NativeLocalConeGlobal
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeConvexFibers
open NativeRefinedPatches NativeComponentSheets NativeComponentCover NativeOneSheet
open NativeLocalConeGlobal
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

theorem covering_bijective_of_simplyConnected [PreconnectedSpace X] [SimplyConnectedSpace E]
    [LocPathConnectedSpace E] {p : X → E} (hp : IsCoveringMap p) (x₀ : X) :
    Function.Bijective p := by
  obtain ⟨s, ⟨ha, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id E) (p x₀) x₀ rfl
  have hr : Function.RightInverse s p := fun y => congr_fun hs y
  exact ⟨(leftInverse_of_based_section hp s.continuous hr x₀ ha).injective, hr.surjective⟩

theorem connected_fibers_of_convex_range
    [CompactSpace X] [ConnectedSpace X] [T2Space X] [T2Space E]
    [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {f : X → E} (hf : Continuous f)
    (hc : Convex ℝ (range f)) (ho : IsOpenMap (rangeFactorization f))
    (hB : HasFiberChartBasis (rangeFactorization f)) (y : E)
    (hy : (f ⁻¹' {y}).Nonempty) : IsConnected (f ⁻¹' {y}) := by
  let g := rangeFactorization f
  obtain ⟨x, hx⟩ := hy
  have hx' : f x = y := hx
  let z : range f := ⟨y, x, hx'⟩
  have ha : (g ⁻¹' {z}).Nonempty := ⟨x, Subtype.ext hx'⟩
  letI := hc.contractibleSpace (range_nonempty f)
  letI := hc.locPathConnectedSpace
  letI := connectedSpace_components g
  have hcov := base_isCoveringMap (continuous_rangeFactorization_iff.mpr hf) ho hB
  have h := isConnected_fiber_of_injective_base
    (covering_bijective_of_simplyConnected hcov (project g x)).injective z ha
  have he : g ⁻¹' {z} = f ⁻¹' {y} := by
    ext a
    change g a = z ↔ f a = y
    exact Subtype.ext_iff
  rwa [he] at h

theorem convex_range_and_connected_fibers_of_closed_cone_germs
    [CompactSpace X] [ConnectedSpace X] [T2Space X] [T2Space E]
    [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {f : X → E} (hf : Continuous f) (C : X → Set E)
    (hc : ∀ x, Convex ℝ (C x)) (hcc : ∀ x, IsClosed (C x))
    (h0 : ∀ x, 0 ∈ C x)
    (hs : ∀ x (t : ℝ), 0 ≤ t → ∀ v ∈ C x, t • v ∈ C x)
    (hnear : ∀ x, ∀ᶠ y in 𝓝 x, f y - f x ∈ C x)
    (hgerm : coneNeighborhoodImage f C) (hmin : localMinimumGlobal f)
    (hB : HasFiberChartBasis (rangeFactorization f)) :
    Convex ℝ (range f) ∧ ∀ y, (f ⁻¹' {y}).Nonempty → IsConnected (f ⁻¹' {y}) := by
  obtain ⟨hv, ho⟩ := convex_and_open_of_closed_cone_germs f C
    (isCompact_range hf).isClosed hc hcc h0 hs hnear hgerm hmin
  exact ⟨hv, connected_fibers_of_convex_range hf hv ho hB⟩

end CannasHarness.NativeConvexFibers
