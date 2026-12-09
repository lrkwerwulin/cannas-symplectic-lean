import CannasHarness.CodexAIGCChapter27FlatFiberInput
import CannasHarness.CodexAIGCChapter27CriticalOnlyHeight
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27AttainedFiberFromFlattening

open Ch27FlatFiberInput Ch27ManifoldCriticalModel Ch27CriticalHeight

variable {X H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- An attained level is connected when every intrinsic critical point has
actual flattened coordinates with the stated Hessian and rank conditions. -/
theorem isConnected_attainedFiber_of_coordinate_flattening
    (I : ModelWithCorners ℝ X H) [I.Boundaryless] [CompleteSpace X]
    [T2Space M] [CompactSpace M] [PreconnectedSpace M] {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (critical : ∀ x, mfderiv I 𝓘(ℝ) h x = 0 →
      CriticalCoordinateData (X := X) h x)
    {s : ℝ} (hs : s ∈ range h) : IsConnected (h ⁻¹' {s}) := by
  apply isConnected_fiber_of_criticalPointModels I hh _ hs
  intro x hx
  obtain ⟨t,v,a,b,c,k,u,W,S,hc,hk,hu,hflat,hsigned⟩ := critical x hx
  obtain ⟨hh',hd,hi,hslice,hdim⟩ := hflat
  obtain ⟨hW,hS,hP,hN⟩ := hsigned
  exact localHeightModelAt_of_coordinate_flattening h c hc k hk hu hh' hd hi hslice hdim W hW S hS hP hN

end CannasHarness.Smooth.Ch27AttainedFiberFromFlattening
