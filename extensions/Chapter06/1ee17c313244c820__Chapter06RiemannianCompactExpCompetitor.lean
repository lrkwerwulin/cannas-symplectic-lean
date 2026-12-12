import CannasHarness.Chapter06RiemannianCompactNativeExp
import CannasHarness.Chapter06RiemannianCompactMetricDisk
import CannasHarness.Chapter06RiemannianNearestOrthogonality

/-! Every actual glued shooting is a genuine geodesic competitor of
length equal to the original tangent norm. This also applies to
normal vectors whose endpoints are not yet established to be nearest. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 810000
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IE M

theorem CompactNativeExponential.actual_competitor_length_bound
    {G : SmoothRiemannianMetric E M} {K : Set M} (g : CompactNativeExponential G K)
    {z : TM} (hz : z ∈ g.domain) :
    originalPiecewiseEDist G z.proj (g.toFun z) ≤
      ENNReal.ofReal (Real.sqrt (originalTangentSquare G z)) := by
  obtain ⟨p,A,hP,hE⟩ := g.agrees_with_actual_local_branch z hz
  let c := extChartAt IE p
  let w := nativePhaseChart (E := E) p z
  have hx := (nativePhaseChart_source p z).1 hP.1
  have hS : w ∈ A.unitDomain := hP.2
  have he : g.toFun z = c.symm (A.exp w) := hE.eq_of_nhds
  have hB : c.symm w.1 = z.proj := by
    change c.symm (nativePhaseChart p z).1 = _
    rw [nativePhaseChart_apply p z hx]
    exact c.left_inv hx
  have hSq : originalTangentSquare G z = phaseEnergy (chartGram G p) w :=
    originalTangentSquare_in_chart G p z hx
  rw [he,hSq,←hB]
  exact actual_geodesic_competitor_distance_le A hS

#print axioms CompactNativeExponential.actual_competitor_length_bound
end CannasHarness.Smooth.Ch06RiemannianCoordinates
