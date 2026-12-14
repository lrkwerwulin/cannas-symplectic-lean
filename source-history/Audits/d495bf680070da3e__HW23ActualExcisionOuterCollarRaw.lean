import CannasHarness.HW23ActualExcisionOuterCollar

/-! Literal outward collar in the original complement and original clock. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric Topology
open scoped Manifold

namespace CannasHarness.Smooth.HW23ActualExcisionOuterCollarRaw

open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualExcisionOuterCollar

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [AddAction RadianCircle M]
local notation "IE" => (𝓘(ℝ,E))
local notation "F" => (actualSurfaceFixedSet M)

theorem literal_source_shell_glue (p : M) (hp : p ∈ F) {r R : ℝ}
    (hrR : r < R) (hT : closedBall (extChartAt IE p p) R ⊆ (extChartAt IE p).target)
    (hD : (F).PairwiseDisjoint (fun q : M => actualFixedClosedDisk (E := E) q R)) :
    (extChartAt IE p).symm '' {y : E | dist y (extChartAt IE p p) ∈ Ico r R} =
      (actualFiniteFixedExcision (E := E) r : Set M) ∩ actualFixedOpenDisk (E := E) p R :=
  actualExcisionCollarPatch_chart_eq p hp hrR hT hD

theorem literal_same_radius_ray (p : M) (hp : p ∈ F) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hT : closedBall (extChartAt IE p p) R ⊆ (extChartAt IE p).target)
    (hD : (F).PairwiseDisjoint (fun q : M => actualFixedClosedDisk (E := E) q R))
    (e : E ≃ₗᵢ[ℝ] ℂ) (t : ℝ) (s : Ico r R)
    (x : actualFixedChartSphere (E := E) p r)
    (hx : x.val = (extChartAt IE p).symm (ordinaryFixedPointChartCircle p e r (-t))) :
    (actualExcisionOuterCollar p hp hr hrR hT hD (x,s) : M) =
      (extChartAt IE p).symm (ordinaryFixedPointChartCircle p e s.val (-t)) :=
  actualExcisionOuterCollar_sameClock p hp hr hrR hT hD e t s x hx

#print axioms literal_source_shell_glue
#print axioms literal_same_radius_ray
end CannasHarness.Smooth.HW23ActualExcisionOuterCollarRaw
