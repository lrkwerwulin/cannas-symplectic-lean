import CannasHarness.HW23ActualExcisionBoundaryComponents

/-! Word-for-word raw type check of the true finite family of clockwise
circle components on the literal small excision frontier. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Metric
open scoped Manifold

namespace CannasHarness.Smooth.HW23ActualExcisionBoundaryComponentsRaw
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualExcisionBoundaryComponents

theorem literal_clock_exact (s t : ℝ) :
    ordinaryUnitClock (-s) = ordinaryUnitClock (-t) ↔
      (s : AddCircle (2 * Real.pi)) = t :=
  actualClockwiseUnitClock_eq_iff s t

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [AddAction RadianCircle M]
local notation "IE" => (𝓘(ℝ,E))
local notation "F" => (actualSurfaceFixedSet M)
local notation "B" r:max => (frontier (actualFiniteFixedExcision (E := E) r : Set M))

theorem literal_entire_component (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ)
    (r : ℝ) (hr : 0 < r)
    (hT : ∀ p ∈ F, closedBall (extChartAt IE p p) r ⊆ (extChartAt IE p).target)
    (hSep : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p r))
    (hFront : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r)
    (p : F) (t : AddCircle (2 * Real.pi)) :
    connectedComponent (actualExcisionBoundaryHomeo hF e r hr hT hSep hFront (p,t)) =
      range (fun u : AddCircle (2 * Real.pi) =>
        actualExcisionBoundaryHomeo hF e r hr hT hSep hFront (p,u)) :=
  actualExcisionBoundaryHomeo_component hF e r hr hT hSep hFront p t

variable [ProperSpace E]

theorem literal_whole_small_frontier (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ H : (F × AddCircle (2 * Real.pi)) ≃ₜ B r, ∀ (p : F) (t : ℝ),
        (H (p,(t : AddCircle (2 * Real.pi))) : M) =
          (extChartAt IE p.val).symm (ordinaryFixedPointChartCircle p.val e r (-t)) :=
  actualExcisionBoundaryHomeo_smallRadius hF e

#print axioms literal_clock_exact
#print axioms literal_entire_component
#print axioms literal_whole_small_frontier
end CannasHarness.Smooth.HW23ActualExcisionBoundaryComponentsRaw
