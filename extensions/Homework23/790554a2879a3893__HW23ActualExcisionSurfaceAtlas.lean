import CannasHarness.HW23RelativeHalfPlaneAtlas
import CannasHarness.HW23ActualExcisionInterior
import CannasHarness.HW23ActualExcisionHalfspace

/-! The original excised surface, with its actual subtype topology,
has a native smooth boundary atlas for small simultaneous radii.
Its native coordinate face is exactly the original ambient frontier.
No integration or assertion of Stokes is part of this result. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
noncomputable section
open Set Topology Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionSurfaceAtlas
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualExcisionHalfspace
open CannasHarness.Smooth.HW23ActualHalfspaceOverlap
open CannasHarness.Smooth.HW23RadialHalfPlaneModel
open CannasHarness.Smooth.HW23RelativeHalfPlaneAtlas
open CannasHarness.Smooth.HW23ActualExcisionInterior
open CannasHarness.Smooth.HW23ActualUniformRadialJet

local notation "P" => ℝ × ℝ
local notation "HP" => ClosedRadialHalfPlane
local notation "I" => radialHalfPlaneCorners
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [AddAction RadianCircle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [ProperSpace E] [T2Space M]
local notation "A" r => (actualFiniteFixedExcision (E := E) r : Set M)

private def nativeExcisionChosenCenter (s : Set M) (x : M) : P := by
  classical
  exact if x ∈ interior s then (1,0) else (0,0)

/-- For every sufficiently small positive radius, the full actual
excised subset has a stock smooth manifold structure with boundary.
The centers of honest interior charts have first coordinate 1; the
centers of actual frontier charts have first coordinate 0. Native
extended-chart boundary membership is exactly ambient frontier
membership (and hence membership in the union of true chart spheres). -/
theorem actualExcision_surfaceAtlas (hFinite : (actualSurfaceFixedSet M).Finite)
    (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
      ∃ C : ChartedSpace HP (A r),
        letI := C
        IsManifold I ∞ (A r) ∧
        (∀ x : A r, (x : M) ∈ interior (A r) → extChartAt I x x = (1,0)) ∧
        (∀ x : A r, (x : M) ∈ frontier (A r) → extChartAt I x x = (0,0)) ∧
        (∀ x : A r, extChartAt I x x ∈ frontier (range I) ↔
          (x : M) ∈ ⋃ p ∈ actualSurfaceFixedSet M, actualFixedChartSphere (E := E) p r) := by
  classical
  obtain ⟨s,hs,hF⟩ := actualFiniteFixedExcision_frontier (E := E) hFinite
  obtain ⟨t₀,ht₀,hC⟩ := actualExcision_localHalfspace hFinite e
  refine ⟨min s t₀,lt_min hs ht₀,?_⟩
  intro r hr hR
  have hRs : r ≤ s := (hR.trans_le (min_le_left _ _)).le
  have hRt : r < t₀ := hR.trans_le (min_le_right _ _)
  obtain ⟨_,_,hFront⟩ := hF r hr hRs
  have hCover (x : A r) : ∃ W : SmoothAmbientHalfPlaneWindow (E := E) (A r),
      (x : M) ∈ W.ambient.source ∧ W.ambient x = nativeExcisionChosenCenter (A r) x := by
    by_cases hx : (x : M) ∈ interior (A r)
    · obtain ⟨H,hHx,hHx1,hU,hPos,hSm,hSi⟩ := actualInterior_positiveAmbientChart (A r) x hx e
      have hSide : IsHalfspaceChartFor (A r) H := by
        intro y hy
        exact iff_of_true (interior_subset (hU hy)) (le_of_lt (hPos y hy))
      exact ⟨⟨H,hSide,hSm,hSi⟩,hHx,by simpa [nativeExcisionChosenCenter,hx] using hHx1⟩
    · have hFr : (x : M) ∈ frontier (A r) :=
        (mem_frontier_iff_notMem_interior x.property).2 hx
      rw [hFront] at hFr
      obtain ⟨p,hp,hpS⟩ := mem_iUnion₂.mp hFr
      have hCircle : (x : M) ∈ range (actualClockwiseNativeCircle p e r) := by
        change (x : M) ∈ range (fun t : ℝ => (extChartAt 𝓘(ℝ,E) p).symm
          (ordinaryFixedPointChartCircle p e r (-t)))
        rw [← actualFixedChartSphere_eq_clockwiseRange p e r hr]
        exact hpS
      obtain ⟨t,ht⟩ := hCircle
      obtain ⟨H,hHq,hH0,hHs,hHi,_,hSide⟩ := hC r hr hRt p hp t
      have hxH : (x : M) ∈ H.source := by rwa [ht] at hHq
      have hx0 : H x = (0,0) := by rwa [ht] at hH0
      have hSign : IsHalfspaceChartFor (A r) H := fun y hy => (hSide y hy).2.2
      exact ⟨⟨H,hSign,hHs,hHi⟩,hxH,by simpa [nativeExcisionChosenCenter,hx] using hx0⟩
  let w (x : A r) : {W : SmoothAmbientHalfPlaneWindow (E := E) (A r) //
      (x : M) ∈ W.ambient.source} := ⟨(hCover x).choose,(hCover x).choose_spec.1⟩
  let C := actualRelativeHalfPlaneChartedSpace w
  letI := C
  have hCenter (x : A r) : extChartAt I x x = nativeExcisionChosenCenter (A r) x :=
    (actualRelativeHalfPlaneChartedSpace_center w x).trans (hCover x).choose_spec.2
  have hFr (x : A r) :
      (x : M) ∈ frontier (A r) ↔ (x : M) ∉ interior (A r) :=
    mem_frontier_iff_notMem_interior x.property
  refine ⟨C,actualRelativeHalfPlaneChartedSpace_smooth w,?_,?_,?_⟩
  · intro x hx
    rw [hCenter,nativeExcisionChosenCenter,if_pos hx]
  · intro x hx
    rw [hCenter,nativeExcisionChosenCenter,if_neg ((hFr x).1 hx)]
  · intro x
    rw [← hFront,hFr x,radialHalfPlaneCorners_frontier,hCenter]
    by_cases hx : (x : M) ∈ interior (A r)
    · simp [nativeExcisionChosenCenter,hx]
    · simp [nativeExcisionChosenCenter,hx]

#print axioms actualExcision_surfaceAtlas
end CannasHarness.Smooth.HW23ActualExcisionSurfaceAtlas
