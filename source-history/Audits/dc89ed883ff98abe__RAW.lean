import CannasHarness.HW23ActualExcisionSurfaceAtlas

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Topology Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionSurfaceAtlasRAW
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualHalfspaceOverlap
open CannasHarness.Smooth.HW23RadialHalfPlaneModel
open CannasHarness.Smooth.HW23ActualExcisionSurfaceAtlas
open CannasHarness.Smooth.HW23RelativeHalfPlaneAtlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "I" => radialHalfPlaneCorners

theorem raw_excision_subtype_manifold_and_actual_boundary
    (hf : ({p : M | ∀ a : RadianCircle, a +ᵥ p = p} : Set M).Finite)
    (e : E ≃ₗᵢ[ℝ] ℂ) :
    let F : Set M := {p : M | ∀ a : RadianCircle, a +ᵥ p = p}
    let c := fun p : M => extChartAt IE p
    let A := fun r : ℝ => (⋃ q ∈ F, (c q).symm '' ball (c q q) r)ᶜ
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
      ∃ C : ChartedSpace {z : ℝ × ℝ // 0 ≤ z.1} (A r),
        letI := C
        IsManifold I ∞ (A r) ∧
        (∀ x : A r, (x : M) ∈ interior (A r) → extChartAt I x x = (1,0)) ∧
        (∀ x : A r, (extChartAt I x x).1 = 0 ↔
          ∃ q ∈ F, (x : M) ∈ (c q).symm '' sphere (c q q) r) := by
  letI : ProperSpace E := e.symm.antilipschitz.properSpace e.symm.continuous e.symm.surjective
  obtain ⟨R,hR,hA⟩ := actualExcision_surfaceAtlas (E := E) (M := M) hf e
  refine ⟨R,hR,?_⟩
  intro r hr hrR
  obtain ⟨C,hM,hIn,_,hFace⟩ := hA r hr hrR
  letI := C
  refine ⟨C,hM,hIn,?_⟩
  intro x
  have h := hFace x
  rw [radialHalfPlaneCorners_frontier] at h
  refine h.trans ⟨?_,?_⟩
  · intro hx
    obtain ⟨q,hq,hqs⟩ := mem_iUnion₂.mp hx
    exact ⟨q,hq,hqs⟩
  · rintro ⟨q,hq,hqs⟩
    exact mem_iUnion₂.mpr ⟨q,hq,hqs⟩

#print axioms raw_excision_subtype_manifold_and_actual_boundary
end CannasHarness.Smooth.HW23ActualExcisionSurfaceAtlasRAW
