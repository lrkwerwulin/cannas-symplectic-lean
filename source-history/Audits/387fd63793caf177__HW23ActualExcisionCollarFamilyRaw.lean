import CannasHarness.HW23ActualExcisionCollarFamily

/-! The full inherited excised subtype, the literal ambient frontier,
all fixed points, and an exact identity at the seam. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Metric
open scoped Manifold

namespace CannasHarness.Smooth.HW23ActualExcisionCollarFamilyRaw
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualExcisionCollarFamily

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [AddAction RadianCircle M] [T2Space M] [ProperSpace E]
local notation "A" r:max => (actualFiniteFixedExcision (E := E) r : Set M)
local notation "B" r:max => (frontier (A r))

theorem literal_whole_open_collar (hF : (actualSurfaceFixedSet M).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → ∀ hrR : r < R,
      IsOpen (⋃ p : actualSurfaceFixedSet M, {x : A r | x.val ∈ actualFixedOpenDisk (E := E) p.val R}) ∧
      ∃ K : ((B r) × Ico r R) ≃ₜ
        (⋃ p : actualSurfaceFixedSet M, {x : A r | x.val ∈ actualFixedOpenDisk (E := E) p.val R}),
        ∀ x : B r, (K (x,⟨r,le_rfl,hrR⟩)).val.val = x.val :=
  actualExcisionGlobalCollar_smallRadius hF e

#print axioms literal_whole_open_collar
end CannasHarness.Smooth.HW23ActualExcisionCollarFamilyRaw
