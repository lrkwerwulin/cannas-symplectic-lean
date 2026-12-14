import CannasHarness.HW23RadialHalfPlaneModel
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-! Register the genuine relative charts, and only such charts, as a
stock smooth atlas on the existing subtype topology. There is no need
for a nonempty subtype hypothesis: the atlas is empty in that case.
-/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23RelativeHalfPlaneAtlas
open CannasHarness.Smooth.HW23ActualHalfspaceOverlap
open CannasHarness.Smooth.HW23RadialHalfPlaneModel

local notation "P" => ℝ × ℝ
local notation "HP" => ClosedRadialHalfPlane
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

/-- An ambient open smooth chart exhibiting exactly the specified
subset as one side of the coordinate plane, on its actual source. -/
structure SmoothAmbientHalfPlaneWindow (A : Set M) where
  ambient : OpenPartialHomeomorph M P
  side : IsHalfspaceChartFor A ambient
  smooth : ContMDiffOn IE IP ∞ ambient ambient.source
  smoothInv : ContMDiffOn IP IE ∞ ambient.symm ambient.target

/-- Exact relative chart. Totalization away from the source is allowed
to use a common anchor; the common anchor is proof-irrelevant. -/
def SmoothAmbientHalfPlaneWindow.relative {A : Set M}
    (w : SmoothAmbientHalfPlaneWindow (E := E) A) (a : Nonempty A) :
    OpenPartialHomeomorph A HP :=
  restrictAmbientHalfspace (Classical.choice a) w.ambient w.side

@[implicit_reducible]
def actualRelativeHalfPlaneChartedSpace {A : Set M}
    (w : ∀ x : A, {w : SmoothAmbientHalfPlaneWindow (E := E) A // (x : M) ∈ w.ambient.source}) :
    ChartedSpace HP A where
  atlas := {c | ∃ (a : Nonempty A) (v : SmoothAmbientHalfPlaneWindow (E := E) A),
    c = v.relative a}
  chartAt x := (w x).val.relative ⟨x⟩
  mem_chart_source x := (w x).property
  chart_mem_atlas x := ⟨⟨x⟩,(w x).val,rfl⟩

/-- The actual relative chart family is a native IsManifold atlas: its
ordered chart transitions satisfy the stock groupoid criterion on the
whole domain, even along the boundary. -/
theorem actualRelativeHalfPlaneChartedSpace_smooth {A : Set M}
    (w : ∀ x : A, {w : SmoothAmbientHalfPlaneWindow (E := E) A // (x : M) ∈ w.ambient.source}) :
    letI := actualRelativeHalfPlaneChartedSpace w
    IsManifold radialHalfPlaneCorners ∞ A := by
  letI := actualRelativeHalfPlaneChartedSpace w
  apply isManifold_of_contDiffOn
  intro c d hc hd
  change ∃ (a : Nonempty A) (v : SmoothAmbientHalfPlaneWindow (E := E) A),
    c = v.relative a at hc
  change ∃ (a : Nonempty A) (v : SmoothAmbientHalfPlaneWindow (E := E) A),
    d = v.relative a at hd
  obtain ⟨a,u,rfl⟩ := hc
  obtain ⟨_,v,rfl⟩ := hd
  rw [← radialHalfPlaneCorners.image_eq]
  exact (restrictedHalfspaceTransition_modelSmooth (Classical.choice a)
    u.ambient v.ambient u.side v.side u.smooth u.smoothInv v.smooth v.smoothInv).1

/-- The value at the center of the true extended chart is the original
ambient chart value, not just equivalent to it under a chart change. -/
theorem actualRelativeHalfPlaneChartedSpace_center {A : Set M}
    (w : ∀ x : A, {w : SmoothAmbientHalfPlaneWindow (E := E) A // (x : M) ∈ w.ambient.source})
    (x : A) :
    letI := actualRelativeHalfPlaneChartedSpace w
    extChartAt radialHalfPlaneCorners x x = (w x).val.ambient x := by
  letI := actualRelativeHalfPlaneChartedSpace w
  change ((w x).val.relative ⟨x⟩ x : P) = (w x).val.ambient x
  exact restrictAmbientHalfspace_apply_val (Classical.choice (show Nonempty A from ⟨x⟩))
    (w x).val.ambient (w x).val.side x (w x).property

/-- The face of the native model's range is exactly the coordinate
line. This is a statement about the actual range, not the subtype's
ambient representation by definition alone. -/
theorem radialHalfPlaneCorners_frontier :
    frontier (range radialHalfPlaneCorners) = {z : P | z.1 = 0} := by
  rw [radialHalfPlaneCorners_range,show {z : P | 0 ≤ z.1} =
    Ici (0 : ℝ) ×ˢ (univ : Set ℝ) by ext z; simp, frontier_prod_univ_eq,frontier_Ici]
  ext z
  simp

#print axioms actualRelativeHalfPlaneChartedSpace_smooth
#print axioms actualRelativeHalfPlaneChartedSpace_center
#print axioms radialHalfPlaneCorners_frontier
end CannasHarness.Smooth.HW23RelativeHalfPlaneAtlas
