import CannasHarness.Chapter30ActualLiouvilleWholeChart
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The actual Liouville measure, not an a priori product measure,
does not see an affine hyperplane section in a genuine chart.
This will apply to the seam once its angle is actually calibrated. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory Manifold Topology
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

/-- Any genuine nonzero continuous coordinate has null
affine level sets for the actual Euclidean Lebesgue measure. -/
theorem book_liouville_coordinate_hyperplane_null {m : ℕ}
    (L : RealCoordinates m→L[ℝ] ℝ) (hL : L≠0) (a : ℝ) :
    (volume : Measure (RealCoordinates m)) {y | L y=a}=0 := by
  let E := RealCoordinates m
  by_cases ha : ∃ z : E, L z=a
  · obtain ⟨z,hz⟩ := ha
    let K : Submodule ℝ E := L.toLinearMap.ker
    let A : AffineSubspace ℝ E := AffineSubspace.mk' z K
    have hK : K≠⊤ := by
      intro h
      have h0 : L.toLinearMap=0 := LinearMap.ker_eq_top.mp h
      apply hL
      apply ContinuousLinearMap.ext
      intro y
      exact congrArg (fun T : E→ₗ[ℝ]ℝ => T y) h0
    have hA : A≠⊤ := by
      intro h
      have hD : A.direction=K := AffineSubspace.direction_mk' z K
      rw [h,AffineSubspace.direction_top] at hD
      exact hK hD.symm
    have hs : {y : E | L y=a}=(A:Set E) := by
      ext y
      change L y=a ↔ y∈AffineSubspace.mk' z K
      rw [AffineSubspace.mem_mk',vsub_eq_sub]
      change L y=a ↔ L (y-z)=0
      rw [map_sub,hz,sub_eq_zero]
    rw [hs]
    exact Measure.addHaar_affineSubspace volume A hA
  · have hs : {y : E | L y=a}=∅ :=
      eq_empty_iff_forall_notMem.mpr (fun y hy => ha ⟨y,hy⟩)
    rw [hs,measure_empty]

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "V" => RealCoordinates (2*n)
local notation "IV" => 𝓘(ℝ,V)

/-- The ambient native Liouville measure of a real affine-clock
or affine-angle coordinate slice in any true chart is zero. -/
theorem actual_book_liouville_chart_affine_seam_null
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w)
    (e : OpenPartialHomeomorph V M) (he : ContMDiffOn IV IV ∞ e e.source)
    (L : V→L[ℝ] ℝ) (hL : L≠0) (a : ℝ) :
    η.measure (e '' (e.source∩{y | L y=a}))=0 := by
  let U := e.source∩{y | L y=a}
  have hSet : MeasurableSet {y : V | L y=a} := isClosed_eq L.continuous continuous_const |>.measurableSet
  have hU : MeasurableSet U := e.open_source.measurableSet.inter hSet
  have h₀ : (volume : Measure V) U=0 :=
    measure_mono_null inter_subset_right (book_liouville_coordinate_hyperplane_null L hL a)
  change η.measure (e '' U)=0
  rw [actual_book_liouville_whole_chart_measure w η e he U hU inter_subset_left,
    Measure.restrict_eq_zero.mpr h₀,lintegral_zero_measure]

#print axioms book_liouville_coordinate_hyperplane_null
#print axioms actual_book_liouville_chart_affine_seam_null
end CannasHarness.Smooth.Ch30BookCircle
