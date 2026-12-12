import CannasHarness.Chapter27ActualNativePicardFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Actual smooth autonomous chart cutoff, with no closed-time
extension premise: restrict the actual tangent-bundle readout and
use a plateau whose entire closed support lies inside the chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000

noncomputable section
open Set Function Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- The genuine tangent-coordinate expression is smooth on the
entire open chart target, not merely C¹ at its center. -/
theorem actual_native_pushed_field_contDiffOn_target
    (V : SmoothVectorField E M) (p : M) :
    ContDiffOn ℝ ∞ (actualNativePushedField V p) (extChartAt IE p).target := by
  let e := extChartAt IE p
  let f : M → TangentBundle IE M := fun q => ⟨q,V.atPoint q⟩
  let c := chartAt (ModelProd E E) (f p)
  have hf : ContMDiff IE (IE).tangent ∞ f := V.smooth
  have hS : MapsTo f (chartAt E p).source c.source := by
    intro x hx
    exact ⟨hx,hx,mem_univ _⟩
  have hC : ContMDiffOn (IE).tangent 𝓘(ℝ,E × E) ∞
      (extChartAt (IE).tangent (f p)) c.source := contMDiffOn_extChartAt
  have hE : ContMDiffOn 𝓘(ℝ,E) IE ∞ e.symm e.target := contMDiffOn_extChartAt_symm p
  have hM : MapsTo e.symm e.target (chartAt E p).source := by
    intro x hx
    simpa only [e,extChartAt_source] using (e.map_target hx)
  have hG : ContDiffOn ℝ ∞
      (extChartAt (IE).tangent (f p) ∘ f ∘ e.symm) e.target :=
    ((hC.comp (hf.contMDiffOn.comp hE hM)) (hS.comp hM)).contDiffOn
  exact hG.snd

variable [FiniteDimensional ℝ E]

/-- A true globally smooth autonomous field in the Euclidean model
whose restriction near the initial chart center is exactly the
given native pushed field. Smoothness away from the chart is proved
using the genuine open complement of the closed support. -/
theorem exists_actual_autonomous_pushed_field_plateau
    (V : SmoothVectorField E M) (p : M) :
    ∃ U : Set E, IsOpen U ∧ extChartAt IE p p∈U ∧ U⊆(extChartAt IE p).target ∧
      ∃ X : E → E, ContDiff ℝ ∞ X ∧ EqOn X (actualNativePushedField V p) U := by
  let e := extChartAt IE p
  let a := e p
  have ha : a∈e.target := e.map_source (mem_extChartAt_source p)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_extChartAt_target p).mem_nhds ha)
  let b : ContDiffBump a := ⟨r/4,r/2,by positivity,by linarith⟩
  let X : E → E := fun y => b y • actualNativePushedField V p y
  have hSup : tsupport b ⊆ e.target := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show b.rOut<r from by dsimp [b]; linarith)).trans hrsub
  have hX : ContDiff ℝ ∞ X := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y∈e.target
    · exact b.contDiff.contDiffAt.smul
        ((actual_native_pushed_field_contDiffOn_target V p).contDiffAt
          ((isOpen_extChartAt_target p).mem_nhds hy))
    · have hnot : y∈(tsupport b)ᶜ := fun h => hy (hSup h)
      have hEq : X =ᶠ[𝓝 y] (fun _ : E => (0:E)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
        have hzB : b z=0 := not_ne_iff.mp (fun h => hz (subset_closure h))
        simp [X,hzB]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  refine ⟨ball a (r/4),isOpen_ball,mem_ball_self (by positivity),
    (ball_subset_ball (by linarith)).trans hrsub,X,hX,?_⟩
  intro y hy
  have hOne : b y=1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
  simp [X,hOne]

#print axioms actual_native_pushed_field_contDiffOn_target
#print axioms exists_actual_autonomous_pushed_field_plateau
end CannasHarness.Smooth.Ch30ActualCircleCoupling
