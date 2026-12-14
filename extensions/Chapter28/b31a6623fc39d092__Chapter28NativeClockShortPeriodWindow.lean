import CannasHarness.Chapter23ActualAddCircleAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
namespace CannasHarness.Chapter28NativeClockShortPeriodWindow
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

/-- The literal short clock interval has open phase image in the very
same reciprocal-period quotient topology, using the accepted native
window centered on the real time zero. -/
theorem nativeClockShortPeriodWindow_phaseImage_open
    (τ ε : ℝ) (hτ : 0<τ) (hε : 2*ε<τ) :
    IsOpen ((fun t : ℝ ↦ (t : AddCircle τ)) '' Metric.ball (0:ℝ) ε) := by
  let w := actualCircleWindow τ hτ (-τ/2)
  change IsOpen (w '' Metric.ball (0:ℝ) ε)
  apply w.isOpen_image_of_subset_source Metric.isOpen_ball
  intro t ht
  rw [actualCircleWindow_source]
  have h : |t| < ε := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
  obtain ⟨hL,hR⟩ := abs_lt.mp h
  exact ⟨by linarith,by linarith⟩

#print axioms nativeClockShortPeriodWindow_phaseImage_open
end CannasHarness.Chapter28NativeClockShortPeriodWindow
