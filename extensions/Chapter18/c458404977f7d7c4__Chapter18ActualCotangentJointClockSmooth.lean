import CannasHarness.Chapter18ActualLocalCotangentLiftClock
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth spatial/time cotangent clock on a genuine given source;
no supplied regularity of a cotangent lift. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_joint_cotangent_clock_smooth_at {F G : ℝ × E → E}
    {U V : Set (ℝ × E)} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G V)
    (hmap : MapsTo (markedClockMap F) U V) {w : ℝ × Phase E}
    (hw : (w.1,w.2.1) ∈ U) :
    ContDiffAt ℝ ∞ (fun u : ℝ × Phase E => liftedCotangentClock F G u.2 u.1) w := by
  let l := fun u : ℝ × Phase E => (u.1,u.2.1)
  let m := fun u : ℝ × Phase E => (u.1,F (l u))
  have hl : ContDiffAt ℝ ∞ l w :=
    contDiffAt_fst.prodMk (contDiffAt_fst.comp w contDiffAt_snd)
  have hc : ContDiffAt ℝ ∞ (fun u => F (l u)) w :=
    ((hF (l w) hw).contDiffAt (hU.mem_nhds hw)).comp w hl
  have hm : ContDiffAt ℝ ∞ m w := contDiffAt_fst.prodMk hc
  have hv : m w ∈ V := hmap hw
  have hD : ContDiffAt ℝ ∞ (fun u => fderiv ℝ G (m u)) w :=
    (((hG (m w) hv).contDiffAt (hV.mem_nhds hv)).fderiv_right (m := ∞) (by simp)).comp w hm
  have hS : ContDiffAt ℝ ∞ (fun u => spatial G (m u)) w :=
    hD.clm_comp contDiffAt_const
  have hp : ContDiffAt ℝ ∞ (fun u : ℝ × Phase E => u.2.2) w :=
    contDiffAt_snd.comp w contDiffAt_snd
  exact hc.prodMk (hp.clm_comp hS)

#print axioms actual_joint_cotangent_clock_smooth_at
end CannasHarness.Smooth.Ch18ActualCotangentLift
