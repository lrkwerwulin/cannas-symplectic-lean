import CannasHarness.Chapter30MarkedActualJointOperatorDerivative

/-! Upgrade the exact original differential of Γ, not its associated
simpler linearized flow. The joint first derivative of P is the
actual operator derivative already established on the closed box;
the other summand is the actual velocity F(Γ,t). -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 380000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "Box(" c "," r ")" => (Set.prod (Metric.closedBall c (r/2)) I)
local notation "EndX" => (X →L[ℝ] X)

theorem MarkedSpatialSmallWindow.selected_operator_clock_contDiffOn_one
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContDiffOn ℝ 1 (markedSelectedOperatorClockEvaluation F) Box(c,r) := by
  have hD : ContDiffOn ℝ 0 (markedSelectedOperatorClockDifferential F) Box(c,r) :=
    contDiffOn_zero.2 W.selected_operator_clock_differential_continuousOn
  intro z hz
  change ContDiffWithinAt ℝ (0+1) (markedSelectedOperatorClockEvaluation F) Box(c,r) z
  rw [contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp),insert_eq_of_mem hz]
  exact ⟨_,self_mem_nhdsWithin,by simp,markedSelectedOperatorClockDifferential F,
    fun _ hy => W.selected_operator_joint_hasFDerivWithinAt hy,hD z hz⟩

theorem MarkedSpatialSmallWindow.selected_clock_velocity_contDiffOn_one
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContDiffOn ℝ 1 (markedSelectedClockVelocity F) Box(c,r) := by
  let j : X × ℝ → X × ℝ := fun z => (markedSelectedClockEvaluation F z,z.2)
  have hTime : ContDiffOn ℝ 1 (Prod.snd : X × ℝ → ℝ) Box(c,r) :=
    contDiff_snd.contDiffOn
  have hj : ContDiffOn ℝ 1 j Box(c,r) := W.selected_clock_contDiffOn_one.prodMk hTime
  have hjD : MapsTo j Box(c,r) D := by
    intro z hz
    exact W.picard.path_in_domain (W.picard.limit_path hz.1) hz.2
  have hF : ContDiffOn ℝ 1 F D := W.fieldSmooth.of_le (by simp)
  exact hF.comp hj hjD

theorem MarkedSpatialSmallWindow.selected_clock_differential_contDiffOn_one
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContDiffOn ℝ 1 (markedSelectedClockDifferential F) Box(c,r) := by
  let A := ContinuousLinearMap.fst ℝ X ℝ
  let B : X →L[ℝ] (X × ℝ →L[ℝ] X) :=
    ContinuousLinearMap.smulRightL ℝ (X × ℝ) X (ContinuousLinearMap.snd ℝ X ℝ)
  have hA : ContDiffOn ℝ 1 (fun _ : X × ℝ => A) Box(c,r) := contDiffOn_const
  have hPC := W.selected_operator_clock_contDiffOn_one.clm_comp hA
  have hV : ContDiffOn ℝ 1 (fun z => B (markedSelectedClockVelocity F z)) Box(c,r) :=
    B.contDiff.comp_contDiffOn W.selected_clock_velocity_contDiffOn_one
  exact hPC.add hV

end Cannas.ActualCoisotropicAffine
