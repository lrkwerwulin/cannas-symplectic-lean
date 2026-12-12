import CannasHarness.Chapter28SquaredRadiusInteriorDerivative
import Mathlib.Analysis.Calculus.FDeriv.Extend
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace CannasHarness.Chapter28SquaredRadiusBoundaryDerivative
open CannasHarness.Chapter28EvenAxisDerivativeData
open CannasHarness.Chapter28SquaredRadiusInteriorDerivative
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (f : X × ℝ → V) (U : Set X) (hU : IsOpen U) (r : ℝ)
  (hf : ContDiffOn ℝ ∞ f (U×ˢIoo (-r) r))
  (hEven : ∀z∈U×ˢIoo (-r) r,f (axisReflect X z)=f z)
local notation "D" => squaredAxisHalfWindow U r
local notation "O" => squaredAxisOpenWindow U r
local notation "g" => evenAxisSquareDescend f
local notation "B" => evaluatedSquaredAxisDerivative f

include hU hf hEven in
/-- Actual within-derivative on the full original half-window,
including the collapsed boundary. A genuine convex open local tube is
constructed inside the given open parameter domain. Its derivative
limits come from the actual interior formula, not a supplied boundary
jet or an unproved ambient extension. -/
theorem evenAxisSquareDescend_hasFDerivWithinAt (hr : 0<r) (z : X × ℝ) (hz : z∈D) :
    HasFDerivWithinAt g (B z) D z := by
  by_cases hpos : 0<z.2
  · exact (evenAxisSquareDescend_hasFDerivAt_interior f U hU r hf hEven hr z
      ⟨hz.1,⟨hpos,hz.2.2⟩⟩).hasFDerivWithinAt
  · have hz0 : z.2=0 := le_antisymm (le_of_not_gt hpos) hz.2.1
    obtain ⟨a,ha,hUball⟩ := Metric.isOpen_iff.mp hU z.1 hz.1
    let b : ℝ := r^2/2
    have hb : 0<b := by dsimp [b];positivity
    have hb' : b<r^2 := by dsimp [b];nlinarith [sq_pos_of_pos hr]
    have ha' : 0<a/2 := by linarith
    let S : Set (X × ℝ) := Metric.ball z.1 (a/2)×ˢIoo 0 b
    have hclosure : closure S=closure (Metric.ball z.1 (a/2))×ˢIcc 0 b := by
      rw [show S=Metric.ball z.1 (a/2)×ˢIoo 0 b from rfl,closure_prod_eq,closure_Ioo hb.ne]
    have hBall : closure (Metric.ball z.1 (a/2))⊆U :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
        ((closedBall_subset_ball (by linarith)).trans hUball)
    have hC : closure S⊆D := by
      rw [hclosure]
      intro y hy
      exact ⟨hBall hy.1,⟨hy.2.1,hy.2.2.trans_lt hb'⟩⟩
    have hSO : S⊆O := by
      intro y hy
      exact ⟨hBall (subset_closure hy.1),⟨hy.2.1,hy.2.2.trans hb'⟩⟩
    have hd (y : X × ℝ) (hy : y∈S) : HasFDerivAt g (B y) y :=
      evenAxisSquareDescend_hasFDerivAt_interior f U hU r hf hEven hr y (hSO hy)
    have hDo : DifferentiableOn ℝ g S := fun y hy↦(hd y hy).differentiableAt.differentiableWithinAt
    have hc := evenAxisSquareDescend_continuousOn f U r hf hr
    have hCwithin : ∀y∈closure S, ContinuousWithinAt g S y := fun y hy↦
      (hc y (hC hy)).mono (subset_closure.trans hC)
    have hFine : (fun y : X×ℝ↦fderiv ℝ g y)=ᶠ[𝓝[S] z] B := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hd y hy).fderiv
    have hBC : Tendsto B (𝓝[S] z) (𝓝 (B z)) :=
      ((evaluatedSquaredAxisDerivative_continuousOn f U hU r hf hr) z hz).mono (subset_closure.trans hC)
    have hB : Tendsto (fun y : X×ℝ↦fderiv ℝ g y) (𝓝[S] z) (𝓝 (B z)) :=
      hBC.congr' hFine.symm
    have hV := hasFDerivWithinAt_closure_of_tendsto_fderiv hDo
      ((convex_ball _ _).prod (convex_Ioo _ _)) (isOpen_ball.prod isOpen_Ioo) hCwithin hB
    apply hV.mono_of_mem_nhdsWithin
    let J := Metric.ball z.1 (a/2)×ˢIio b
    have hj : J∈𝓝 z :=
      (isOpen_ball.prod isOpen_Iio).mem_nhds ⟨mem_ball_self ha',mem_Iio.mpr (hz0 ▸ hb)⟩
    refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hj) self_mem_nhdsWithin) ?_
    rw [hclosure]
    intro y hy
    exact ⟨subset_closure hy.1.1,⟨hy.2.2.1,hy.1.2.le⟩⟩
end CannasHarness.Chapter28SquaredRadiusBoundaryDerivative
