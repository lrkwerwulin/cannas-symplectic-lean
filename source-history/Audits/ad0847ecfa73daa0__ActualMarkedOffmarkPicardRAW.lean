import CannasHarness.Chapter30MarkedActualOffmarkPicard

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 320000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

local notation "I" => (Icc (0 : ℝ) 1)

private def flatForce (_ : ℝ × ℝ) : ℝ := 1/8

private theorem force_window : MarkedPicardBallWindow flatForce univ 0 1 := by
  refine ⟨by norm_num,subset_univ _,continuousOn_const,?_,?_⟩
  · intro _ _ _ _
    norm_num [flatForce,Real.norm_eq_abs]
  · intro _ _ a _ b _
    simp only [flatForce,sub_self,norm_zero]
    positivity

private theorem force_init : (1/4:ℝ) ∈ Metric.closedBall 0 (1/2) := by
  norm_num [Metric.mem_closedBall,Real.dist_eq]

-- Numerical nonzero initial point: the proof really starts at zero mesh index.
example : markedPicardLimit flatForce (1/4) 0 = 1/4 :=
  (force_window.limit_solves_unit force_init).1

-- A literal finite tail from iterate 2 to 5 using the exact 1/4 contraction.
example :
    ‖markedPicardSteps flatForce (1/4) 5 (3/4)-markedPicardSteps flatForce (1/4) 2 (3/4)‖ ≤
      21/1024 := by
  have h := force_window.steps_finite_geometric_tail force_init 2 3
    (show (3/4:ℝ) ∈ I by norm_num)
  change ‖markedPicardSteps flatForce (1/4) 5 (3/4)-markedPicardSteps flatForce (1/4) 2 (3/4)‖
    ≤ (1:ℝ)/3*(1/4)^2*(1-(1/4)^3) at h
  norm_num at h
  exact h

example :
    HasDerivWithinAt (markedPicardLimit flatForce (1/4)) (1/8) I 1 :=
  (force_window.limit_solves_unit force_init).2.2 1 (by norm_num)

-- A true nonconstant solved curve: the selected limit reaches 3/8, not its start.
example : markedPicardLimit flatForce (1/4) 1 = 3/8 := by
  have h := force_window.limit_solves_unit force_init
  let f : ℝ → ℝ := fun _ => 1/8
  have hf : ContinuousOn f I := continuousOn_const
  have hD (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (markedPicardLimit flatForce (1/4)) (f t) I t := h.2.2 t ht
  have hLin (t : ℝ) (_ : t ∈ I) : HasDerivWithinAt (fun u : ℝ => u*(1/8)) (f t) I t := by
    have hd := (hasDerivAt_id t).mul_const (1/8:ℝ)
    have hn : (1:ℝ)*(1/8) = f t := by simp [f]
    exact (hd.congr_deriv hn).hasDerivWithinAt
  have h0 : (0:ℝ) ∈ I := by norm_num
  have h1 : (1:ℝ) ∈ I := by norm_num
  have hJ := marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
    hf hD h0 h1
  have hJ' := marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
    hf hLin h0 h1
  linarith only [hJ,hJ',h.1]

private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev T := (Unit →* ℝ ≃L[ℝ] ℝ)
private def unitR : T := 1
private theorem unitR_cont : Continuous (fun q : Unit × ℝ => unitR q.1 q.2) :=
  continuous_snd

-- Arbitrary actual data, with a genuine nonzero normal initial witness
-- chosen from the resulting open original entry. No candidate curve is given.
example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData unitR unitR O B δ α) {x : ℝ}
    (hx : (x,(0:ℝ)) ∈ O) :
    ∃ p : P, p.2 ≠ 0 ∧
      markedPicardLimit (markedRelativeMoserVector B δ α) p 0 = p ∧
      markedUnitCurveSolves (markedRelativeMoserVector B δ α)
        (markedPicardLimit (markedRelativeMoserVector B δ α) p) := by
  have hFix (g : Unit) : unitR g x = x := rfl
  obtain ⟨r,_,_,hOpen,hCenter,hSol⟩ :=
    exists_actual_marked_open_entry_picard_solutions unitR unitR unitR_cont unitR_cont h hx hFix
  obtain ⟨ε,hε,hSmall⟩ := Metric.isOpen_iff.1 hOpen (x,(0:ℝ)) hCenter
  let p : P := (x,ε/2)
  have hp : p ∈ Metric.ball (x,(0:ℝ)) ε := by
    rw [Metric.mem_ball]
    change dist (x,ε/2) (x,(0:ℝ)) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h := hSol p (hSmall hp)
  exact ⟨p,(half_pos hε).ne',h.1,h.2.2.2.2⟩

#print axioms MarkedPicardBallWindow.update_displacement
#print axioms MarkedPicardBallWindow.update_closed_margin
#print axioms MarkedPicardBallWindow.update_self_map
#print axioms MarkedPicardBallWindow.update_quarter_bound
#print axioms MarkedPicardBallWindow.steps_adjacent
#print axioms MarkedPicardBallWindow.steps_finite_geometric_tail
#print axioms MarkedPicardBallWindow.steps_uniform_cauchy
#print axioms MarkedPicardBallWindow.steps_uniform_limit
#print axioms MarkedPicardBallWindow.limit_quantitative
#print axioms MarkedPicardBallWindow.limit_integral_fixed_point
#print axioms MarkedPicardBallWindow.limit_solves_unit
#print axioms exists_actual_marked_picard_ball
#print axioms actual_marked_picard_invariant_margin
#print axioms exists_actual_marked_open_entry_picard_solutions
end Cannas.ActualCoisotropicAffine
