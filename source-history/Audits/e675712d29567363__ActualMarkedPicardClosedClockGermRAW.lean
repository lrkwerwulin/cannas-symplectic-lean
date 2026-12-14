import CannasHarness.Chapter30MarkedActualPicardClosedClockJet

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 370000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

local notation "I" => (Icc (0 : ℝ) 1)

private def risingForce (z : ℝ × ℝ) : ℝ := z.2/8

private theorem rising_window : MarkedPicardBallWindow risingForce univ 0 1 := by
  refine ⟨by norm_num,subset_univ _,(continuous_snd.div_const 8).continuousOn,?_,?_⟩
  · intro a _ t ht
    change ‖t/8‖ ≤ (1:ℝ)/4
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht.1 (by norm_num))]
    linarith only [ht.2]
  · intro t _ a _ b _
    simp only [risingForce,sub_self,norm_zero]
    positivity

private theorem init_pos : (1/4:ℝ) ∈ Metric.closedBall 0 (1/2) := by
  norm_num [Metric.mem_closedBall,Real.dist_eq]
private theorem init_neg : (-(1/4):ℝ) ∈ Metric.closedBall 0 (1/2) := by
  norm_num [Metric.mem_closedBall,Real.dist_eq]
private theorem init_open : (1/4:ℝ) ∈ Metric.ball 0 (1/2) := by
  norm_num [Metric.mem_ball,Real.dist_eq]

-- The initial and clock contributions are both nonzero.
example :
    ‖markedPicardLimit risingForce (1/4) (3/4)-markedPicardLimit risingForce (-(1/4)) (1/4)‖
      ≤ 19/24 := by
  have h := rising_window.limit_joint_two_estimates init_pos init_neg
    (show (1/4:ℝ) ∈ I by norm_num) (show (3/4:ℝ) ∈ I by norm_num)
  norm_num [Real.norm_eq_abs] at h ⊢
  exact h

-- A different actual primitive is identified by genuine uniqueness,
-- without supplying a stay-in-ball certificate for that primitive.
example : markedPicardLimit risingForce (1/4) (1/2) = 17/64 := by
  let ζ : ℝ → ℝ := fun u => 1/4+u^2/16
  have hSol : markedUnitCurveSolves risingForce ζ := by
    intro t _
    have hD := (((hasDerivAt_id t).fun_pow 2).div_const (16:ℝ)).const_add (1/4:ℝ)
    change HasDerivWithinAt ζ (t/8) I t
    exact (hD.congr_deriv (by simp; ring)).hasDerivWithinAt
  have h0 : ζ 0 = 1/4 := by norm_num [ζ]
  have hu := rising_window.limit_unique_actual init_open hSol h0 (show (1/2:ℝ) ∈ I by norm_num)
  change markedPicardLimit risingForce (1/4) (1/2) = 1/4+(1/2:ℝ)^2/16 at hu
  norm_num at hu
  exact hu

-- The original nontrivial order-two phases, not a trivial-action fixture.
private abbrev G := Equiv.Perm (Fin 2)
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩
private def signR : G →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem signR_cont : Continuous (fun q : G × ℝ => signR q.1 q.2) :=
  continuous_prod_of_discrete_left.mpr (fun g => (signR g).continuous)

private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
local notation "RR" => (splitLinearRepresentation signR signR)

private theorem flip_phase (z : P) : RR (Equiv.swap (0:Fin 2) 1) z = -z := by
  have h (u : ℝ) : signR (Equiv.swap (0:Fin 2) 1) u = -u := by
    change ((↑(Equiv.Perm.sign (Equiv.swap (0:Fin 2) 1)) : ℤ) : ℝ)*u = -u
    rw [Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
    simp
  rw [splitLinearRepresentation_apply,h,h]
  rfl

private theorem signed_germ {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData signR signR O B δ α) (h0 : (0:P) ∈ O) :
    ∃ r : ℝ, MarkedSelectedClosedClockGerm RR (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) 0 r :=
  exists_actual_marked_picard_closed_clock_germ signR signR signR_cont signR_cont h h0
    (fun g => (signR g).map_zero)

-- The true half-clock phase, joint continuity, and a genuine open initial set.
example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData signR signR O B δ α) (h0 : (0:P) ∈ O) :
    let F := markedRelativeMoserVector B δ α
    ∃ (S : Set P), IsOpen S ∧ (0:P) ∈ S ∧
      ContinuousOn (fun z : P × ℝ => markedPicardLimit F z.1 z.2) (S ×ˢ I) ∧
      ∀ p ∈ S, markedPicardLimit F (-p) (1/2) = -markedPicardLimit F p (1/2) := by
  obtain ⟨r,H⟩ := signed_germ h h0
  refine ⟨markedInvariantCurveEntry RR 0 r,H.entryOpen,H.centerEntry,H.jointContinuous,?_⟩
  intro p hp
  have hh := H.phaseEquivariant p hp (Equiv.swap (0:Fin 2) 1) (1/2) (by norm_num)
  simpa only [flip_phase] using hh

-- The last clock has an unrestricted spatial derivative, the first
-- clock has relative time derivative with no spatial constraint,
-- and the interior clock has an unrestricted joint derivative.
example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData signR signR O B δ α) (h0 : (0:P) ∈ O) :
    let F := markedRelativeMoserVector B δ α
    let Γ := fun z : P × ℝ => markedPicardLimit F z.1 z.2
    HasFDerivAt (fun p => markedPicardLimit F p 1) (ContinuousLinearMap.id ℝ P) 0 ∧
    HasFDerivWithinAt Γ (ContinuousLinearMap.fst ℝ P ℝ) ((univ : Set P) ×ˢ I) (0,0) ∧
    HasFDerivAt Γ (ContinuousLinearMap.fst ℝ P ℝ) (0,1/2) := by
  obtain ⟨_,H⟩ := signed_germ h h0
  exact ⟨H.markedJet.fixedClock 1 (by norm_num),
    H.markedJet.timeRelative 0 (by norm_num),H.markedJet.interiorClock (1/2) (by norm_num)⟩

#print axioms MarkedPicardBallWindow.limit_time_speed
#print axioms MarkedPicardBallWindow.limit_comparison
#print axioms MarkedPicardBallWindow.limit_initial_comparison
#print axioms MarkedPicardBallWindow.actual_candidate_stays
#print axioms MarkedPicardBallWindow.limit_unique_actual
#print axioms MarkedPicardBallWindow.limit_joint_two_estimates
#print axioms MarkedPicardBallWindow.limit_joint_lipschitz
#print axioms actual_marked_picard_phase_equivariant
#print axioms actual_marked_picard_selected_marked_jet
#print axioms exists_actual_marked_picard_closed_clock_germ
end Cannas.ActualCoisotropicAffine
