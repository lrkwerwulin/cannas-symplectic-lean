import CannasHarness.Chapter30MarkedActualSignedTimeOneGerm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 370000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

local notation "I" => (Icc (0 : ℝ) 1)

private def fallingForce (z : ℝ × ℝ) : ℝ := (1-z.2)/8

private theorem falling_window : MarkedPicardBallWindow fallingForce univ 0 1 := by
  refine ⟨by norm_num,subset_univ _,((continuous_const.sub continuous_snd).div_const 8).continuousOn,?_,?_⟩
  · intro _ _ t ht
    change ‖(1-t)/8‖ ≤ (1:ℝ)/4
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.2 ht.2) (by norm_num))]
    linarith only [ht.1]
  · intro _ _ _ _ _ _
    simp only [fallingForce,sub_self,norm_zero]
    positivity

private def S : Set ℝ := Metric.ball 0 (1/2)
private def efall : OpenPartialHomeomorph ℝ ℝ :=
  markedPicardEndpointHomeomorph falling_window (S := S) Metric.isOpen_ball Subset.rfl

private theorem falling_forward_value {p : ℝ} (hp : p ∈ S) :
    markedPicardTimeOne fallingForce p = p+1/16 := by
  let ζ : ℝ → ℝ := fun t => p+t/8-t^2/16
  have hSol : markedUnitCurveSolves fallingForce ζ := by
    intro t _
    have hU := ((hasDerivAt_id t).div_const (8:ℝ)).const_add p
    have hV := ((hasDerivAt_id t).fun_pow 2).div_const (16:ℝ)
    have h := hU.sub hV
    change HasDerivWithinAt ζ ((1-t)/8) I t
    exact (h.congr_deriv (by simp; ring)).hasDerivWithinAt
  have h0 : ζ 0 = p := by norm_num [ζ]
  have hp' : p ∈ Metric.ball (0:ℝ) ((1:ℝ)/2) := hp
  have hh := falling_window.limit_unique_actual hp' hSol h0 (show (1:ℝ) ∈ I by norm_num)
  change markedPicardTimeOne fallingForce p = p+1/8-(1:ℝ)^2/16 at hh
  calc
    _ = p+1/8-(1:ℝ)^2/16 := hh
    _ = _ := by ring

-- The actual reflected velocity changes sign AND clock argument.
example : markedReverseClockField fallingForce (5/16,3/4) = -(3/32) := by
  norm_num [markedReverseClockField,fallingForce]

-- Native nonautonomous original/reversed endpoint calibration.
example :
    (1/4:ℝ) ∈ efall.source ∧ (5/16:ℝ) ∈ efall.target ∧
      efall (1/4) = 5/16 ∧ efall.symm (5/16) = 1/4 := by
  have hp : (1/4:ℝ) ∈ S := by norm_num [S,Metric.mem_ball,Real.dist_eq]
  have hh := falling_forward_value hp
  have hF : efall (1/4) = 5/16 := by
    change markedPicardTimeOne fallingForce (1/4) = 5/16
    norm_num at hh ⊢
    exact hh
  have hc : (1/4:ℝ) ∈ efall.source := by
    refine ⟨hp,?_⟩
    change efall (1/4) ∈ S
    rw [hF]
    norm_num [S,Metric.mem_ball,Real.dist_eq]
  have hT := efall.map_source hc
  have hI := efall.left_inv hc
  rw [hF] at hT hI
  exact ⟨hc,hT,hF,hI⟩

-- The matching domain is genuinely smaller than the Picard start
-- set when a real forward endpoint leaves that start set.
example : (15/32:ℝ) ∈ S ∧ (15/32:ℝ) ∉ efall.source := by
  have hp : (15/32:ℝ) ∈ S := by norm_num [S,Metric.mem_ball,Real.dist_eq]
  refine ⟨hp,fun H => ?_⟩
  have hBad : markedPicardTimeOne fallingForce (15/32) ∈ S := H.2
  rw [falling_forward_value hp] at hBad
  norm_num [S,Metric.mem_ball,Real.dist_eq] at hBad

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

-- Actual reversed pencil formula and nonidentity phase on the true inverse.
example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData signR signR O B δ α) (h0 : (0:P) ∈ O) :
    ∃ e : OpenPartialHomeomorph P P, (0:P) ∈ e.source ∧ (0:P) ∈ e.target ∧
      (e.symm : P → P) = markedPicardTimeOne
        (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)) ∧
      ∀ q ∈ e.target, -q ∈ e.target ∧ e.symm (-q) = -e.symm q := by
  obtain ⟨_,_,_,_,e,H⟩ := exists_actual_marked_signed_time_one_homeomorph signR signR signR_cont signR_cont
    h h0 (fun g => (signR g).map_zero)
  refine ⟨e,H.centerSource,H.centerTarget,H.reverse_eq,?_⟩
  intro q hq
  let g : G := Equiv.swap (0:Fin 2) 1
  have hT := (H.phase g).2.1 hq
  have hI := (H.phase g).2.2.2 q hq
  change RR (Equiv.swap (0:Fin 2) 1) q ∈ e.target at hT
  change e.symm (RR (Equiv.swap (0:Fin 2) 1) q) =
    RR (Equiv.swap (0:Fin 2) 1) (e.symm q) at hI
  exact ⟨by simpa only [flip_phase] using hT,by simpa only [flip_phase] using hI⟩

#print axioms MarkedPicardBallWindow.reverse_clock
#print axioms marked_reverse_clock_preserves_actual_buffer
#print axioms marked_reverse_clock_domain_eq_actual_pencil
#print axioms marked_actual_reverse_picard_ball
#print axioms marked_actual_reverse_picard_buffer
#print axioms MarkedPicardBallWindow.time_one_left_inverse
#print axioms MarkedPicardBallWindow.time_one_right_inverse
#print axioms MarkedPicardBallWindow.time_one_continuousOn
#print axioms markedPicardEndpointHomeomorph
#print axioms marked_picard_endpoint_homeomorph_phase
#print axioms marked_picard_endpoint_homeomorph_two_sided
#print axioms exists_actual_marked_signed_time_one_homeomorph
end Cannas.ActualCoisotropicAffine
