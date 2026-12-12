import CannasHarness.Chapter24ConnectedPlaneNoetherCounterexample
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24PlaneRaw
open Ch24NoetherPlane Ch24NoetherCounterexample
local notation "τ" => Ch24NoetherCounterexample.flip

theorem actual_positive_connected : Module.finrank ℝ Plane = 2 ∧ ConnectedSpace Plane :=
  ⟨plane_dimension,plane_connected⟩
theorem actual_area : planeArea ![((1,0) : Plane),((0,1) : Plane)] = 1 := by
  rw [planeArea_pair]
  norm_num
theorem actual_form : Form.IsSymplectic planeSymplectic.form := planeSymplectic.isSymplectic
theorem actual_smooth_action : ContMDiff (𝓘(ℝ,ZeroModel).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,Plane) ∞
    (fun z : Two × Plane => signedAction.action z.1 z.2) := signedAction.smooth
theorem actual_preserves : signedAction.IsSymplectic planeSymplectic := signedAction_symplectic
theorem actual_moment : IsMomentMap signedAction planeSymplectic
    (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) := plane_actual_zero_moment
theorem actual_smooth_observable : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ planeObservable := planeObservable_smooth
theorem actual_noninvariance : ¬ signedAction.IsIntegralOfMotion planeObservable :=
  planeObservable_not_invariant
theorem actual_conservation_all_curves : MomentMapConserved planeSymplectic
    (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) planeObservable := plane_actual_conservation
theorem actual_nonzero_field (p : Plane) :
    (show Plane from hamiltonianVector planeSymplectic planeObservable p) = (0,-1) :=
  plane_actual_hamiltonian_vector p
theorem actual_global_nonconstant_dynamics (p : Plane) :
    IsMIntegralCurve (I := 𝓘(ℝ,Plane)) (fun t : ℝ => (p.1,p.2-t))
      (hamiltonianVector planeSymplectic planeObservable) := plane_actual_global_trajectory p
theorem actual_literal_false : ¬ noetherPrintedStatement signedAction planeSymplectic
    (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) planeObservable :=
  literalNoether24_1_connected_plane_refuted

#print axioms actual_positive_connected
#print axioms actual_area
#print axioms actual_form
#print axioms actual_smooth_action
#print axioms actual_preserves
#print axioms actual_moment
#print axioms actual_smooth_observable
#print axioms actual_noninvariance
#print axioms actual_conservation_all_curves
#print axioms actual_nonzero_field
#print axioms actual_global_nonconstant_dynamics
#print axioms actual_literal_false
end CannasHarness.Smooth.Ch24PlaneRaw
