import CannasHarness.Chapter19ActualKeplerConicAxes

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped InnerProductSpace
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerAngularMomentum CannasHarness.Chapter19ActualKeplerRungeLenz

theorem raw_Ch19_actual_native_basis_of_exact_angular_momentum_plane {L u : Position}
    (hL : L ≠ 0) (huP : ⟪L,u⟫_ℝ=0) (hu : ‖u‖=1) :
    ∃ B : OrthonormalBasis (Fin 2) ℝ (orbitPlane L),
      ((B 0 : orbitPlane L) : Position)=u ∧
      ((B 1 : orbitPlane L) : Position)=‖L‖⁻¹ • angularMomentum L u := by
  have hP := (orbitPlane_membership L u).2 huP
  exact ⟨actualKeplerAxisBasis L u hL hP hu,actualKeplerAxisBasis_values hL hP hu⟩

theorem raw_Ch19_actual_axes_are_positive_for_original_normal {L u : Position}
    (huP : ⟪L,u⟫_ℝ=0) (hu : ‖u‖=1) :
    angularMomentum u (‖L‖⁻¹ • angularMomentum L u) = ‖L‖⁻¹ • L :=
  actualKeplerAxes_oriented ((orbitPlane_membership L u).2 huP) hu

theorem raw_Ch19_actual_Cartesian_reconstruction_and_norm {L u q : Position}
    (hL : L ≠ 0) (huP : ⟪L,u⟫_ℝ=0) (hu : ‖u‖=1) (hq : ⟪L,q⟫_ℝ=0) :
    let v := ‖L‖⁻¹ • angularMomentum L u
    q = ⟪u,q⟫_ℝ • u + ⟪v,q⟫_ℝ • v ∧ ‖q‖^2 = ⟪u,q⟫_ℝ^2 + ⟪v,q⟫_ℝ^2 := by
  have hP := (orbitPlane_membership L u).2 huP
  have hqP := (orbitPlane_membership L q).2 hq
  exact ⟨actualKeplerAxis_coordinates_reconstruct hL hP hu hqP,actualKeplerAxis_norm_square hL hP hu hqP⟩

#print axioms raw_Ch19_actual_native_basis_of_exact_angular_momentum_plane
#print axioms raw_Ch19_actual_axes_are_positive_for_original_normal
#print axioms raw_Ch19_actual_Cartesian_reconstruction_and_norm
