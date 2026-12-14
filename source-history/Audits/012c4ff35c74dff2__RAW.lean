import CannasHarness.Chapter22ActualSO3RadialQuotient

/-! Independent statements in the actual matrix model of SO(3). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Matrix Set Topology CannasHarness.Smooth.Ch22SphereOrbits
open scoped Matrix
namespace RawCannasSO3Sphere
local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "G" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem original_so3_orbit (x : R3) :
    Set.range (fun g : G => WithLp.toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp)) =
      Metric.sphere (0 : R3) ‖x‖ := by
  ext y
  simpa only [Set.mem_range,Metric.mem_sphere,dist_zero_right,rotate] using exists_rotation_iff_equal_norm x y

theorem original_so3_transitive_antipodal (x : R3) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * A = 1 ∧ A.det = 1 ∧ A *ᵥ x.ofLp = (-x).ofLp := by
  obtain ⟨g,h⟩ := (exists_rotation_iff_equal_norm x (-x)).mpr (norm_neg x)
  obtain ⟨ho,hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.property
  refine ⟨g.val,(mem_orthogonalGroup_iff' (Fin 3) ℝ).mp ho,hd,?_⟩
  exact congrArg WithLp.ofLp h

theorem original_so3_quotient_radius :
    ∃ h : Quotient (MulAction.orbitRel G R3) ≃ₜ ↥(Set.Ici (0:ℝ)),
      ∀ x : R3, (h (Quotient.mk (MulAction.orbitRel G R3) x)).val = ‖x‖ :=
  ⟨orbitsHomeomorphRadii,orbitsHomeomorphRadii_on_vector⟩

#print axioms original_so3_orbit
#print axioms original_so3_transitive_antipodal
#print axioms original_so3_quotient_radius
end RawCannasSO3Sphere
