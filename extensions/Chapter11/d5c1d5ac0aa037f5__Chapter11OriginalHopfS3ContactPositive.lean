import CannasHarness.Chapter11OriginalHopfS3RadialTangents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Literal normalized Cannas §11.3 p. 66, physical p. 74 b001:
the standard real-coordinate contact form and actual Hopf field.
The uniform lower bound and sharp Euclidean radius are explicit
quantitative additions to the printed positivity claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open scoped BigOperators InnerProductSpace
namespace CannasHarness.Smooth.Ch11OriginalHopfPositive

def originalRotation (p : Ambient) : Ambient := !₂[-p 1,p 0,-p 3,p 2]

def originalContactValue (p : ActualUnitSphere) (v : Ambient) : ℝ :=
  (p.1 0 * v 1 - p.1 1 * v 0 + (p.1 2 * v 3 - p.1 3 * v 2)) / 2

def originalHopfField (p : ActualUnitSphere) : Ambient := (2 : ℝ) • originalRotation p.1

theorem original_rotation_inner_formula (p v : Ambient) :
    ⟪originalRotation p,v⟫_ℝ = p 0 * v 1 - p 1 * v 0 + (p 2 * v 3 - p 3 * v 2) := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_four, originalRotation]
  change (-p 1) * v 0 + p 0 * v 1 + (-p 3) * v 2 + p 2 * v 3 = _
  ring

theorem original_contact_value_is_half_real_pairing (p : ActualUnitSphere) (v : Ambient) :
    originalContactValue p v = ⟪originalRotation p.1,v⟫_ℝ / 2 :=
  congrArg (fun r : ℝ => r / 2) (original_rotation_inner_formula p.1 v).symm

theorem original_rotation_preserves_euclidean_norm (p : Ambient) :
    ‖originalRotation p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_four, originalRotation]
  change (-p 1)^2 + (p 0)^2 + (-p 3)^2 + (p 2)^2 = _
  ring

theorem original_hopf_field_is_actual_sphere_tangent (p : ActualUnitSphere) :
    IsActualSphereTangent p (originalHopfField p) := by
  rw [actual_sphere_tangent_iff_orthogonal, originalHopfField, real_inner_smul_right,
    real_inner_comm (originalRotation p.1) p.1, original_rotation_inner_formula]
  ring

theorem original_hopf_field_is_continuous : Continuous originalHopfField := by
  have hrot : Continuous originalRotation := by
    change Continuous ((EuclideanSpace.equiv (Fin 4) ℝ).symm ∘
      fun p : Ambient => ![-p 1,p 0,-p 3,p 2])
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
  exact continuous_const.smul (hrot.comp continuous_subtype_val)

theorem original_hopf_contact_value_is_one (p : ActualUnitSphere) :
    originalContactValue p (originalHopfField p) = 1 := by
  rw [original_contact_value_is_half_real_pairing, originalHopfField, real_inner_smul_right,
    real_inner_self_eq_norm_sq, original_rotation_preserves_euclidean_norm, actual_unit_sphere_norm]
  norm_num

theorem original_hopf_true_ambient_norm_is_two (p : ActualUnitSphere) :
    ‖originalHopfField p‖ = 2 := by
  rw [originalHopfField, norm_smul, original_rotation_preserves_euclidean_norm, actual_unit_sphere_norm]
  norm_num

theorem original_hopf_uniform_positive_margin (p : ActualUnitSphere) (v : Ambient)
    {δ : ℝ} (hδ : ‖v - originalHopfField p‖ ≤ δ) :
    1 - δ/2 ≤ originalContactValue p v := by
  have hnorm : ‖originalRotation p.1‖ = 1 :=
    (original_rotation_preserves_euclidean_norm p.1).trans (actual_unit_sphere_norm p)
  have hB := abs_real_inner_le_norm (originalRotation p.1) (v - originalHopfField p)
  rw [hnorm, one_mul, inner_sub_right] at hB
  have hLow := (abs_le.mp (hB.trans hδ)).1
  have h0 := original_hopf_contact_value_is_one p
  rw [original_contact_value_is_half_real_pairing] at h0 ⊢
  linarith only [hLow,h0]

theorem original_hopf_radius_two_sharp (p : ActualUnitSphere) :
    IsActualSphereTangent p (0 : Ambient) ∧
      ‖(0 : Ambient) - originalHopfField p‖ = 2 ∧ originalContactValue p 0 = 0 := by
  exact ⟨(actual_sphere_tangent_iff_orthogonal p 0).2 (by simp),
    by simpa only [zero_sub,norm_neg] using original_hopf_true_ambient_norm_is_two p,
    by simp [original_contact_value_is_half_real_pairing]⟩

#print axioms original_contact_value_is_half_real_pairing
#print axioms original_hopf_field_is_actual_sphere_tangent
#print axioms original_hopf_field_is_continuous
#print axioms original_hopf_contact_value_is_one
#print axioms original_hopf_uniform_positive_margin
#print axioms original_hopf_radius_two_sharp
end CannasHarness.Smooth.Ch11OriginalHopfPositive
