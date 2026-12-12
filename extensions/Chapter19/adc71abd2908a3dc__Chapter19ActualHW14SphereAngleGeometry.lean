import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Spherical angle, its triangle inequality, and the exact equality geometry
of a shorter arc. All are proved from the real ambient inner product. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000
noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace CannasHarness.Smooth.Ch19HW14

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sphereAngle (p q : E) : ℝ := Real.arccos ⟪p,q⟫_ℝ

theorem sphereAngle_nonneg (p q : E) : 0 ≤ sphereAngle p q := Real.arccos_nonneg _

theorem sphereAngle_le_pi (p q : E) : sphereAngle p q ≤ Real.pi := Real.arccos_le_pi _

theorem sphereAngle_self {p : E} (hp : ‖p‖ = 1) : sphereAngle p p = 0 := by
  simp [sphereAngle,hp]

theorem sphereAngle_cos {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    Real.cos (sphereAngle p q) = ⟪p,q⟫_ℝ :=
  Real.cos_arccos (neg_one_le_real_inner_of_norm_eq_one hp hq) (real_inner_le_one_of_norm_eq_one hp hq)

theorem sphereAngle_symm (p q : E) : sphereAngle p q = sphereAngle q p := by
  simp only [sphereAngle,real_inner_comm p q]

theorem sphereAngle_pos_iff_ne {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    0 < sphereAngle p q ↔ p ≠ q := Real.arccos_pos.trans (inner_lt_one_iff_real_of_norm_eq_one hp hq)

theorem sphereAngle_lt_pi_iff_ne_neg {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    sphereAngle p q < Real.pi ↔ p ≠ -q := by
  rw [sphereAngle,Real.arccos_lt_pi,
    lt_iff_le_and_ne, and_iff_right (neg_one_le_real_inner_of_norm_eq_one hp hq),ne_comm]
  exact not_congr (inner_eq_neg_one_iff_of_norm_eq_one hp hq)

/-- Actual orthogonal projection of the second vector away from the first. -/
def sphereTransverse (p q : E) : E := q - ⟪p,q⟫_ℝ • p

theorem sphereTransverse_orthogonal {p : E} (hp : ‖p‖ = 1) (q : E) :
    ⟪p,sphereTransverse p q⟫_ℝ = 0 := by
  simp [sphereTransverse,inner_sub_right,real_inner_smul_right,hp]

theorem sphereTransverse_norm_sq {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖sphereTransverse p q‖ ^ 2 = 1 - ⟪p,q⟫_ℝ ^ 2 := by
  rw [sphereTransverse,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hp,hq,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm q p]
  ring

theorem sphereTransverse_norm {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖sphereTransverse p q‖ = Real.sin (sphereAngle p q) := by
  rw [sphereAngle,Real.sin_arccos,← sphereTransverse_norm_sq hp hq,Real.sqrt_sq (norm_nonneg _)]

theorem sphereTransverse_add_normal {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    sphereTransverse p q + Real.cos (sphereAngle p q) • p = q := by
  rw [sphereAngle_cos hp hq,sphereTransverse,sub_add_cancel]

theorem sphereTransverse_inner {p q r : E} (hp : ‖p‖ = 1) :
    ⟪sphereTransverse p q,sphereTransverse p r⟫_ℝ =
      ⟪q,r⟫_ℝ - ⟪p,q⟫_ℝ * ⟪p,r⟫_ℝ := by
  simp only [sphereTransverse,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm q p,real_inner_self_eq_norm_sq,hp]
  ring

/-- Comparing two bearings from a common unit base never uses an angle derivative. -/
theorem sphereAngle_inner_le_cos_difference {p q r : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    ⟪q,r⟫_ℝ ≤ Real.cos (sphereAngle p r - sphereAngle p q) := by
  have h := real_inner_le_norm (sphereTransverse p q) (sphereTransverse p r)
  rw [sphereTransverse_inner hp,sphereTransverse_norm hp hq,sphereTransverse_norm hp hr] at h
  rw [Real.cos_sub,sphereAngle_cos hp hq,sphereAngle_cos hp hr]
  linarith [mul_comm (Real.sin (sphereAngle p r)) (Real.sin (sphereAngle p q)),
    mul_comm ⟪p,r⟫_ℝ ⟪p,q⟫_ℝ]

theorem sphereAngle_triangle {p q r : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    sphereAngle p r ≤ sphereAngle p q + sphereAngle q r := by
  by_cases h : sphereAngle p r ≤ sphereAngle p q
  · linarith [sphereAngle_nonneg q r]
  · have h0 : 0 ≤ sphereAngle p r - sphereAngle p q := by linarith
    have hpi : sphereAngle p r - sphereAngle p q ≤ Real.pi := by
      linarith [sphereAngle_nonneg p q,sphereAngle_le_pi p r]
    have hc := Real.arccos_le_arccos (sphereAngle_inner_le_cos_difference hp hq hr)
    rw [Real.arccos_cos h0 hpi] at hc
    exact (sub_le_iff_le_add').mp hc

/-- Unit direction in the genuine plane of two noncollinear sphere points. -/
def sphereArcDirection (p q : E) : E := (Real.sin (sphereAngle p q))⁻¹ • sphereTransverse p q

theorem sphereArcDirection_norm {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h0 : 0 < sphereAngle p q) (hπ : sphereAngle p q < Real.pi) :
    ‖sphereArcDirection p q‖ = 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [sphereArcDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),
    sphereTransverse_norm hp hq,inv_mul_cancel₀ hs.ne']

theorem sphereArcDirection_orthogonal {p : E} (hp : ‖p‖ = 1) (q : E) :
    ⟪p,sphereArcDirection p q⟫_ℝ = 0 := by
  rw [sphereArcDirection,real_inner_smul_right,sphereTransverse_orthogonal hp,mul_zero]

theorem sphereArcDirection_sine_smul {p q : E}
    (h0 : 0 < sphereAngle p q) (hπ : sphereAngle p q < Real.pi) :
    Real.sin (sphereAngle p q) • sphereArcDirection p q = sphereTransverse p q := by
  rw [sphereArcDirection,smul_smul,mul_inv_cancel₀ (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne',one_smul]

/-- Equality in the spherical triangle inequality below pi: the intermediate
point is a positive-angle point of the actual shorter circle arc. -/
theorem sphereAngle_equality_shorter_arc_aux {p q r : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (h0 : 0 < sphereAngle p r) (h1 : sphereAngle p r < sphereAngle p q)
    (hπ : sphereAngle p q < Real.pi)
    (hE : sphereAngle p q = sphereAngle p r + sphereAngle r q) :
    r = Real.cos (sphereAngle p r) • p +
      Real.sin (sphereAngle p r) • sphereArcDirection p q := by
  have hq0 : 0 < sphereAngle p q := h0.trans h1
  have hrπ : sphereAngle p r < Real.pi := h1.trans hπ
  have h := sphereTransverse_inner (q := r) (r := q) hp
  rw [← sphereAngle_cos hr hq,← sphereAngle_cos hp hr,← sphereAngle_cos hp hq,
    show sphereAngle r q = sphereAngle p q - sphereAngle p r by linarith,
    Real.cos_sub] at h
  have he : ⟪sphereTransverse p r,sphereTransverse p q⟫_ℝ =
      ‖sphereTransverse p r‖ * ‖sphereTransverse p q‖ := by
    rw [sphereTransverse_norm hp hr,sphereTransverse_norm hp hq,h]
    ring
  have hs := inner_eq_norm_mul_iff_real.mp he
  rw [sphereTransverse_norm hp hr,sphereTransverse_norm hp hq] at hs
  have hscaled := congrArg (fun v : E => (Real.sin (sphereAngle p q))⁻¹ • v) hs
  have hT : sphereTransverse p r =
      Real.sin (sphereAngle p r) • sphereArcDirection p q := by
    simp only [smul_smul,inv_mul_cancel₀ (Real.sin_pos_of_pos_of_lt_pi hq0 hπ).ne',
      one_smul] at hscaled
    rw [sphereArcDirection,smul_smul,mul_comm]
    exact hscaled
  rw [← hT,add_comm,sphereTransverse_add_normal hp hr]

#print axioms sphereAngle_lt_pi_iff_ne_neg
#print axioms sphereTransverse_norm
#print axioms sphereAngle_triangle
#print axioms sphereArcDirection_norm
#print axioms sphereAngle_equality_shorter_arc_aux
end CannasHarness.Smooth.Ch19HW14
