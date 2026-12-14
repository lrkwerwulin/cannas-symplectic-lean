import CannasHarness.Chapter13ActualSixSphereCurveTangent

/-!
# One actual rank-six model for both charts on the round S⁶

Take the norm-square tangent kernel at a fixed honest pole. The actual ambient linear
height and horizontal projection give an orthogonal decomposition. Nothing about a
sphere atlas, smooth inclusion, or intrinsic tangent spaces is supplied in this file.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Chapter13ActualSixSphere

/-- Fixed actual first Euclidean coordinate vector. -/
def actualS6NorthAmbient : E7 := WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0]

theorem actual_s6_north_inner :
    ⟪actualS6NorthAmbient,actualS6NorthAmbient⟫ = 1 := by
  rw [← actual_dot_seven_eq_inner]
  change (1 : ℝ) * 1 + (0*0 + (0*0 + (0*0 + (0*0 + (0*0 + 0*0))))) = 1
  norm_num

theorem actual_s6_north_norm : ‖actualS6NorthAmbient‖ = 1 := by
  have h := actual_s6_north_inner
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg actualS6NorthAmbient]

def actualS6North : ActualS6 :=
  ⟨actualS6NorthAmbient, by rw [Metric.mem_sphere, dist_zero_right, actual_s6_north_norm]⟩

/-- Both antipodal charts use the same, actual fixed six-dimensional tangent kernel. -/
abbrev ActualS6Model := actualS6EmbeddedTangent actualS6North

theorem actual_s6_chart_model_rank : Module.finrank ℝ ActualS6Model = 6 :=
  actual_six_sphere_tangent_rank actualS6North

def actualS6Height : E7 →L[ℝ] ℝ := innerSL ℝ actualS6NorthAmbient

theorem actual_s6_height_apply (x : E7) :
    actualS6Height x = ⟪actualS6NorthAmbient,x⟫ := rfl

theorem actual_s6_height_north : actualS6Height actualS6NorthAmbient = 1 :=
  actual_s6_north_inner

theorem actual_s6_height_model (v : ActualS6Model) : actualS6Height (v : E7) = 0 :=
  (actual_six_sphere_tangent_iff actualS6North (v : E7)).mp v.property

theorem actual_s6_model_inner (v : ActualS6Model) : ⟪actualS6NorthAmbient,(v : E7)⟫ = 0 :=
  actual_s6_height_model v

/-- The actual orthogonal projection onto the fixed model, as a continuous linear map. -/
def actualS6Horiz : E7 →L[ℝ] ActualS6Model :=
  (ContinuousLinearMap.id ℝ E7 - actualS6Height.smulRight actualS6NorthAmbient).codRestrict
    ActualS6Model (fun x => by
      apply (actual_six_sphere_tangent_iff actualS6North _).mpr
      change ⟪actualS6NorthAmbient,x - (actualS6Height x) • actualS6NorthAmbient⟫ = 0
      rw [inner_sub_right, real_inner_smul_right, actual_s6_north_inner,
        mul_one, ← actual_s6_height_apply, sub_self])

theorem actual_s6_horiz_apply (x : E7) :
    (actualS6Horiz x : E7) = x - (actualS6Height x) • actualS6NorthAmbient := rfl

theorem actual_s6_horiz_north : actualS6Horiz actualS6NorthAmbient = 0 := by
  apply Subtype.ext
  rw [actual_s6_horiz_apply, actual_s6_height_north, one_smul, sub_self]
  rfl

theorem actual_s6_horiz_model (v : ActualS6Model) :
    actualS6Horiz (v : E7) = v := by
  apply Subtype.ext
  rw [actual_s6_horiz_apply, actual_s6_height_model, zero_smul, sub_zero]

theorem actual_s6_height_join (a : ℝ) (v : ActualS6Model) :
    actualS6Height (a • actualS6NorthAmbient + (v : E7)) = a := by
  rw [map_add, map_smul, actual_s6_height_north, actual_s6_height_model,
    smul_eq_mul, mul_one, add_zero]

theorem actual_s6_horiz_join (a : ℝ) (v : ActualS6Model) :
    actualS6Horiz (a • actualS6NorthAmbient + (v : E7)) = v := by
  rw [map_add, map_smul, actual_s6_horiz_north, actual_s6_horiz_model, smul_zero, zero_add]

theorem actual_s6_ambient_split (x : E7) :
    (actualS6Height x) • actualS6NorthAmbient + (actualS6Horiz x : E7) = x := by
  rw [actual_s6_horiz_apply]
  abel_nf

def actualS6ChartQ (v : ActualS6Model) : ℝ := ⟪(v : E7),(v : E7)⟫

theorem actual_s6_chart_q_nonneg (v : ActualS6Model) : 0 ≤ actualS6ChartQ v :=
  real_inner_self_nonneg

theorem actual_s6_chart_q_zero_iff (v : ActualS6Model) : actualS6ChartQ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    apply Subtype.ext
    change (v : E7) = 0
    have hn : ‖(v : E7)‖^2 = 0 := (real_inner_self_eq_norm_sq (v : E7)).symm.trans hv
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hn)
  · rintro rfl
    exact inner_zero_left _

theorem actual_s6_chart_q_smul (a : ℝ) (v : ActualS6Model) :
    actualS6ChartQ (a • v) = a^2 * actualS6ChartQ v := by
  change ⟪a • (v : E7),a • (v : E7)⟫ = a^2 * ⟪(v : E7),(v : E7)⟫
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem actual_s6_chart_q_smooth : ContDiff ℝ ∞ actualS6ChartQ := by
  have h := actual_seven_norm_sq_smooth.comp (actualS6EmbeddedTangent actualS6North).subtypeL.contDiff
  have hfun : (fun x : E7 => ‖x‖^2) ∘
      ((actualS6EmbeddedTangent actualS6North).subtypeL : ActualS6Model → E7) = actualS6ChartQ := by
    funext v
    exact (real_inner_self_eq_norm_sq (v : E7)).symm
  rw [hfun] at h
  exact h

theorem actual_s6_chart_q_pos {v : ActualS6Model} (hv : v ≠ 0) : 0 < actualS6ChartQ v :=
  lt_of_le_of_ne (actual_s6_chart_q_nonneg v) (Ne.symm (mt (actual_s6_chart_q_zero_iff v).mp hv))

theorem actual_s6_sphere_horizontal_identity (x : ActualS6) :
    (actualS6Height (x : E7))^2 + actualS6ChartQ (actualS6Horiz (x : E7)) = 1 := by
  let a := actualS6Height (x : E7)
  let v := actualS6Horiz (x : E7)
  have h : ⟪a • actualS6NorthAmbient + (v : E7),a • actualS6NorthAmbient + (v : E7)⟫ = 1 :=
    (congrArg (fun z : E7 => ⟪z,z⟫) (actual_s6_ambient_split (x : E7))).trans
      (actual_six_sphere_inner_self x)
  have hv := actual_s6_model_inner v
  have hrev : ⟪(v : E7),actualS6NorthAmbient⟫ = 0 := (real_inner_comm _ _).trans hv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    actual_s6_north_inner, hv, hrev, mul_one, mul_zero, add_zero, zero_add] at h
  change a^2 + ⟪(v : E7),(v : E7)⟫ = 1
  nlinarith

def actualS6SignedPole (s : ℝ) (hs : s^2 = 1) : ActualS6 :=
  ⟨s • actualS6NorthAmbient, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, actual_s6_north_norm, mul_one]
    have h : |s|^2 = 1 := (sq_abs s).trans hs
    nlinarith [abs_nonneg s]⟩

theorem actual_s6_signed_pole_coord (s : ℝ) (hs : s^2 = 1) :
    (actualS6SignedPole s hs : E7) = s • actualS6NorthAmbient := rfl

theorem actual_s6_height_signed_pole (s : ℝ) (hs : s^2=1) :
    actualS6Height (actualS6SignedPole s hs : E7) = s := by
  rw [actual_s6_signed_pole_coord, map_smul, actual_s6_height_north, smul_eq_mul, mul_one]

theorem actual_s6_any_model_tangent_at_pole (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    (v : E7) ∈ actualS6EmbeddedTangent (actualS6SignedPole s hs) := by
  rw [actual_six_sphere_tangent_iff, actual_s6_signed_pole_coord,
    real_inner_smul_left, actual_s6_model_inner, mul_zero]

#print axioms actualS6North
#print axioms actual_s6_chart_model_rank
#print axioms actualS6Height
#print axioms actualS6Horiz
#print axioms actual_s6_horiz_apply
#print axioms actual_s6_height_join
#print axioms actual_s6_horiz_join
#print axioms actual_s6_ambient_split
#print axioms actualS6ChartQ
#print axioms actual_s6_chart_q_zero_iff
#print axioms actual_s6_chart_q_smul
#print axioms actual_s6_chart_q_smooth
#print axioms actual_s6_sphere_horizontal_identity
#print axioms actualS6SignedPole
#print axioms actual_s6_height_signed_pole
#print axioms actual_s6_any_model_tangent_at_pole
end CannasHarness.Chapter13ActualSixSphere
