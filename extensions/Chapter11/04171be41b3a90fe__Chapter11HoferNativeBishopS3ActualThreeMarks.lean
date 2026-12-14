import CannasHarness.Chapter11HoferNativeBishopS3ConcreteMobiusRows
import CannasHarness.Chapter11HoferNativeBishopRealMobiusMarkedRigidity

/-! Quantitative failure of fixed normalized boundary marking on the
previously constructed actual standard sphere family. The normalization
in this diagnostic is relative to the true radial disk of each row. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Complex Function
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "p" => nativeBishopS3EscapingMobiusParameter
local notation "B" => nativeBishopUnitMobius

def nativeBishopS3ActualRadiusDividedMark (n : ℕ) (w : ℂ) : ℂ :=
  ((e n:ℝ):ℂ)⁻¹*((CE).symm ((F).filling n (CE w)))

theorem native_bishop_S3_actual_radius_divided_mark_eq_mobius (n : ℕ) (w : ℂ) :
    nativeBishopS3ActualRadiusDividedMark n w=B (p n) w := by
  change ((e n:ℝ):ℂ)⁻¹*((CE).symm (CE (((e n:ℝ):ℂ)*B (p n) ((CE).symm (CE w)))))=_
  rw [Complex.equivRealProdCLM.symm_apply_apply,Complex.equivRealProdCLM.symm_apply_apply,
    ←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (native_bishop_S3_shrinking_mobius_radius_pos n).ne'),
    one_mul]

theorem native_bishop_S3_actual_mark_source_is_boundary {w : ℂ} (hw : ‖w‖=1) :
    CE w∈nativeRoundBoundary 1 := by
  change nativeHoferRadiusSq (CE w)=(1:ℝ)^2
  rw [native_round_radius_sq_of_prod,Complex.equivRealProdCLM.symm_apply_apply,hw]

theorem native_bishop_S3_actual_radius_divided_mark_eq_iff_ambient_radial_target
    (n : ℕ) (w : ℂ) :
    nativeBishopS3ActualRadiusDividedMark n w=w ↔
    (F).projection n (CE w)=nativeHoferS3PlaneProjection (CE (((e n:ℝ):ℂ)*w)) := by
  rw [native_bishop_S3_actual_radius_divided_mark_eq_mobius]
  have h : ((e n:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (native_bishop_S3_shrinking_mobius_radius_pos n).ne'
  change B (p n) w=w ↔ nativeHoferS3PlaneProjection
    (CE (((e n:ℝ):ℂ)*B (p n) ((CE).symm (CE w))))=_
  rw [Complex.equivRealProdCLM.symm_apply_apply]
  constructor
  · intro h'
    rw [h']
  · intro h'
    exact mul_left_cancel₀ h ((CE).injective (native_bishop_standard_S3_affine_filling_injective h'))

theorem native_bishop_S3_actual_mobius_parameter_seven_eighths (n : ℕ) : (7:ℝ)/8≤p n := by
  have hR : e n≤(1:ℝ)/2 := by
    unfold nativeBishopS3ShrinkingMobiusRadius
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hC := pow_le_pow_left₀ (native_bishop_S3_shrinking_mobius_radius_pos n).le hR 3
  unfold nativeBishopS3EscapingMobiusParameter
  norm_num at hC
  linarith only [hC]

theorem native_bishop_S3_actual_normalized_mark_displacement_lower
    (n : ℕ) {w : ℂ} (hw : ‖w‖=1) :
    (7/16:ℝ)*(‖w-1‖*‖w+1‖)≤‖nativeBishopS3ActualRadiusDividedMark n w-w‖ := by
  rw [native_bishop_S3_actual_radius_divided_mark_eq_mobius]
  obtain ⟨hPos,hLt,hUnit⟩ := native_bishop_S3_escaping_mobius_parameter_unit_open n
  have hD : ‖nativeCayleyDenom (p n) w‖≤2 := by
    unfold nativeCayleyDenom
    calc
      ‖(1:ℂ)-(p n:ℂ)*w‖ ≤ ‖(1:ℂ)‖+‖(p n:ℂ)*w‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPos,hw,mul_one]
        linarith only [hLt]
  have hM := (native_bishop_real_mobius_literal_displacement hUnit hw.le).2
  rw [abs_of_pos hPos] at hM
  have hh := mul_le_mul_of_nonneg_left hD (norm_nonneg (B (p n) w-w))
  have h₀ := mul_le_mul_of_nonneg_right (native_bishop_S3_actual_mobius_parameter_seven_eighths n)
    (mul_nonneg (norm_nonneg (w-1)) (norm_nonneg (w+1)))
  rw [hM] at hh
  nlinarith only [h₀,hh]

theorem native_bishop_S3_actual_three_marks_uniformly_fail_fixed_radial_targets
    {x y z : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ w : ℂ, (w=x ∨ w=y ∨ w=z) ∧ CE w∈nativeRoundBoundary 1 ∧
      ∃ ε>0, ∀ n : ℕ, ε≤‖nativeBishopS3ActualRadiusDividedMark n w-w‖ ∧
        (F).projection n (CE w)≠nativeHoferS3PlaneProjection (CE (((e n:ℝ):ℂ)*w)) := by
  obtain ⟨w,hw,h₁,h₂⟩ := native_bishop_mobius_third_distinct_marker hxy hxz hyz
  have hW : ‖w‖=1 := by rcases hw with rfl|rfl|rfl <;> assumption
  have hA : 0<‖w-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  have hB : 0<‖w+1‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact h₂ (eq_neg_of_add_eq_zero_left h)
  let ε := (7/16:ℝ)*(‖w-1‖*‖w+1‖)
  have hε : 0<ε := mul_pos (by norm_num) (mul_pos hA hB)
  refine ⟨w,hw,native_bishop_S3_actual_mark_source_is_boundary hW,ε,hε,fun n=>⟨?_,?_⟩⟩
  · exact native_bishop_S3_actual_normalized_mark_displacement_lower n hW
  · intro hh
    have he := (native_bishop_S3_actual_radius_divided_mark_eq_iff_ambient_radial_target n w).2 hh
    have hb := native_bishop_S3_actual_normalized_mark_displacement_lower n hW
    rw [he,sub_self,norm_zero] at hb
    exact (not_le_of_gt hε) hb

theorem native_bishop_S3_escaping_real_mobius_strictMono : StrictMono p := by
  intro n m hnm
  unfold nativeBishopS3EscapingMobiusParameter
  have he := native_bishop_S3_shrinking_mobius_radius_strictAnti hnm
  exact sub_lt_sub_left
    (pow_lt_pow_left₀ he (native_bishop_S3_shrinking_mobius_radius_pos m).le (by decide : (3:ℕ)≠0)) 1

theorem native_bishop_S3_actual_two_rows_cannot_share_three_normalized_images
    {n m : ℕ} (hnm : n≠m)
    {x y z : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ w : ℂ, (w=x ∨ w=y ∨ w=z) ∧
      nativeBishopS3ActualRadiusDividedMark n w≠nativeBishopS3ActualRadiusDividedMark m w := by
  obtain ⟨w,hw,h₁,h₂⟩ := native_bishop_mobius_third_distinct_marker hxy hxz hyz
  have hW : ‖w‖=1 := by rcases hw with rfl|rfl|rfl <;> assumption
  refine ⟨w,hw,?_⟩
  rw [native_bishop_S3_actual_radius_divided_mark_eq_mobius,native_bishop_S3_actual_radius_divided_mark_eq_mobius]
  intro h
  have hh := (native_bishop_real_mobius_shared_normalized_marker_iff
    (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2
    (native_bishop_S3_escaping_mobius_parameter_unit_open m).2.2 hW.le).1 h
  exact hnm (native_bishop_S3_escaping_real_mobius_strictMono.injective
    (hh.resolve_right (fun h=>h.elim h₁ h₂)))

#print axioms native_bishop_S3_actual_radius_divided_mark_eq_iff_ambient_radial_target
#print axioms native_bishop_S3_actual_normalized_mark_displacement_lower
#print axioms native_bishop_S3_actual_three_marks_uniformly_fail_fixed_radial_targets
#print axioms native_bishop_S3_actual_two_rows_cannot_share_three_normalized_images
end CannasHarness.Smooth.Ch11HoferNativeBubble
