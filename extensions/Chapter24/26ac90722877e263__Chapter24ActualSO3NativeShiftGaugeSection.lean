import CannasHarness.Chapter24ActualSO3NativeShiftGaugeCoordinates

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
A fixed oriented-frame section of the actual nonzero shifted level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeSection

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3SmoothKks Chapter24ActualSO3NativeKksMoment
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeCoordinates

variable {x : Position}

private def fixedPerp (hx : x ≠ 0) : OrthogonalPlane x :=
  (Module.finBasisOfFinrankEq ℝ (OrthogonalPlane x) (actualKksModel_finrank_two x hx)) (0 : Fin 2)

private theorem fixedPerp_value_ne_zero (hx : x ≠ 0) : (fixedPerp hx).val ≠ 0 := by
  intro h
  have hx0 : fixedPerp hx ≠ 0 := by
    unfold fixedPerp
    exact Module.Basis.ne_zero _ _
  exact hx0 (Subtype.ext h)

/-- Fixed actual radial direction, chosen in the two-dimensional native
orthogonal plane; no external marked direction is assumed. -/
def actualShiftGaugeFixedU (hx : x ≠ 0) : Position :=
  ‖(fixedPerp hx).val‖⁻¹ • (fixedPerp hx).val

def actualShiftGaugeFixedN (x : Position) : Position := ‖x‖⁻¹ • x

def actualShiftGaugeFixedV (hx : x ≠ 0) : Position :=
  bookCross (actualShiftGaugeFixedN x) (actualShiftGaugeFixedU hx)

private theorem real_u_normalized_inner (u : Position) (hu : u ≠ 0) :
    inner ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = 1 := by
  have hNu := norm_ne_zero_iff.mpr hu
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp

theorem actualShiftGaugeFixedU_unit (hx : x ≠ 0) :
    inner ℝ (actualShiftGaugeFixedU hx) (actualShiftGaugeFixedU hx) = 1 :=
  real_u_normalized_inner _ (fixedPerp_value_ne_zero hx)

private theorem actualShiftGaugeFixedU_perp (hx : x ≠ 0) :
    inner ℝ (actualShiftGaugeFixedU hx) (actualShiftGaugeFixedN x) = 0 := by
  have h : inner ℝ x (fixedPerp hx).val = 0 := (fixedPerp hx).property
  unfold actualShiftGaugeFixedU actualShiftGaugeFixedN
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x ((fixedPerp hx).val),
    h,mul_zero,mul_zero]

private theorem section_cross_triple (u n : Position) :
    bookCross u (bookCross n u) = (inner ℝ u u) • n - (inner ℝ u n) • u := by
  have huu : inner ℝ u u = u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := by
    simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,Fin.sum_univ_three]
  rw [huu]
  ext i
  fin_cases i
  · change (bookCross u (bookCross n u)) 0 = ((_ : Position) 0)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross u (bookCross n u)) 1 = ((_ : Position) 1)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross u (bookCross n u)) 2 = ((_ : Position) 2)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring

private theorem section_cross_scaled (r s t : ℝ) (u v : Position) :
    bookCross (r • u) (s • u + t • v) = (r*t) • bookCross u v := by
  ext i
  fin_cases i
  · change (bookCross (r • u) (s • u + t • v)) 0 = ((_ : Position) 0)
    simp [bookCross,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
    ring
  · change (bookCross (r • u) (s • u + t • v)) 1 = ((_ : Position) 1)
    simp [bookCross,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
    ring
  · change (bookCross (r • u) (s • u + t • v)) 2 = ((_ : Position) 2)
    simp [bookCross,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
    ring

private theorem section_fixed_cross (hx : x ≠ 0) :
    bookCross (actualShiftGaugeFixedU hx) (actualShiftGaugeFixedV hx) =
      actualShiftGaugeFixedN x := by
  rw [actualShiftGaugeFixedV,section_cross_triple,actualShiftGaugeFixedU_unit hx,
    actualShiftGaugeFixedU_perp hx,one_smul,zero_smul,sub_zero]

private theorem section_cross_perp (u n : Position) : inner ℝ u (bookCross n u) = 0 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    Fin.sum_univ_three,bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

abbrev GaugeRadialBase := {r : ℝ // 0 < r}

/-- Native representatives with the original coadjoint point literally
fixed at x and the same positive oriented frame for every (r,s). -/
def actualShiftGaugeSectionAmbient (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    ActualShiftSpace x :=
  (phaseRieszPack ((r : ℝ) • actualShiftGaugeFixedU hx,
    s • actualShiftGaugeFixedU hx + (‖x‖ / (r : ℝ)) • actualShiftGaugeFixedV hx),
    actualOrbitBase x)

theorem actualShiftGaugeSection_zero (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    actualNativeShiftMoment (actualShiftGaugeSectionAmbient hx r s) = 0 := by
  let t := actualShiftGaugeSectionAmbient hx r s
  change actualSO3AngularDual t.1 - actualDualAxialIdentification x = 0
  have hEq : actualSO3AngularDual t.1 = actualDualAxialIdentification x := by
    rw [actualAngularDual_in_axial_Riesz]
    apply congrArg actualDualAxialIdentification
    change bookCross ((r : ℝ) • actualShiftGaugeFixedU hx)
      (rieszVector (rieszCovector
        (s • actualShiftGaugeFixedU hx + (‖x‖ / (r : ℝ)) • actualShiftGaugeFixedV hx))) = x
    rw [rieszVector_covector,section_cross_scaled,section_fixed_cross hx,← mul_div_assoc,
      mul_div_cancel_left₀ ‖x‖ r.property.ne']
    unfold actualShiftGaugeFixedN
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  exact sub_eq_zero.mpr hEq

def actualShiftGaugeSection (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    ActualShiftedZero x :=
  ⟨actualShiftGaugeSectionAmbient hx r s,actualShiftGaugeSection_zero hx r s⟩

theorem actualShiftGaugeSection_radius (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    actualShiftGaugeRadius (actualShiftGaugeSection hx r s) = (r : ℝ) := by
  change ‖(r : ℝ) • actualShiftGaugeFixedU hx‖ = (r : ℝ)
  have hN : ‖actualShiftGaugeFixedU hx‖ = 1 := by
    have hx1 := actualShiftGaugeFixedU_unit hx
    rw [real_inner_self_eq_norm_sq] at hx1
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1) (by decide : (2 : ℕ) ≠ 0)).mp
      (hx1.trans (one_pow 2).symm)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property,hN,mul_one]

theorem actualShiftGaugeSection_U (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    actualShiftGaugeU (actualShiftGaugeSection hx r s) = actualShiftGaugeFixedU hx := by
  change (actualShiftGaugeRadius (actualShiftGaugeSection hx r s))⁻¹ •
    ((r : ℝ) • actualShiftGaugeFixedU hx) = actualShiftGaugeFixedU hx
  rw [actualShiftGaugeSection_radius,smul_smul,inv_mul_cancel₀ r.property.ne',one_smul]

theorem actualShiftGaugeSection_N (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    actualShiftGaugeN (actualShiftGaugeSection hx r s) = actualShiftGaugeFixedN x := rfl

theorem actualShiftGaugeSection_V (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    actualShiftGaugeV (actualShiftGaugeSection hx r s) = actualShiftGaugeFixedV hx := by
  rw [actualShiftGaugeV,actualShiftGaugeSection_N,actualShiftGaugeSection_U]
  rfl

theorem actualShiftGaugeSection_radialCovector (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    actualShiftGaugeRadialCovector (actualShiftGaugeSection hx r s) = s := by
  rw [actualShiftGaugeRadialCovector_riesz,actualShiftGaugeSection_U]
  change inner ℝ (actualShiftGaugeFixedU hx)
    (rieszVector (rieszCovector (s • actualShiftGaugeFixedU hx +
      (‖x‖ / (r : ℝ)) • actualShiftGaugeFixedV hx))) = s
  rw [rieszVector_covector,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    actualShiftGaugeFixedU_unit hx]
  change s * 1 + (‖x‖ / (r : ℝ)) *
    inner ℝ (actualShiftGaugeFixedU hx) (bookCross (actualShiftGaugeFixedN x) (actualShiftGaugeFixedU hx)) = s
  rw [section_cross_perp,mul_one,mul_zero,add_zero]

/-- The same true positive orthogonal frame, calibrated at radius one
and radial covector zero, is attained by every representative above. -/
def actualShiftGaugeFixedFrame (hx : x ≠ 0) : G :=
  actualShiftGaugeFrame hx (actualShiftGaugeSection hx ⟨1,zero_lt_one⟩ 0)

theorem actualShiftGaugeSection_fixedFrame (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    actualShiftGaugeFrame hx (actualShiftGaugeSection hx r s) = actualShiftGaugeFixedFrame hx := by
  apply Subtype.ext
  ext i j
  rw [actualShiftGaugeFrame_columns,actualShiftGaugeFixedFrame,actualShiftGaugeFrame_columns]
  simp only [actualShiftGaugeSection_U,actualShiftGaugeSection_V,actualShiftGaugeSection_N]

#print axioms actualShiftGaugeFixedU_unit
#print axioms actualShiftGaugeSection_zero
#print axioms actualShiftGaugeSection_radius
#print axioms actualShiftGaugeSection_radialCovector
#print axioms actualShiftGaugeSection_fixedFrame

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeSection
