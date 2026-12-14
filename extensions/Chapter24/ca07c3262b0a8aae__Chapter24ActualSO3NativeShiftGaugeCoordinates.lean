import CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrame

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The physical radial covector and exact native gauge equations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeCoordinates

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3CoadjointOrbitAction Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeFrame

private theorem cross_smul_both (a b : ℝ) (u v : Position) :
    bookCross (a • u) (b • v) = (a*b) • bookCross u v := by
  ext i
  fin_cases i
  · change (bookCross (a • u) (b • v)) 0 = ((_ : Position) 0)
    simp [bookCross,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross (a • u) (b • v)) 1 = ((_ : Position) 1)
    simp [bookCross,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross (a • u) (b • v)) 2 = ((_ : Position) 2)
    simp [bookCross,PiLp.smul_apply,smul_eq_mul]
    ring

private theorem cross_position_triple (q y : Position) :
    bookCross (bookCross q y) q = (inner ℝ q q) • y - (inner ℝ q y) • q := by
  have hqq : inner ℝ q q = q 0 * q 0 + q 1 * q 1 + q 2 * q 2 := by
    simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,Fin.sum_univ_three]
  rw [hqq]
  ext i
  fin_cases i
  · change (bookCross (bookCross q y) q) 0 = ((_ : Position) 0)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross (bookCross q y) q) 1 = ((_ : Position) 1)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · change (bookCross (bookCross q y) q) 2 = ((_ : Position) 2)
    simp [bookCross,PiLp.inner_apply,Fin.sum_univ_three,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring

private theorem rescale_normalized (r : ℝ) (hr : r ≠ 0) (v : Position) :
    r • (r⁻¹ • v) = v := by rw [smul_smul,mul_inv_cancel₀ hr,one_smul]

variable {x : Position}

/-- The covector evaluated on the true unit radial direction, not the
unscaled position vector and not an independent Cartesian component. -/
def actualShiftGaugeRadialCovector (z : ActualShiftedZero x) : ℝ :=
  z.val.1.snd (actualShiftGaugeU z)

theorem actualShiftGaugeRadialCovector_riesz (z : ActualShiftedZero x) :
    actualShiftGaugeRadialCovector z =
      inner ℝ (actualShiftGaugeU z) (rieszVector z.val.1.snd) := by
  rw [actualShiftGaugeRadialCovector,← real_inner_comm]
  change z.val.1.snd (actualShiftGaugeU z) = (rieszCovector (rieszVector z.val.1.snd)) (actualShiftGaugeU z)
  rw [rieszCovector_vector]
  rfl

theorem actualShiftGauge_position_radial (hx : x ≠ 0) (z : ActualShiftedZero x) :
    z.val.1.proj = actualShiftGaugeRadius z • actualShiftGaugeU z :=
  (rescale_normalized _ (actualShiftGaugeRadius_pos hx z).ne' _).symm

theorem actualShiftGauge_angle_radial (hx : x ≠ 0) (z : ActualShiftedZero x) :
    z.val.2.val = ‖x‖ • actualShiftGaugeN z :=
  (rescale_normalized _ (norm_ne_zero_iff.mpr hx) _).symm

/-- Full physical covector reconstruction in the actual normalized frame.
The angular component is positive and has precisely scale ‖x‖ / r. -/
theorem actualShiftGauge_covector_reconstruct (hx : x ≠ 0) (z : ActualShiftedZero x) :
    rieszVector z.val.1.snd = actualShiftGaugeRadialCovector z • actualShiftGaugeU z +
      (‖x‖ / actualShiftGaugeRadius z) • actualShiftGaugeV z := by
  let r := actualShiftGaugeRadius z
  let c := ‖x‖
  let u := actualShiftGaugeU z
  let v := actualShiftGaugeV z
  let n := actualShiftGaugeN z
  let q := z.val.1.proj
  let y := rieszVector z.val.1.snd
  let a := z.val.2.val
  let s := actualShiftGaugeRadialCovector z
  have hr : r ≠ 0 := (actualShiftGaugeRadius_pos hx z).ne'
  have hq : q = r • u := actualShiftGauge_position_radial hx z
  have ha : a = c • n := actualShiftGauge_angle_radial hx z
  have hqy : inner ℝ q y = r * s := by
    rw [hq,real_inner_smul_left]
    exact congrArg (r * ·) (actualShiftGaugeRadialCovector_riesz z).symm
  have hqq : inner ℝ q q = r*r := by
    change inner ℝ q q = ‖q‖*‖q‖
    rw [real_inner_self_eq_norm_sq,pow_two]
  have hcross : bookCross a q = (c*r) • v := by
    rw [ha,hq,cross_smul_both]
    rfl
  have ht : (c*r) • v = (r*r) • y - ((r*s)*r) • u := by
    rw [← hcross,← hqq,← hqy,← smul_smul]
    have hh : bookCross a q = (inner ℝ q q) • y - (inner ℝ q y) • q := by
      have hA : bookCross q y = a := actualShiftedZero_axial_constraint z
      rw [← hA]
      exact cross_position_triple q y
    exact hh.trans (congrArg (fun Q : Position => (inner ℝ q q) • y - (inner ℝ q y) • Q) hq)
  have hmove : (r*r) • y = (c*r) • v + ((r*s)*r) • u := by
    rw [ht,sub_add_cancel]
  calc
    y = (r*r)⁻¹ • ((r*r) • y) := by rw [smul_smul,inv_mul_cancel₀ (mul_ne_zero hr hr),one_smul]
    _ = (r*r)⁻¹ • ((c*r) • v + ((r*s)*r) • u) := congrArg ((r*r)⁻¹ • ·) hmove
    _ = s • u + (c/r) • v := by
      rw [smul_add,smul_smul,smul_smul]
      have h1 : (r*r)⁻¹ * (c*r) = c/r := by field_simp
      have h2 : (r*r)⁻¹ * ((r*s)*r) = s := by field_simp
      rw [h1,h2,add_comm]

private theorem rotationInner (g : G) (u v : Position) :
    inner ℝ (rotationCLM g u) (rotationCLM g v) = inner ℝ u v := by
  have h := riesz_rotates_as_inverse_derivative g 0 u
  change (rieszCovector u).comp (mfderiv (𝓘(ℝ,Position)) (𝓘(ℝ,Position))
    (rotationCLM g⁻¹) (rotationCLM g 0)) = rieszCovector (rotationCLM g u) at h
  rw [(rotationCLM g⁻¹).mfderiv_eq] at h
  have he := congrArg (fun ξ : Cov => ξ (rotationCLM g v)) h
  change inner ℝ u (rotationCLM g⁻¹ (rotationCLM g v)) =
    inner ℝ (rotationCLM g u) (rotationCLM g v) at he
  rw [show rotationCLM g⁻¹ (rotationCLM g v) = v from (rotationDiffeomorph g).left_inv v] at he
  exact he.symm

private theorem rotationNorm (g : G) (u : Position) : ‖rotationCLM g u‖ = ‖u‖ := by
  have h := rotationInner g u u
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp h

private theorem trueShiftedPhase_rotate (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    phaseRieszUnpack (g • z).val.1 =
      (rotationCLM g z.val.1.proj, rotationCLM g (rieszVector z.val.1.snd)) := by
  letI := actualShiftedZeroMulAction x
  let q := z.val.1
  let t := phaseRieszUnpack q
  have hp : phaseRieszPack t = q := phaseRieszEquiv.apply_symm_apply q
  change phaseRieszUnpack (nativeCotangentRotation g q) =
    (rotationCLM g t.1,rotationCLM g t.2)
  calc
    _ = phaseRieszUnpack (nativeCotangentRotation g (phaseRieszPack t)) :=
      congrArg (phaseRieszUnpack ∘ nativeCotangentRotation g) hp.symm
    _ = phaseRieszUnpack (phaseRieszPack (rotationCLM g t.1,rotationCLM g t.2)) :=
      congrArg phaseRieszUnpack (nativeCotangentRotation_Riesz_square g t)
    _ = _ := phaseRieszEquiv.symm_apply_apply _

theorem actualShiftGaugeRadius_invariant (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    actualShiftGaugeRadius (g • z) = actualShiftGaugeRadius z := by
  letI := actualShiftedZeroMulAction x
  have h := congrArg Prod.fst (trueShiftedPhase_rotate g z)
  change (g • z).val.1.proj = rotationCLM g z.val.1.proj at h
  unfold actualShiftGaugeRadius
  rw [h,rotationNorm]

theorem actualShiftGaugeU_equivariant (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    actualShiftGaugeU (g • z) = rotationCLM g (actualShiftGaugeU z) := by
  letI := actualShiftedZeroMulAction x
  have h := congrArg Prod.fst (trueShiftedPhase_rotate g z)
  change (g • z).val.1.proj = rotationCLM g z.val.1.proj at h
  unfold actualShiftGaugeU
  rw [actualShiftGaugeRadius_invariant g z,h,map_smul]

theorem actualShiftGaugeN_equivariant (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    actualShiftGaugeN (g • z) = rotationCLM g (actualShiftGaugeN z) := by
  letI := actualShiftedZeroMulAction x
  have h : (g • z).val.2.val = rotationCLM g z.val.2.val :=
    actualOrbitRotation_apply x g z.val.2
  unfold actualShiftGaugeN
  rw [h,map_smul]

theorem actualShiftGaugeV_equivariant (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    actualShiftGaugeV (g • z) = rotationCLM g (actualShiftGaugeV z) := by
  letI := actualShiftedZeroMulAction x
  unfold actualShiftGaugeV
  rw [actualShiftGaugeN_equivariant,actualShiftGaugeU_equivariant,bookCross_rotation]

theorem actualShiftGaugeRadialCovector_invariant (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    actualShiftGaugeRadialCovector (g • z) = actualShiftGaugeRadialCovector z := by
  letI := actualShiftedZeroMulAction x
  have h := congrArg Prod.snd (trueShiftedPhase_rotate g z)
  change rieszVector (g • z).val.1.snd = rotationCLM g (rieszVector z.val.1.snd) at h
  rw [actualShiftGaugeRadialCovector_riesz,actualShiftGaugeRadialCovector_riesz,
    actualShiftGaugeU_equivariant,h,rotationInner]

#print axioms actualShiftGaugeRadialCovector_riesz
#print axioms actualShiftGauge_position_radial
#print axioms actualShiftGauge_angle_radial
#print axioms actualShiftGauge_covector_reconstruct
#print axioms actualShiftGaugeRadius_invariant
#print axioms actualShiftGaugeU_equivariant
#print axioms actualShiftGaugeN_equivariant
#print axioms actualShiftGaugeV_equivariant
#print axioms actualShiftGaugeRadialCovector_invariant

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeCoordinates
