import CannasHarness.Chapter24ActualSO3NativeShiftFree

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
An actual positive orthogonal gauge frame on the nonzero shifted level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrame

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3CoadjointOrbitAction Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3NativeShiftFree

private theorem gaugeRotationInner (g : G) (a b : Position) :
    inner ℝ (rotationCLM g a) (rotationCLM g b) = inner ℝ a b := by
  have h := riesz_rotates_as_inverse_derivative g 0 a
  change (rieszCovector a).comp (mfderiv (𝓘(ℝ,Position)) (𝓘(ℝ,Position))
    (rotationCLM g⁻¹) (rotationCLM g 0)) = rieszCovector (rotationCLM g a) at h
  rw [(rotationCLM g⁻¹).mfderiv_eq] at h
  have he := congrArg (fun ξ : Cov => ξ (rotationCLM g b)) h
  change inner ℝ a (rotationCLM g⁻¹ (rotationCLM g b)) =
    inner ℝ (rotationCLM g a) (rotationCLM g b) at he
  have hInv : rotationCLM g⁻¹ (rotationCLM g b) = b := (rotationDiffeomorph g).left_inv b
  rw [hInv] at he
  exact he.symm

private theorem cross_left_orthogonal (u v : Position) : inner ℝ u (bookCross u v) = 0 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    Fin.sum_univ_three,bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

private theorem cross_right_orthogonal (u v : Position) : inner ℝ v (bookCross u v) = 0 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    Fin.sum_univ_three,bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

private theorem cross_lagrange (u v : Position) :
    inner ℝ (bookCross u v) (bookCross u v) =
      inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    Fin.sum_univ_three,bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

private theorem cross_inner_triple (u n : Position) :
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

private theorem normalize_unit_inner (u : Position) (hu : u ≠ 0) :
    inner ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = 1 := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp

variable {x : Position}

/-- The literal shifted equation, identified with the physical oriented
cross product through the actual Riesz identification. -/
theorem actualShiftedZero_axial_constraint (z : ActualShiftedZero x) :
    bookCross z.val.1.proj (rieszVector z.val.1.snd) = z.val.2.val := by
  have hz := z.property
  change actualSO3AngularDual z.val.1 - actualDualAxialIdentification z.val.2.val = 0 at hz
  have he : actualSO3AngularDual z.val.1 = actualDualAxialIdentification z.val.2.val :=
    sub_eq_zero.mp hz
  rw [actualAngularDual_in_axial_Riesz] at he
  exact actualDualAxialIdentification.injective he

theorem actualShiftGauge_axial_norm (z : ActualShiftedZero x) :
    ‖z.val.2.val‖ = ‖x‖ := by
  let p := z.val.2
  have hp : rotationCLM (actualOrbitRepresentative p) x = p.val :=
    congrArg Subtype.val (actualOrbitRepresentative_center p)
  have h := gaugeRotationInner (actualOrbitRepresentative p) x x
  rw [hp,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp h

private theorem cross_zero_left (v : Position) : bookCross 0 v = 0 := by
  ext i
  fin_cases i
  · change (bookCross (0 : Position) v) 0 = 0
    simp [bookCross]
  · change (bookCross (0 : Position) v) 1 = 0
    simp [bookCross]
  · change (bookCross (0 : Position) v) 2 = 0
    simp [bookCross]

private theorem gauge_axial_ne_zero (hx : x ≠ 0) (z : ActualShiftedZero x) : z.val.2.val ≠ 0 := by
  intro e
  exact hx (norm_eq_zero.mp ((actualShiftGauge_axial_norm z).symm.trans (e ▸ norm_zero)))

/-- Physical radial coordinate of the original cotangent point, positive
at every genuine zero over the given nonzero orbit. -/
def actualShiftGaugeRadius (z : ActualShiftedZero x) : ℝ := ‖z.val.1.proj‖

theorem actualShiftGaugeRadius_pos (hx : x ≠ 0) (z : ActualShiftedZero x) :
    0 < actualShiftGaugeRadius z := by
  apply norm_pos_iff.mpr
  intro e
  have h := actualShiftedZero_axial_constraint z
  rw [e,cross_zero_left] at h
  exact gauge_axial_ne_zero hx z h.symm

/-- The actual first (position) direction and positively oriented
third (angular momentum) direction of the global frame. -/
def actualShiftGaugeU (z : ActualShiftedZero x) : Position :=
  (actualShiftGaugeRadius z)⁻¹ • z.val.1.proj
def actualShiftGaugeN (z : ActualShiftedZero x) : Position :=
  ‖x‖⁻¹ • z.val.2.val

/-- The sign is n × u, so the frame has columns u, n × u, n. -/
def actualShiftGaugeV (z : ActualShiftedZero x) : Position :=
  bookCross (actualShiftGaugeN z) (actualShiftGaugeU z)

theorem actualShiftGauge_U_N_orthonormal (hx : x ≠ 0) (z : ActualShiftedZero x) :
    inner ℝ (actualShiftGaugeU z) (actualShiftGaugeU z) = 1 ∧
    inner ℝ (actualShiftGaugeN z) (actualShiftGaugeN z) = 1 ∧
    inner ℝ (actualShiftGaugeU z) (actualShiftGaugeN z) = 0 := by
  have hn := gauge_axial_ne_zero hx z
  have hq : z.val.1.proj ≠ 0 := norm_pos_iff.mp (actualShiftGaugeRadius_pos hx z)
  refine ⟨normalize_unit_inner _ hq,?_,?_⟩
  · unfold actualShiftGaugeN
    rw [← actualShiftGauge_axial_norm z]
    exact normalize_unit_inner _ hn
  · unfold actualShiftGaugeU actualShiftGaugeN
    rw [real_inner_smul_left,real_inner_smul_right,← actualShiftedZero_axial_constraint z,
      cross_left_orthogonal,mul_zero,mul_zero]

theorem actualShiftGauge_cross_U_V (hx : x ≠ 0) (z : ActualShiftedZero x) :
    bookCross (actualShiftGaugeU z) (actualShiftGaugeV z) = actualShiftGaugeN z := by
  obtain ⟨hu,_,hun⟩ := actualShiftGauge_U_N_orthonormal hx z
  rw [actualShiftGaugeV,cross_inner_triple,hu,hun,one_smul,zero_smul,sub_zero]

private def frameColumns (u v n : Position) : Mat :=
  fun i j => (![u,v,n] : Fin 3 → Position) j i

private theorem frame_gram_entry (u v n : Position) (i j : Fin 3) :
    ((frameColumns u v n)ᵀ * frameColumns u v n) i j =
      inner ℝ ((![u,v,n] : Fin 3 → Position) i) ((![u,v,n] : Fin 3 → Position) j) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,frameColumns,PiLp.inner_apply,
    RCLike.inner_apply',RCLike.conj_to_real]

private theorem frame_det_cross (u v n : Position) :
    (frameColumns u v n).det = inner ℝ (bookCross u v) n := by
  rw [Matrix.det_fin_three]
  simp only [frameColumns,PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    Fin.sum_univ_three,bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

private theorem actualShiftGaugeFrame_mem (hx : x ≠ 0) (z : ActualShiftedZero x) :
    frameColumns (actualShiftGaugeU z) (actualShiftGaugeV z) (actualShiftGaugeN z) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let u := actualShiftGaugeU z
  let n := actualShiftGaugeN z
  let v := actualShiftGaugeV z
  have hV : v = bookCross n u := rfl
  obtain ⟨hu,hn,hun⟩ := actualShiftGauge_U_N_orthonormal hx z
  change inner ℝ u u = 1 at hu
  change inner ℝ n n = 1 at hn
  change inner ℝ u n = 0 at hun
  have hnu : inner ℝ n u = 0 := (real_inner_comm u n).trans hun
  have huv : inner ℝ u v = 0 := cross_right_orthogonal n u
  have hvu : inner ℝ v u = 0 := (real_inner_comm u v).trans huv
  have hnv : inner ℝ n v = 0 := cross_left_orthogonal n u
  have hvn : inner ℝ v n = 0 := (real_inner_comm n v).trans hnv
  have hv : inner ℝ v v = 1 := by rw [hV,cross_lagrange,hn,hu,hnu]; norm_num
  change frameColumns u v n ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_,?_⟩
  · apply (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
    ext i j
    rw [frame_gram_entry]
    fin_cases i <;> fin_cases j <;>
      first | exact hu | exact hv | exact hn | exact huv | exact hvu | exact hun | exact hnu |
        exact hvn | exact hnv
  · rw [frame_det_cross]
    change inner ℝ (bookCross (actualShiftGaugeU z) (actualShiftGaugeV z)) (actualShiftGaugeN z) = 1
    rw [actualShiftGauge_cross_U_V hx z]
    exact hn

/-- The original oriented three-column frame is exactly an SO(3) matrix,
not just an invertible frame. -/
def actualShiftGaugeFrame (hx : x ≠ 0) (z : ActualShiftedZero x) : G :=
  ⟨frameColumns (actualShiftGaugeU z) (actualShiftGaugeV z) (actualShiftGaugeN z),
    actualShiftGaugeFrame_mem hx z⟩

theorem actualShiftGaugeFrame_columns (hx : x ≠ 0) (z : ActualShiftedZero x) (i j : Fin 3) :
    (actualShiftGaugeFrame hx z).val i j =
      (![actualShiftGaugeU z,actualShiftGaugeV z,actualShiftGaugeN z] : Fin 3 → Position) j i :=
  rfl

#print axioms actualShiftedZero_axial_constraint
#print axioms actualShiftGauge_axial_norm
#print axioms actualShiftGaugeRadius_pos
#print axioms actualShiftGauge_U_N_orthonormal
#print axioms actualShiftGauge_cross_U_V
#print axioms actualShiftGaugeFrame
#print axioms actualShiftGaugeFrame_columns

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrame
