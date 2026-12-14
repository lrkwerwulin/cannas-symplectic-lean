import CannasHarness.Chapter11ActualS3NativeContactPlaneFrames

/-! The signed standard area contraction in real surface coordinates.
The characteristic vector is the dual of the original covector under
dx₀∧dx₁, with its literal zero set and regular span. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3PrimitiveCoordinates
open scoped ContDiff BigOperators

abbrev ActualSurfaceCoord := Fin 2 → ℝ
abbrev ActualSurfaceCov := ActualSurfaceCoord →L[ℝ] ℝ

def actualSurfaceBasis (i : Fin 2) : ActualSurfaceCoord :=
  (Pi.basisFun ℝ (Fin 2)) i

theorem actual_surface_basis_zero_ne :
    actualSurfaceBasis 0 ≠ 0 :=
  (Pi.basisFun ℝ (Fin 2)).ne_zero 0

theorem actual_surface_coordinate_expansion (v : ActualSurfaceCoord) :
    v 0 • actualSurfaceBasis 0 + v 1 • actualSurfaceBasis 1 = v := by
  have h := (Pi.basisFun ℝ (Fin 2)).sum_repr v
  simpa only [Pi.basisFun_repr,Fin.sum_univ_two,actualSurfaceBasis] using h

theorem actual_surface_covector_reads_two_true_coefficients (l : ActualSurfaceCov)
    (v : ActualSurfaceCoord) :
    l v = l (actualSurfaceBasis 0) * v 0 + l (actualSurfaceBasis 1) * v 1 := by
  have h := congrArg (fun w : ActualSurfaceCoord => l w) (actual_surface_coordinate_expansion v)
  simp only [map_add,map_smul,smul_eq_mul] at h
  rw [← h,mul_comm (l (actualSurfaceBasis 0)),mul_comm (l (actualSurfaceBasis 1))]

def actualSurfaceCharacteristicVector (l : ActualSurfaceCov) : ActualSurfaceCoord :=
  ![l (actualSurfaceBasis 1), -l (actualSurfaceBasis 0)]

theorem actual_surface_characteristic_vector_contracts_standard_area
    (l : ActualSurfaceCov) (v : ActualSurfaceCoord) :
    actualSurfaceCharacteristicVector l 0 * v 1 -
      actualSurfaceCharacteristicVector l 1 * v 0 = l v := by
  rw [actual_surface_covector_reads_two_true_coefficients l v]
  change l (actualSurfaceBasis 1) * v 1 - (-l (actualSurfaceBasis 0)) * v 0 = _
  ring

theorem actual_surface_characteristic_vector_eq_zero_iff (l : ActualSurfaceCov) :
    actualSurfaceCharacteristicVector l = 0 ↔ l = 0 := by
  constructor
  · intro h
    have hb := congrArg (fun w : ActualSurfaceCoord => w 0) h
    have ha := congrArg (fun w : ActualSurfaceCoord => w 1) h
    change l (actualSurfaceBasis 1) = 0 at hb
    change -l (actualSurfaceBasis 0) = 0 at ha
    have ha' := neg_eq_zero.mp ha
    apply ContinuousLinearMap.ext
    intro v
    rw [actual_surface_covector_reads_two_true_coefficients,ha',hb,zero_mul,zero_mul,zero_add]
    rfl
  · intro h
    subst l
    funext i
    fin_cases i
    · rfl
    · change -(0 : ℝ) = 0
      exact neg_zero

theorem actual_surface_characteristic_vector_in_kernel (l : ActualSurfaceCov) :
    l (actualSurfaceCharacteristicVector l) = 0 := by
  rw [← actual_surface_characteristic_vector_contracts_standard_area]
  ring

theorem actual_surface_characteristic_span_is_kernel (l : ActualSurfaceCov) (hl : l ≠ 0) :
    Submodule.span ℝ {actualSurfaceCharacteristicVector l} = l.toLinearMap.ker := by
  let a := l (actualSurfaceBasis 0)
  let b := l (actualSurfaceBasis 1)
  let W := actualSurfaceCharacteristicVector l
  have h0 : W 0 = b := rfl
  have h1 : W 1 = -a := rfl
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    have he : v = W := hv
    subst v
    exact actual_surface_characteristic_vector_in_kernel l
  · intro v hv
    have hdet : b * v 1 - (-a)*v 0 = 0 := by
      rw [← h0,← h1,actual_surface_characteristic_vector_contracts_standard_area]
      exact hv
    change v ∈ ℝ ∙ W
    rw [Submodule.mem_span_singleton]
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        intro ha₀
        apply hl
        apply ContinuousLinearMap.ext
        intro w
        have e := actual_surface_covector_reads_two_true_coefficients l w
        change l w = a * w 0 + b * w 1 at e
        rw [e,ha₀,hb,zero_mul,zero_mul,zero_add]
        rfl
      have hd : (-a) * v 0 = 0 := by
        rw [hb,zero_mul,zero_sub,neg_eq_zero] at hdet
        exact hdet
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hd).resolve_left (neg_ne_zero.mpr ha)
      refine ⟨v 1 / (-a),?_⟩
      funext i
      fin_cases i
      · change (v 1 / (-a)) * W 0 = v 0
        rw [h0,hb,hv0,mul_zero]
      · change (v 1 / (-a)) * W 1 = v 1
        rw [h1,div_mul_cancel₀ _ (neg_ne_zero.mpr ha)]
    · refine ⟨v 0 / b,?_⟩
      funext i
      fin_cases i
      · change (v 0 / b) * W 0 = v 0
        rw [h0,div_mul_cancel₀ _ hb]
      · change (v 0 / b) * W 1 = v 1
        rw [h1]
        have hmul : b * v 1 = (-a)*v 0 := sub_eq_zero.mp hdet
        calc
          (v 0 / b) * (-a) = ((-a)*v 0) / b := by ring
          _ = (b * v 1) / b := by rw [hmul]
          _ = v 1 := by rw [mul_comm b, mul_div_cancel_right₀ _ hb]

theorem actual_surface_characteristic_vector_smooth {A : ActualSurfaceCoord → ActualSurfaceCov}
    {U : Set ActualSurfaceCoord} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun x => actualSurfaceCharacteristicVector (A x)) U := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact hA.clm_apply contDiffOn_const
  · exact (hA.clm_apply contDiffOn_const).neg

#print axioms actual_surface_coordinate_expansion
#print axioms actual_surface_characteristic_vector_contracts_standard_area
#print axioms actual_surface_characteristic_vector_eq_zero_iff
#print axioms actual_surface_characteristic_span_is_kernel
#print axioms actual_surface_characteristic_vector_smooth
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
