import CannasHarness.Chapter11HoferNativeStandardCREnergyIdentity

/-! Exact perturbation absorption for true four-coordinate L²
energies, using a bound in the actual product operator norm.
Neither a differentiable coefficient nor a nonlinear estimate is
assumed or concluded. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 680000
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

private theorem max_sq_of_nonneg (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    (max x y)^2=max (x^2) (y^2) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right ((sq_le_sq₀ hx hy).mpr h)]
  · rw [max_eq_left h,max_eq_left ((sq_le_sq₀ hy hx).mpr h)]

theorem native_hofer_CR_four_coordinate_square_bounds (w : W) :
    ‖w‖^2≤nativeHoferCRCoordSquare w ∧ nativeHoferCRCoordSquare w≤4*‖w‖^2 := by
  rcases w with ⟨⟨a,b⟩,⟨c,d⟩⟩
  let Q : ℝ := a^2+b^2+c^2+d^2
  let m : ℝ := max (max (a^2) (b^2)) (max (c^2) (d^2))
  have hm : ‖(((a,b),(c,d)) : W)‖^2=m := by
    rw [Prod.norm_mk,Prod.norm_mk,Prod.norm_mk]
    simp only [Real.norm_eq_abs]
    rw [max_sq_of_nonneg _ _ ((abs_nonneg a).trans (le_max_left _ _))
      ((abs_nonneg c).trans (le_max_left _ _)),
      max_sq_of_nonneg _ _ (abs_nonneg a) (abs_nonneg b),
      max_sq_of_nonneg _ _ (abs_nonneg c) (abs_nonneg d)]
    simp only [sq_abs,m]
  change ‖(((a,b),(c,d)) : W)‖^2≤Q ∧ Q≤4*‖(((a,b),(c,d)) : W)‖^2
  rw [hm]
  have ha : a^2≤m := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b^2≤m := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c^2≤m := (le_max_left _ _).trans (le_max_right _ _)
  have hd : d^2≤m := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · change max (max (a^2) (b^2)) (max (c^2) (d^2))≤Q
    exact max_le (max_le (by dsimp [Q]; nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]) (by dsimp [Q]; nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]))
      (max_le (by dsimp [Q]; nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d])
        (by dsimp [Q]; nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]))
  · dsimp only [Q]
    linarith

theorem native_hofer_CR_four_coordinate_square_add_le (x y : W) :
    nativeHoferCRCoordSquare (x+y)≤2*nativeHoferCRCoordSquare x+2*nativeHoferCRCoordSquare y := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨e,f⟩,⟨g,h⟩⟩
  change (a+e)^2+(b+f)^2+(c+g)^2+(d+h)^2≤
    2*(a^2+b^2+c^2+d^2)+2*(e^2+f^2+g^2+h^2)
  nlinarith [sq_nonneg (a-e),sq_nonneg (b-f),sq_nonneg (c-g),sq_nonneg (d-h)]

theorem native_hofer_CR_quarter_operator_perturbation_pointwise (C : W→L[ℝ]W)
    (hNear : ‖C-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) (p q : W) :
    nativeHoferCRCoordSquare (q-nativeHoferBoundaryStandardJ p)≤
      2*nativeHoferCRCoordSquare (q-C p)+(1/2:ℝ)*(nativeHoferCRCoordSquare p+nativeHoferCRCoordSquare q) := by
  let A : W→L[ℝ]W := C-nativeHoferBoundaryStandardJ
  have hD : q-nativeHoferBoundaryStandardJ p=(q-C p)+A p := by
    change q-nativeHoferBoundaryStandardJ p=(q-C p)+(C p-nativeHoferBoundaryStandardJ p)
    abel
  have hN : ‖A p‖≤(1/4:ℝ)*‖p‖ :=
    (A.le_opNorm p).trans (mul_le_mul_of_nonneg_right hNear (norm_nonneg p))
  have hPow : ‖A p‖^2≤((1/4:ℝ)*‖p‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr hN
  rw [mul_pow] at hPow
  norm_num at hPow
  have hW := (native_hofer_CR_four_coordinate_square_bounds (A p)).2
  have hP := (native_hofer_CR_four_coordinate_square_bounds p).1
  have hA : nativeHoferCRCoordSquare (A p)≤(1/4:ℝ)*nativeHoferCRCoordSquare p := by linarith
  have hQ := native_hofer_CR_coord_square_nonneg q
  rw [hD]
  have ha := native_hofer_CR_four_coordinate_square_add_le (q-C p) (A p)
  linarith

/-- On the exact test rectangle the principal part with a continuous
matrix field within 1/4 of standard absorbs the first-order term.
The integrated energies are squared L² coordinate energies. -/
theorem actual_native_hofer_CR_rectangle_L2_perturbation_absorption
    (C : P→W→L[ℝ]W) (f : P→W) (a b c d : ℝ) (hab : a≤b) (hcd : c≤d)
    (hf : ContDiff ℝ ∞ f) (hFace : NativeHoferCRTestZeroFaces f a b c d)
    (hC : ContinuousOn C (nativeHoferCRClosedRectangle a b c d))
    (hNear : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖C z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) :
    nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare f)≤
      4*nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare C f) := by
  let μ := nativeHoferCRRectMeasure a b c d
  let G := nativeHoferCRTestGradientSquare f
  let F := nativeHoferCRTestResidualSquare C f
  let H := nativeHoferCRTestResidualSquare (fun _=>nativeHoferBoundaryStandardJ) f
  have iG : Integrable G μ := native_hofer_CR_rectangle_integrable a b c d G
    (native_hofer_CR_test_gradient_square_continuous f hf).continuousOn
  have iF : Integrable F μ := native_hofer_CR_rectangle_integrable a b c d F
    (native_hofer_CR_test_residual_square_continuousOn C f hf hC)
  have iH : Integrable H μ := native_hofer_CR_rectangle_integrable a b c d H
    (native_hofer_CR_test_residual_square_continuousOn _ f hf continuousOn_const)
  have hB : ∀ᵐ z ∂μ,z∈nativeHoferCRTestRectangle a b c d :=
    ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)
  have hp : ∀ᵐ z ∂μ,H z≤2*F z+(1/2:ℝ)*G z := hB.mono (fun z hz=>
    native_hofer_CR_quarter_operator_perturbation_pointwise (C z)
      (hNear z (native_hofer_CR_rectangle_subset_closed a b c d hz))
      (fderiv ℝ f z domainS) (fderiv ℝ f z domainT))
  have h := integral_mono_ae iH ((iF.const_mul 2).add (iG.const_mul (1/2:ℝ))) hp
  rw [integral_add' (iF.const_mul 2) (iG.const_mul (1/2:ℝ)),integral_const_mul,integral_const_mul] at h
  change nativeHoferCRRectIntegral a b c d H≤
    2*nativeHoferCRRectIntegral a b c d F+(1/2:ℝ)*nativeHoferCRRectIntegral a b c d G at h
  have hE : nativeHoferCRRectIntegral a b c d H=nativeHoferCRRectIntegral a b c d G :=
    actual_native_hofer_standard_CR_rectangle_energy_identity f hf a b c d hab hcd hFace
  rw [hE] at h
  change nativeHoferCRRectIntegral a b c d G≤4*nativeHoferCRRectIntegral a b c d F
  linarith

#print axioms native_hofer_CR_four_coordinate_square_bounds
#print axioms native_hofer_CR_quarter_operator_perturbation_pointwise
#print axioms actual_native_hofer_CR_rectangle_L2_perturbation_absorption
end CannasHarness.Smooth.Ch11HoferNativeBoundary
