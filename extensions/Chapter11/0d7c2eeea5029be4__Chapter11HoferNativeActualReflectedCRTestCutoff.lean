import CannasHarness.Chapter11HoferNativeCRFourCoordinateAbsorption

/-! Actual cutoff support and its product rule, and the true reflected
coefficient near the axis. The energy estimate is for smooth tests
compactly supported in the rectangle, not a regularity theorem for
the incoming nonlinear curve. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 680000
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_interior_test_support
    {Y : Type*} [Zero Y] (f : P→Y) (a b c d : ℝ)
    (hSupp : tsupport f⊆Ioo a b×ˢIoo c d) :
    HasCompactSupport f ∧ NativeHoferCRTestZeroFaces f a b c d := by
  refine ⟨(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport f)
    (hSupp.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),?_⟩
  exact ⟨fun t _=>image_eq_zero_of_notMem_tsupport (fun h=>(lt_irrefl a) (hSupp h).1.1),
    fun t _=>image_eq_zero_of_notMem_tsupport (fun h=>(lt_irrefl b) (hSupp h).1.2),
    fun s _=>image_eq_zero_of_notMem_tsupport (fun h=>(lt_irrefl c) (hSupp h).2.1),
    fun s _=>image_eq_zero_of_notMem_tsupport (fun h=>(lt_irrefl d) (hSupp h).2.2)⟩

/-- The true first-order residual of a scalar test cutoff, including
both product-rule errors. No derivative of the matrix coefficient
is taken. -/
theorem native_hofer_CR_test_cutoff_residual
    (C : P→W→L[ℝ]W) (χ : P→ℝ) (f : P→W) (z : P)
    (hχ : DifferentiableAt ℝ χ z) (hf : DifferentiableAt ℝ f z) :
    nativeHoferCRTestResidual C (fun w=>χ w • f w) z =
      χ z • nativeHoferCRTestResidual C f z+
        fderiv ℝ χ z domainT • f z-fderiv ℝ χ z domainS • C z (f z) := by
  unfold nativeHoferCRTestResidual
  rw [fderiv_fun_smul hχ hf]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,smul_sub]
  abel

theorem actual_native_hofer_CR_cutoff_L2_absorption
    (C : P→W→L[ℝ]W) (χ : P→ℝ) (f : P→W) (a b c d : ℝ)
    (hab : a≤b) (hcd : c≤d) (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hSupp : tsupport χ⊆Ioo a b×ˢIoo c d)
    (hC : ContinuousOn C (nativeHoferCRClosedRectangle a b c d))
    (hNear : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖C z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) :
    let w := fun z=>χ z • f z
    HasCompactSupport w ∧
      nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare w)≤
        4*nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare C w) := by
  let w := fun z=>χ z • f z
  have hSW : tsupport w⊆Ioo a b×ˢIoo c d := (tsupport_smul_subset_left χ f).trans hSupp
  have hW := native_hofer_CR_interior_test_support w a b c d hSW
  exact ⟨hW.1,actual_native_hofer_CR_rectangle_L2_perturbation_absorption C w a b c d hab hcd
    (hχ.smul hf) hW.2 hC hNear⟩

/-- Near the actual axis of the same genuine reflection, the
previously verified normal modulus supplies the uniform smallness
needed for the test estimate. The chosen source ball may depend on
the given reflected curve and estimates are restricted to enclosed
closed rectangles with support strictly inside their interiors. -/
theorem actual_native_hofer_reflected_coefficient_near_axis_test_L2
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    ∃ ρ>0,ball p ρ⊆U ∧
      (∀ z∈ball p ρ,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) ∧
      ∀ (a b c d : ℝ),a≤b→c≤d→nativeHoferCRClosedRectangle a b c d⊆ball p ρ→
        ∀ (w : P→W),ContDiff ℝ ∞ w→tsupport w⊆Ioo a b×ˢIoo c d→
          nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare w)≤
            4*nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare A w) := by
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  have hL := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨δ,hδ,k,hBall,_hLip,hMod⟩ :=
    actual_native_hofer_reflected_coefficient_linear_axis_modulus C v hU hC hStd hTrace hF hIm p hp hp₀
  have hk : 0<(k:ℝ)+1 := add_pos_of_nonneg_of_pos k.property zero_lt_one
  let ρ : ℝ := min (δ/2) ((1/4:ℝ)/((k:ℝ)+1))
  have hρ : 0<ρ := lt_min (half_pos hδ) (div_pos (by norm_num) hk)
  have hSub : ball p ρ⊆ball p δ :=
    ball_subset_ball ((min_le_left _ _).trans (half_le_self hδ.le))
  have hSM : ∀ z∈ball p ρ,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ) := by
    intro z hz
    have hDz : ‖z-p‖<ρ := by simpa only [mem_ball,dist_eq_norm] using hz
    have hAbs : |z.1|≤‖z-p‖ := by
      simpa only [Prod.fst_sub,hp₀,sub_zero,Real.norm_eq_abs] using norm_fst_le (z-p)
    have hN : ρ*((k:ℝ)+1)≤(1/4:ℝ) := (le_div_iff₀ hk).mp (min_le_right _ _)
    calc
      ‖A z-nativeHoferBoundaryStandardJ‖≤(k:ℝ)*|z.1| := hMod z (hSub hz)
      _≤((k:ℝ)+1)*ρ :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (hAbs.trans hDz.le) (abs_nonneg _) hk.le
      _≤(1/4:ℝ) := by simpa only [mul_comm] using hN
  refine ⟨ρ,hρ,hSub.trans hBall,hSM,?_⟩
  intro a b c d hab hcd hRect w hw hSW
  exact actual_native_hofer_CR_rectangle_L2_perturbation_absorption A w a b c d hab hcd hw
    (native_hofer_CR_interior_test_support w a b c d hSW).2
    (hL.continuous.mono (hRect.trans (hSub.trans hBall)))
    (fun z hz=>hSM z (hRect hz))

#print axioms native_hofer_CR_interior_test_support
#print axioms native_hofer_CR_test_cutoff_residual
#print axioms actual_native_hofer_CR_cutoff_L2_absorption
#print axioms actual_native_hofer_reflected_coefficient_near_axis_test_L2
end CannasHarness.Smooth.Ch11HoferNativeBoundary
