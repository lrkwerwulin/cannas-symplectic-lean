import CannasHarness.Chapter11HoferNativeCRVectorFiniteDifference

/-! A genuine uniform cutoff bound for the true vector difference
quotient, in an open convex source region with a Lipschitz matrix
coefficient. The energy is still an energy of first derivatives of
C¹ tests; we take no weak second derivative limit here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14900000
set_option synthInstance.maxHeartbeats 740000
noncomputable section
open Set Filter Metric MeasureTheory Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_cutoff_compact_value_bound (χ : P→ℝ)
    (hχ : Continuous χ) (hK : HasCompactSupport χ) :
    ∃ L≥0,∀ z,‖χ z‖≤L := by
  obtain ⟨m,hm⟩ := (show IsCompact (tsupport χ) from hK).bddAbove_image hχ.norm.continuousOn
  refine ⟨max m 0,le_max_right _ _,fun z=>?_⟩
  by_cases hz : z∈tsupport χ
  · exact (hm (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
    exact le_max_right _ _

/-- One bound works for every sufficiently small nonzero shift of
the actual direction e. It bounds the actual cutoff residual and
the squared four-coordinate L² energy in the original rectangle. -/
def NativeHoferCRUniformDifferenceCutoffEnergy
    (C : P→W→L[ℝ]W) (χ : P→ℝ) (f : P→W) (e : P) (a b c d : ℝ) : Prop :=
  ∃ B≥0,∃ δ>0,∀ h : ℝ,h≠0→‖h • e‖<δ→
    let w := fun z=>χ z • nativeHoferCRVectorDifference f e h z
    ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      (∀ z∈nativeHoferCRClosedRectangle a b c d,‖nativeHoferCRTestResidual C w z‖≤B) ∧
      nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare w)≤
        16*B^2*(nativeHoferCRRectMeasure a b c d).real univ

theorem actual_native_hofer_CR_uniform_difference_cutoff_energy
    (C : P→W→L[ℝ]W) (χ : P→ℝ) (f : P→W) {U : Set P} (hU : IsOpen U) (hConv : Convex ℝ U)
    (hχ : ContDiff ℝ 1 χ) (hf : ContDiffOn ℝ 1 f U) {K : NNReal} (hLip : LipschitzOnWith K C U)
    {M : ℝ} (hM : 0≤M) (hD : ∀ z∈U,‖fderiv ℝ f z‖≤M)
    (hCR : ∀ z∈U,fderiv ℝ f z domainT=C z (fderiv ℝ f z domainS))
    (a b c d : ℝ) (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (hS : tsupport χ⊆Ioo a b×ˢIoo c d)
    (hNear : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖C z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (e : P) :
    NativeHoferCRUniformDifferenceCutoffEnergy C χ f e a b c d := by
  let R := nativeHoferCRClosedRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  have hK : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hKχ : HasCompactSupport χ := (native_hofer_CR_interior_test_support χ a b c d hS).1
  obtain ⟨δ,hδ,hPad⟩ := hK.exists_thickening_subset_open hU hRect
  obtain ⟨L,hL,hVal⟩ := native_hofer_CR_cutoff_compact_value_bound χ hχ.continuous hKχ
  obtain ⟨D,hD₀,hDχ⟩ := native_hofer_CR_C1_compact_fderiv_bound χ hχ hKχ
  let Z := M*‖e‖
  let F := ((K:ℝ)*M)*‖e‖
  let B := L*F+D*Z+D*((5/4:ℝ)*Z)
  have hZ : 0≤Z := mul_nonneg hM (norm_nonneg e)
  have hF : 0≤F := mul_nonneg (mul_nonneg K.property hM) (norm_nonneg e)
  have hB : 0≤B := add_nonneg (add_nonneg (mul_nonneg hL hF) (mul_nonneg hD₀ hZ))
    (mul_nonneg hD₀ (mul_nonneg (by norm_num) hZ))
  unfold NativeHoferCRUniformDifferenceCutoffEnergy
  refine ⟨B,hB,δ,hδ,?_⟩
  intro h hh hs
  let V := nativeHoferCRShiftPairDomain U e h
  let q := nativeHoferCRVectorDifference f e h
  let w := fun z=>χ z • q z
  have hV : IsOpen V := native_hofer_CR_shift_pair_domain_isOpen hU e h
  have hRectV : R⊆V := by
    intro z hz
    refine ⟨hRect hz,hPad (mem_thickening_iff.mpr ⟨z,hz,?_⟩)⟩
    rw [dist_eq_norm,show (z+h • e)-z=h • e by abel]
    exact hs
  have hS' : tsupport χ⊆V := (hS.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).trans hRectV
  have hQ : ContDiffOn ℝ 1 q V := native_hofer_CR_vector_difference_C1 f hf e h
  have hw : ContDiff ℝ 1 w := native_hofer_CR_C1_cutoff_global χ q hV hχ hQ hS'
  have hSW : tsupport w⊆Ioo a b×ˢIoo c d := (tsupport_smul_subset_left χ q).trans hS
  have hWC : HasCompactSupport w := (native_hofer_CR_interior_test_support w a b c d hSW).1
  have hR (z : P) (hz : z∈R) : ‖nativeHoferCRTestResidual C w z‖≤B := by
    have hQd : DifferentiableAt ℝ q z :=
      ((hQ z (hRectV hz)).contDiffAt (hV.mem_nhds (hRectV hz))).differentiableAt one_ne_zero
    have hEq := native_hofer_CR_test_cutoff_residual C χ q z (hχ.differentiable one_ne_zero z) hQd
    obtain ⟨hq,hr⟩ := actual_native_hofer_CR_vector_difference_uniform_bounds C f hU hConv hf hLip hD hCR e hh (hRectV hz)
    have hCs : ‖C z‖≤(5/4:ℝ) := by
      have hA : C z=(C z-nativeHoferBoundaryStandardJ)+nativeHoferBoundaryStandardJ := by abel
      calc
        ‖C z‖=‖(C z-nativeHoferBoundaryStandardJ)+nativeHoferBoundaryStandardJ‖ := congrArg norm hA
        _≤‖C z-nativeHoferBoundaryStandardJ‖+‖(nativeHoferBoundaryStandardJ : W→L[ℝ]W)‖ :=
          norm_add_le _ _
        _≤(5/4:ℝ) := by linarith [hNear z hz,native_hofer_boundary_standard_J_norm_le (V:=P)]
    have hT : ‖fderiv ℝ χ z domainT‖≤D := by
      have ah := (fderiv ℝ χ z).le_opNorm domainT
      rw [native_hofer_CR_domain_basis_norm_one.2,mul_one] at ah
      exact ah.trans (hDχ z)
    have hS₁ : ‖fderiv ℝ χ z domainS‖≤D := by
      have ah := (fderiv ℝ χ z).le_opNorm domainS
      rw [native_hofer_CR_domain_basis_norm_one.1,mul_one] at ah
      exact ah.trans (hDχ z)
    have hValC : ‖C z (q z)‖≤(5/4:ℝ)*Z := ((C z).le_opNorm (q z)).trans
      (mul_le_mul hCs hq (norm_nonneg _) (by norm_num))
    have b₀ : ‖χ z • nativeHoferCRTestResidual C q z‖≤L*F := by
      rw [norm_smul]
      exact mul_le_mul (hVal z) hr (norm_nonneg _) hL
    have b₁ : ‖fderiv ℝ χ z domainT • q z‖≤D*Z := by
      rw [norm_smul]
      exact mul_le_mul hT hq (norm_nonneg _) hD₀
    have b₂ : ‖fderiv ℝ χ z domainS • C z (q z)‖≤D*((5/4:ℝ)*Z) := by
      rw [norm_smul]
      exact mul_le_mul hS₁ hValC (norm_nonneg _) hD₀
    change ‖nativeHoferCRTestResidual C (fun x=>χ x • q x) z‖≤B
    rw [hEq]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b₀ b₁)) b₂)
  refine ⟨hw,hWC,hR,?_⟩
  have hCC : ContinuousOn C R := hLip.continuousOn.mono hRect
  have hE := actual_native_hofer_CR_C1_compact_rectangle_L2_absorption C w a b c d hw hSW hCC hNear
  have hiF : Integrable (nativeHoferCRTestResidualSquare C w) μ :=
    native_hofer_CR_rectangle_integrable a b c d _ (native_hofer_CR_C1_test_residual_square_continuousOn C w hw hCC)
  have hiB : Integrable (fun _ : P=>4*B^2) μ := native_hofer_CR_rectangle_integrable a b c d _ continuousOn_const
  have hAe : ∀ᵐ z ∂μ,nativeHoferCRTestResidualSquare C w z≤4*B^2 := by
    filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hz
    let A := nativeHoferCRTestResidual C w z
    change nativeHoferCRCoordSquare A≤4*B^2
    have hg : ‖A‖^2≤B^2 :=
      (sq_le_sq₀ (norm_nonneg A) hB).mpr (hR z (native_hofer_CR_rectangle_subset_closed a b c d hz))
    exact (native_hofer_CR_four_coordinate_square_bounds A).2.trans
      (mul_le_mul_of_nonneg_left hg (by norm_num))
  have hEB := integral_mono_ae hiF hiB hAe
  calc
    _≤4*nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare C w) := hE
    _≤4*(∫ _ : P,4*B^2 ∂μ) := mul_le_mul_of_nonneg_left hEB (by norm_num)
    _=16*B^2*μ.real univ := by rw [integral_const,smul_eq_mul]; ring

#print axioms native_hofer_CR_cutoff_compact_value_bound
#print axioms actual_native_hofer_CR_uniform_difference_cutoff_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
