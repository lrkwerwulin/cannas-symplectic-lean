import CannasHarness.Chapter11HoferNativeCRC1RectangleJacobian

/-! C¹ compact tests in the same native four-coordinate CR energy.
Only the first-order integral cancellation is changed from the
smooth-test theorem; the operator norm comparison and absorption
are its literal previously checked pointwise inequality. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14200000
set_option synthInstance.maxHeartbeats 730000
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_tsupport_comp_zero
    {Y Z : Type*} [Zero Y] [Zero Z] (f : P→Y) (g : Y→Z) (hg : g 0=0) :
    tsupport (g∘f)⊆tsupport f := by
  apply closure_mono
  intro z hz
  change g (f z)≠0 at hz
  change f z≠0
  intro h
  rw [h,hg] at hz
  exact hz rfl

theorem native_hofer_CR_C1_test_gradient_square_continuous (f : P→W) (hf : ContDiff ℝ 1 f) :
    Continuous (nativeHoferCRTestGradientSquare f) :=
  (native_hofer_CR_coord_square_continuous.comp
    (native_hofer_CR_C1_partial_continuous f hf domainS)).add
    (native_hofer_CR_coord_square_continuous.comp (native_hofer_CR_C1_partial_continuous f hf domainT))

theorem native_hofer_CR_C1_test_residual_square_continuousOn (C : P→W→L[ℝ]W) (f : P→W)
    (hf : ContDiff ℝ 1 f) {U : Set P} (hC : ContinuousOn C U) :
    ContinuousOn (nativeHoferCRTestResidualSquare C f) U :=
  native_hofer_CR_coord_square_continuous.comp_continuousOn
    ((native_hofer_CR_C1_partial_continuous f hf domainT).continuousOn.sub
      (hC.clm_apply (native_hofer_CR_C1_partial_continuous f hf domainS).continuousOn))

theorem native_hofer_CR_C1_test_jacobian_continuous
    (u v : P→ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Continuous (nativeHoferCRTestJacobian u v) :=
  ((native_hofer_CR_C1_partial_continuous u hu domainS).mul
    (native_hofer_CR_C1_partial_continuous v hv domainT)).sub
    ((native_hofer_CR_C1_partial_continuous u hu domainT).mul
      (native_hofer_CR_C1_partial_continuous v hv domainS))

theorem actual_native_hofer_standard_CR_C1_compact_rectangle_energy_identity
    (f : P→W) (hf : ContDiff ℝ 1 f) (a b c d : ℝ)
    (hSupp : tsupport f⊆Ioo a b×ˢIoo c d) :
    nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare (fun _=>nativeHoferBoundaryStandardJ) f)=
      nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare f) := by
  let x₀ : P→ℝ := fun z=>(f z).1.1
  let x₁ : P→ℝ := fun z=>(f z).1.2
  let y₀ : P→ℝ := fun z=>(f z).2.1
  let y₁ : P→ℝ := fun z=>(f z).2.2
  have hx₀ : ContDiff ℝ 1 x₀ := hf.fst.fst
  have hx₁ : ContDiff ℝ 1 x₁ := hf.fst.snd
  have hy₀ : ContDiff ℝ 1 y₀ := hf.snd.fst
  have hy₁ : ContDiff ℝ 1 y₁ := hf.snd.snd
  have hsx₀ : tsupport x₀⊆Ioo a b×ˢIoo c d :=
    (native_hofer_CR_tsupport_comp_zero f (fun z=>z.1.1) rfl).trans hSupp
  have hsx₁ : tsupport x₁⊆Ioo a b×ˢIoo c d :=
    (native_hofer_CR_tsupport_comp_zero f (fun z=>z.1.2) rfl).trans hSupp
  have hsy₀ : tsupport y₀⊆Ioo a b×ˢIoo c d :=
    (native_hofer_CR_tsupport_comp_zero f (fun z=>z.2.1) rfl).trans hSupp
  have hsy₁ : tsupport y₁⊆Ioo a b×ˢIoo c d :=
    (native_hofer_CR_tsupport_comp_zero f (fun z=>z.2.2) rfl).trans hSupp
  have hd := hf.differentiable one_ne_zero
  have dX₀ (z e : P) : fderiv ℝ x₀ z e=(fderiv ℝ f z e).1.1 :=
    congrArg (fun A : P→L[ℝ]ℝ=>A e) (hd z).hasFDerivAt.fst.fst.fderiv
  have dX₁ (z e : P) : fderiv ℝ x₁ z e=(fderiv ℝ f z e).1.2 :=
    congrArg (fun A : P→L[ℝ]ℝ=>A e) (hd z).hasFDerivAt.fst.snd.fderiv
  have dY₀ (z e : P) : fderiv ℝ y₀ z e=(fderiv ℝ f z e).2.1 :=
    congrArg (fun A : P→L[ℝ]ℝ=>A e) (hd z).hasFDerivAt.snd.fst.fderiv
  have dY₁ (z e : P) : fderiv ℝ y₁ z e=(fderiv ℝ f z e).2.2 :=
    congrArg (fun A : P→L[ℝ]ℝ=>A e) (hd z).hasFDerivAt.snd.snd.fderiv
  let G := nativeHoferCRTestGradientSquare f
  let X : P→ℝ := fun z=>nativeHoferCRTestJacobian x₀ y₀ z+nativeHoferCRTestJacobian x₁ y₁ z
  have hx (z : P) : X z=nativeHoferCRTestCross (fderiv ℝ f z domainS) (fderiv ℝ f z domainT) := by
    simp only [X,nativeHoferCRTestJacobian,dX₀,dX₁,dY₀,dY₁,nativeHoferCRTestCross]
  have hPoint (z : P) :
      nativeHoferCRTestResidualSquare (fun _=>nativeHoferBoundaryStandardJ) f z=G z-2*X z := by
    rw [hx]
    exact native_hofer_CR_standard_square_expansion _ _
  have iG : Integrable G (nativeHoferCRRectMeasure a b c d) :=
    native_hofer_CR_rectangle_integrable a b c d G
      (native_hofer_CR_C1_test_gradient_square_continuous f hf).continuousOn
  have iX₀ : Integrable (nativeHoferCRTestJacobian x₀ y₀) (nativeHoferCRRectMeasure a b c d) :=
    native_hofer_CR_rectangle_integrable a b c d _
      (native_hofer_CR_C1_test_jacobian_continuous x₀ y₀ hx₀ hy₀).continuousOn
  have iX₁ : Integrable (nativeHoferCRTestJacobian x₁ y₁) (nativeHoferCRRectMeasure a b c d) :=
    native_hofer_CR_rectangle_integrable a b c d _
      (native_hofer_CR_C1_test_jacobian_continuous x₁ y₁ hx₁ hy₁).continuousOn
  have iX : Integrable X (nativeHoferCRRectMeasure a b c d) := iX₀.add iX₁
  have hX : nativeHoferCRRectIntegral a b c d X=0 := by
    change (∫ z, (nativeHoferCRTestJacobian x₀ y₀ z+nativeHoferCRTestJacobian x₁ y₁ z)
      ∂nativeHoferCRRectMeasure a b c d)=0
    rw [integral_add iX₀ iX₁]
    change nativeHoferCRRectIntegral a b c d (nativeHoferCRTestJacobian x₀ y₀)+
      nativeHoferCRRectIntegral a b c d (nativeHoferCRTestJacobian x₁ y₁)=0
    rw [actual_native_hofer_CR_C1_test_jacobian_integral_zero x₀ y₀ hx₀ hy₀ a b c d hsx₀ hsy₀,
      actual_native_hofer_CR_C1_test_jacobian_integral_zero x₁ y₁ hx₁ hy₁ a b c d hsx₁ hsy₁,add_zero]
  rw [funext hPoint]
  unfold nativeHoferCRRectIntegral
  rw [integral_sub iG (iX.const_mul 2),integral_const_mul]
  change (∫ z,G z ∂nativeHoferCRRectMeasure a b c d)-2*nativeHoferCRRectIntegral a b c d X=_
  rw [hX,mul_zero,sub_zero]

/-- The same quarter-smallness inequality applies to genuine C¹
compact tests, with the identical factor four in squared energies. -/
theorem actual_native_hofer_CR_C1_compact_rectangle_L2_absorption
    (C : P→W→L[ℝ]W) (f : P→W) (a b c d : ℝ)
    (hf : ContDiff ℝ 1 f) (hSupp : tsupport f⊆Ioo a b×ˢIoo c d)
    (hC : ContinuousOn C (nativeHoferCRClosedRectangle a b c d))
    (hNear : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖C z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) :
    nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare f)≤
      4*nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare C f) := by
  let μ := nativeHoferCRRectMeasure a b c d
  let G := nativeHoferCRTestGradientSquare f
  let F := nativeHoferCRTestResidualSquare C f
  let H := nativeHoferCRTestResidualSquare (fun _=>nativeHoferBoundaryStandardJ) f
  have iG : Integrable G μ := native_hofer_CR_rectangle_integrable a b c d G
    (native_hofer_CR_C1_test_gradient_square_continuous f hf).continuousOn
  have iF : Integrable F μ := native_hofer_CR_rectangle_integrable a b c d F
    (native_hofer_CR_C1_test_residual_square_continuousOn C f hf hC)
  have iH : Integrable H μ := native_hofer_CR_rectangle_integrable a b c d H
    (native_hofer_CR_C1_test_residual_square_continuousOn _ f hf continuousOn_const)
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
    actual_native_hofer_standard_CR_C1_compact_rectangle_energy_identity f hf a b c d hSupp
  rw [hE] at h
  change nativeHoferCRRectIntegral a b c d G≤4*nativeHoferCRRectIntegral a b c d F
  linarith

#print axioms actual_native_hofer_standard_CR_C1_compact_rectangle_energy_identity
#print axioms actual_native_hofer_CR_C1_compact_rectangle_L2_absorption
end CannasHarness.Smooth.Ch11HoferNativeBoundary
