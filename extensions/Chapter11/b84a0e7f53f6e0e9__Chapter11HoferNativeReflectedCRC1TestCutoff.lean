import CannasHarness.Chapter11HoferNativeCRC1EnergyAbsorption

/-! Actual C¹ cutoff of a given curve. Compactly supported cutoffs
produce a global C¹ test even when the curve was only C¹ on the
open source. One linear energy bound, with its actual cutoff error,
is stronger than a smooth-test estimate but not higher regularity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 740000
noncomputable section
open Set Filter Metric MeasureTheory Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_C1_cutoff_global
    (χ : P→ℝ) (f : P→W) {U : Set P} (hU : IsOpen U)
    (hχ : ContDiff ℝ 1 χ) (hf : ContDiffOn ℝ 1 f U) (hS : tsupport χ⊆U) :
    ContDiff ℝ 1 (fun z=>χ z • f z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈U
  · exact (hχ.contDiffAt).smul ((hf z hz).contDiffAt (hU.mem_nhds hz))
  · have hs : z∉tsupport χ := fun h=>hz (hS h)
    have hOpen : (tsupport χ)ᶜ∈𝓝 z := (isClosed_tsupport χ).isOpen_compl.mem_nhds hs
    have he : (fun x=>χ x • f x)=ᶠ[𝓝 z] (fun _ : P=>(0:W)) := by
      filter_upwards [hOpen] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : P=>(0:W)) z).congr_of_eventuallyEq he

def nativeHoferCRTestCutoffError (C : P→W→L[ℝ]W) (χ : P→ℝ) (f : P→W) (z : P) : W :=
  fderiv ℝ χ z domainT • f z-fderiv ℝ χ z domainS • C z (f z)

/-- A single C¹ cutoff energy bound for an actual solution of the
given first-order equation on its real neighborhood. The right
side is the literal cutoff error, not an assumed smooth forcing. -/
theorem actual_native_hofer_CR_C1_curve_cutoff_single_L2
    (C : P→W→L[ℝ]W) (χ : P→ℝ) (f : P→W) {U : Set P} (hU : IsOpen U)
    (hχ : ContDiff ℝ 1 χ) (hf : ContDiffOn ℝ 1 f U)
    (hEq : ∀ z∈U,nativeHoferCRTestResidual C f z=0)
    (a b c d : ℝ) (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (hS : tsupport χ⊆Ioo a b×ˢIoo c d)
    (hC : ContinuousOn C (nativeHoferCRClosedRectangle a b c d))
    (hNear : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖C z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) :
    let w := fun z=>χ z • f z
    ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare w)≤
        4*nativeHoferCRRectIntegral a b c d (fun z=>nativeHoferCRCoordSquare (nativeHoferCRTestCutoffError C χ f z)) := by
  let w := fun z=>χ z • f z
  have hIntToU : Ioo a b×ˢIoo c d⊆U :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hRect
  have hw : ContDiff ℝ 1 w := native_hofer_CR_C1_cutoff_global χ f hU hχ hf (hS.trans hIntToU)
  have hSW : tsupport w⊆Ioo a b×ˢIoo c d := (tsupport_smul_subset_left χ f).trans hS
  have hBound := actual_native_hofer_CR_C1_compact_rectangle_L2_absorption C w a b c d hw hSW hC hNear
  let E := fun z=>nativeHoferCRCoordSquare (nativeHoferCRTestCutoffError C χ f z)
  have he : nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare C w)=
      nativeHoferCRRectIntegral a b c d E := by
    unfold nativeHoferCRRectIntegral
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hz
    have hzU := hRect (native_hofer_CR_rectangle_subset_closed a b c d hz)
    have hdf : DifferentiableAt ℝ f z := ((hf z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    change nativeHoferCRCoordSquare (nativeHoferCRTestResidual C (fun x=>χ x • f x) z)=
      nativeHoferCRCoordSquare (nativeHoferCRTestCutoffError C χ f z)
    rw [native_hofer_CR_test_cutoff_residual C χ f z (hχ.differentiable one_ne_zero z) hdf,
      hEq z hzU,smul_zero,zero_add]
    rfl
  exact ⟨hw,(native_hofer_CR_interior_test_support w a b c d hSW).1,he ▸ hBound⟩

/-- Use the same exact reflected coefficient and equation. Shrink a
ball about the axis for this given curve, then apply the actual C¹
cutoff estimate on each enclosed rectangle. There is no assertion
of an elliptic gain or uniform bounds over a sequence of curves. -/
theorem actual_native_hofer_reflected_C1_curve_near_axis_cutoff_L2
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let f := nativeHoferEvenOddExtension v
    ∃ ρ>0,ball p ρ⊆U ∧
      ∀ (a b c d : ℝ),nativeHoferCRClosedRectangle a b c d⊆ball p ρ→
        ∀ (χ : P→ℝ),ContDiff ℝ 1 χ→tsupport χ⊆Ioo a b×ˢIoo c d→
          let w := fun z=>χ z • f z
          ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
            nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare w)≤
              4*nativeHoferCRRectIntegral a b c d
                (fun z=>nativeHoferCRCoordSquare (nativeHoferCRTestCutoffError A χ f z)) := by
  let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  let f := nativeHoferEvenOddExtension v
  have hL := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨ρ,hρ,hBall,hSmall,_hPrior⟩ :=
    actual_native_hofer_reflected_coefficient_near_axis_test_L2 C v hU hC hStd hTrace hF hIm p hp hp₀
  have hEq (z : P) (hz : z∈U) : nativeHoferCRTestResidual A f z=0 := sub_eq_zero.mpr (hCR z hz)
  refine ⟨ρ,hρ,hBall,?_⟩
  intro a b c d hRect χ hχ hS
  exact actual_native_hofer_CR_C1_curve_cutoff_single_L2 A χ f hU hχ hF hEq a b c d
    (hRect.trans hBall) hS (hL.continuous.mono (hRect.trans hBall)) (fun z hz=>hSmall z (hRect hz))

#print axioms native_hofer_CR_C1_cutoff_global
#print axioms actual_native_hofer_CR_C1_curve_cutoff_single_L2
#print axioms actual_native_hofer_reflected_C1_curve_near_axis_cutoff_L2
end CannasHarness.Smooth.Ch11HoferNativeBoundary
