import CannasHarness.Chapter11HoferNativeCRAxisSplitFluxCancellation

/-! True weak derivative of C¹ branches with a matching cross-axis
trace. The representative is the literal derivative of each
branch on its own side (arbitrary choice of left trace at the axis).
The proof does not require cross-axis classical differentiability. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15800000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

def nativeHoferCRPiecewisePartial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l r : P→E) (v z : P) : E :=
  if z.1≤0 then fderiv ℝ l z v else fderiv ℝ r z v

private theorem native_hofer_CR_branch_cutoff_expand_partial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (l : P→E) {U : Set P} (hU : IsOpen U) (hl : ContDiffOn ℝ 1 l U)
    (a b c d : ℝ) (hR : nativeHoferCRClosedRectangle a b c d⊆U)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (v : P) :
    let μ := nativeHoferCRRectMeasure a b c d
    Integrable (fun z=>fderiv ℝ φ z v • l z) μ ∧
    Integrable (fun z=>φ z • (fderiv ℝ l z v)) μ ∧
    (∫ z,fderiv ℝ (fun x=>φ x • l x) z v ∂μ)=
      (∫ z,fderiv ℝ φ z v • l z ∂μ)+(∫ z,φ z • (fderiv ℝ l z v) ∂μ) := by
  let R := nativeHoferCRClosedRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  let A (z : P) := fderiv ℝ φ z v • l z
  let B (z : P) := φ z • (fderiv ℝ l z v)
  have hA : ContinuousOn A R := (native_hofer_CR_C1_partial_continuous φ hφ v).continuousOn.smul
    (hl.continuousOn.mono hR)
  have hDf : ContinuousOn (fun z=>fderiv ℝ l z v) R :=
    ((hl.continuousOn_fderiv_of_isOpen hU le_rfl).mono hR).clm_apply continuousOn_const
  have hB : ContinuousOn B R := hφ.continuous.continuousOn.smul hDf
  have iA : Integrable A μ := native_hofer_CR_rectangle_vector_integrable a b c d A hA
  have iB : Integrable B μ := native_hofer_CR_rectangle_vector_integrable a b c d B hB
  refine ⟨iA,iB,?_⟩
  have hEq : (fun z=>fderiv ℝ (fun x=>φ x • l x) z v)=ᵐ[μ] fun z=>A z+B z := by
    filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hz
    have hzU := hR (native_hofer_CR_rectangle_subset_closed a b c d hz)
    have hlz : DifferentiableAt ℝ l z := ((hl z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    change fderiv ℝ (fun w=>φ w • l w) z v=A z+B z
    rw [fderiv_fun_smul (hφ.differentiable one_ne_zero z) hlz]
    simp only [A,B,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,add_comm]
  rw [integral_congr_ae hEq,integral_add iA iB]

theorem native_hofer_CR_matching_branches_actual_weak_partial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f l r : P→E) {U : Set P} (hU : IsOpen U)
    (hl : ContDiffOn ℝ 1 l U) (hr : ContDiffOn ℝ 1 r U)
    (a b c d : ℝ) (ha : a≤0) (hb : 0≤b) (hcd : c≤d)
    (hRect : nativeHoferCRClosedRectangle a b c d⊆U)
    (hL : ∀ z∈nativeHoferCRClosedRectangle a b c d,z.1≤0→f z=l z)
    (hR : ∀ z∈nativeHoferCRClosedRectangle a b c d,0≤z.1→f z=r z)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆Ioo a b×ˢIoo c d)
    (v : P) (hv : v=domainS∨v=domainT) :
    let μ := nativeHoferCRRectMeasure a b c d
    let G := nativeHoferCRPiecewisePartial l r v
    Integrable (fun z=>φ z • G z) μ ∧ Integrable (fun z=>fderiv ℝ φ z v • f z) μ ∧
      (∫ z,φ z • G z ∂μ)=-(∫ z,fderiv ℝ φ z v • f z ∂μ) := by
  let R := nativeHoferCRClosedRectangle a b c d
  let A := nativeHoferCRClosedRectangle a 0 c d
  let B := nativeHoferCRClosedRectangle 0 b c d
  let μ := nativeHoferCRRectMeasure a b c d
  let μL := nativeHoferCRRectMeasure a 0 c d
  let μR := nativeHoferCRRectMeasure 0 b c d
  let X (z : P) := fderiv ℝ φ z v • f z
  let Y (z : P) := φ z • nativeHoferCRPiecewisePartial l r v z
  let XL (z : P) := fderiv ℝ φ z v • l z
  let XR (z : P) := fderiv ℝ φ z v • r z
  let YL (z : P) := φ z • (fderiv ℝ l z v)
  let YR (z : P) := φ z • (fderiv ℝ r z v)
  let wL (z : P) := φ z • l z
  let wR (z : P) := φ z • r z
  have hlR : A⊆R := Set.prod_mono (Icc_subset_Icc le_rfl hb) subset_rfl
  have hrR : B⊆R := Set.prod_mono (Icc_subset_Icc ha le_rfl) subset_rfl
  obtain ⟨iXL,iYL,hEL⟩ := native_hofer_CR_branch_cutoff_expand_partial l hU hl a 0 c d (hlR.trans hRect) φ hφ v
  obtain ⟨iXR,iYR,hER⟩ := native_hofer_CR_branch_cutoff_expand_partial r hU hr 0 b c d (hrR.trans hRect) φ hφ v
  have hSplitX : Integrable X μ ∧ (∫ z,X z ∂μ)=(∫ z,XL z ∂μL)+(∫ z,XR z ∂μR) := by
    apply native_hofer_CR_cross_axis_integral_split X XL XR a b c d ha hb ?_ ?_ iXL iXR
    · intro z hz
      have hzR := hlR (native_hofer_CR_rectangle_subset_closed a 0 c d hz)
      change fderiv ℝ φ z v • f z=fderiv ℝ φ z v • l z
      rw [hL z hzR hz.1.2]
    · intro z hz
      have hzR := hrR (native_hofer_CR_rectangle_subset_closed 0 b c d hz)
      change fderiv ℝ φ z v • f z=fderiv ℝ φ z v • r z
      rw [hR z hzR hz.1.1.le]
  have hSplitY : Integrable Y μ ∧ (∫ z,Y z ∂μ)=(∫ z,YL z ∂μL)+(∫ z,YR z ∂μR) := by
    apply native_hofer_CR_cross_axis_integral_split Y YL YR a b c d ha hb ?_ ?_ iYL iYR
    · intro z hz
      change φ z • (if z.1≤0 then fderiv ℝ l z v else fderiv ℝ r z v)=_
      rw [if_pos hz.1.2]
    · intro z hz
      change φ z • (if z.1≤0 then fderiv ℝ l z v else fderiv ℝ r z v)=_
      rw [if_neg (not_le.mpr hz.1.1)]
  have hFace := (native_hofer_CR_interior_test_support φ a b c d hS).2
  have hLface : NativeHoferCRTestZeroFaces wL a b c d :=
    ⟨fun t ht=>by simp only [wL,hFace.left t ht,zero_smul],
     fun t ht=>by simp only [wL,hFace.right t ht,zero_smul],
     fun s hs=>by simp only [wL,hFace.lower s hs,zero_smul],
     fun s hs=>by simp only [wL,hFace.upper s hs,zero_smul]⟩
  have hRface : NativeHoferCRTestZeroFaces wR a b c d :=
    ⟨fun t ht=>by simp only [wR,hFace.left t ht,zero_smul],
     fun t ht=>by simp only [wR,hFace.right t ht,zero_smul],
     fun s hs=>by simp only [wR,hFace.lower s hs,zero_smul],
     fun s hs=>by simp only [wR,hFace.upper s hs,zero_smul]⟩
  have hTrace (t : ℝ) (ht : t∈Icc c d) : wL (0,t)=wR (0,t) := by
    have hz : ((0,t):P)∈R := ⟨⟨ha,hb⟩,ht⟩
    have h := (hL (0,t) hz le_rfl).symm.trans (hR (0,t) hz le_rfl)
    exact congrArg (fun x=>φ (0,t) • x) h
  have hFlux := native_hofer_CR_cross_axis_matching_faces_flux_cancels wL wR hU
    (hφ.contDiffOn.smul hl) (hφ.contDiffOn.smul hr) a b c d ha hb hcd hRect hLface hRface hTrace v hv
  change (∫ z,fderiv ℝ (fun x=>φ x • l x) z v ∂μL)
    +(∫ z,fderiv ℝ (fun x=>φ x • r x) z v ∂μR)=0 at hFlux
  rw [hEL,hER] at hFlux
  refine ⟨hSplitY.1,hSplitX.1,?_⟩
  change (∫ z,Y z ∂μ)=-(∫ z,X z ∂μ)
  rw [hSplitY.2,hSplitX.2]
  apply eq_neg_of_add_eq_zero_left
  change ((∫ z,YL z ∂μL)+(∫ z,YR z ∂μR))+((∫ z,XL z ∂μL)+(∫ z,XR z ∂μR))=0
  calc
    _=((∫ z,XL z ∂μL)+(∫ z,YL z ∂μL))+((∫ z,XR z ∂μR)+(∫ z,YR z ∂μR)) := by abel
    _=0 := hFlux
#print axioms native_hofer_CR_matching_branches_actual_weak_partial
end CannasHarness.Smooth.Ch11HoferNativeBoundary
