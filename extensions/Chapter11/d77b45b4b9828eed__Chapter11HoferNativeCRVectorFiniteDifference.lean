import CannasHarness.Chapter11HoferNativeReflectedCRC1TestCutoff

/-! The actual vector difference quotient of the given native C¹
solution. Its exact first-order residual is the coefficient
difference times the shifted true derivative. No derivative of
the coefficient or second derivative of the solution is taken. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 680000
noncomputable section
open Set Metric Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

def nativeHoferCRVectorDifference (f : P→W) (e : P) (h : ℝ) (z : P) : W :=
  h⁻¹ • (f (z+h • e)-f z)

def nativeHoferCRShiftPairDomain (U : Set P) (e : P) (h : ℝ) : Set P :=
  U∩(fun z=>z+h • e) ⁻¹' U

theorem native_hofer_CR_shift_pair_domain_isOpen {U : Set P} (hU : IsOpen U) (e : P) (h : ℝ) :
    IsOpen (nativeHoferCRShiftPairDomain U e h) :=
  hU.inter (hU.preimage (continuous_id.add continuous_const))

theorem native_hofer_CR_vector_difference_C1
    (f : P→W) {U : Set P} (hf : ContDiffOn ℝ 1 f U) (e : P) (h : ℝ) :
    ContDiffOn ℝ 1 (nativeHoferCRVectorDifference f e h) (nativeHoferCRShiftPairDomain U e h) :=
  (contDiffOn_const (c:=h⁻¹)).smul (((hf.comp
    ((contDiff_id.add contDiff_const : ContDiff ℝ 1 (fun z : P=>z+h • e)).contDiffOn)
    (fun _ hz=>hz.2))).sub (hf.mono inter_subset_left))

theorem native_hofer_CR_domain_basis_norm_one : ‖domainS‖=1 ∧ ‖domainT‖=1 := by
  simp [domainS,domainT]

theorem native_hofer_CR_vector_difference_fderiv
    (f : P→W) (e : P) (h : ℝ) (z : P)
    (h₀ : DifferentiableAt ℝ f z) (h₁ : DifferentiableAt ℝ f (z+h • e)) :
    fderiv ℝ (nativeHoferCRVectorDifference f e h) z=
      h⁻¹ • (fderiv ℝ f (z+h • e)-fderiv ℝ f z) := by
  have hArg : HasFDerivAt (fun w : P=>w+h • e) (ContinuousLinearMap.id ℝ P) z :=
    (hasFDerivAt_id z).add_const (h • e)
  have hF : HasFDerivAt (fun w=>f (w+h • e)) (fderiv ℝ f (z+h • e)) z := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using h₁.hasFDerivAt.comp z hArg
  exact ((hF.sub h₀.hasFDerivAt).const_smul h⁻¹).fderiv

theorem actual_native_hofer_CR_vector_difference_residual_eq
    (C : P→W→L[ℝ]W) (f : P→W) (e : P) (h : ℝ) (z : P)
    (h₀ : DifferentiableAt ℝ f z) (h₁ : DifferentiableAt ℝ f (z+h • e))
    (hCR₀ : fderiv ℝ f z domainT=C z (fderiv ℝ f z domainS))
    (hCR₁ : fderiv ℝ f (z+h • e) domainT=C (z+h • e) (fderiv ℝ f (z+h • e) domainS)) :
    nativeHoferCRTestResidual C (nativeHoferCRVectorDifference f e h) z=
      h⁻¹ • ((C (z+h • e)-C z) (fderiv ℝ f (z+h • e) domainS)) := by
  unfold nativeHoferCRTestResidual
  rw [native_hofer_CR_vector_difference_fderiv f e h z h₀ h₁]
  simp only [smul_apply,sub_apply,map_smul,map_sub,hCR₀,hCR₁,smul_sub]
  abel

private theorem native_hofer_CR_step_norm_cancel
    (h : ℝ) (hh : h≠0) (e : P) (x : W) (A : ℝ) (hX : ‖x‖≤A*‖h • e‖) :
    ‖h⁻¹ • x‖≤A*‖e‖ := by
  rw [norm_smul,norm_inv]
  calc
    _ ≤ ‖h‖⁻¹ * (A*‖h • e‖) := mul_le_mul_of_nonneg_left hX (inv_nonneg.mpr (norm_nonneg _))
    _ = A*‖e‖ := by rw [norm_smul]; field_simp [norm_ne_zero_iff.mpr hh]

/-- One uniform zeroth-order bound for the quotient, and one uniform
bound for its true first-order residual, from the same coefficient
Lipschitz constant and the given region's actual first derivative bound. -/
theorem actual_native_hofer_CR_vector_difference_uniform_bounds
    (C : P→W→L[ℝ]W) (f : P→W) {U : Set P} (hU : IsOpen U) (hConv : Convex ℝ U)
    (hf : ContDiffOn ℝ 1 f U) {K : NNReal} (hLip : LipschitzOnWith K C U) {M : ℝ}
    (hD : ∀ y∈U,‖fderiv ℝ f y‖≤M)
    (hCR : ∀ y∈U,fderiv ℝ f y domainT=C y (fderiv ℝ f y domainS))
    (e : P) {h : ℝ} (hh : h≠0) {z : P} (hz : z∈nativeHoferCRShiftPairDomain U e h) :
    ‖nativeHoferCRVectorDifference f e h z‖≤M*‖e‖ ∧
    ‖nativeHoferCRTestResidual C (nativeHoferCRVectorDifference f e h) z‖≤((K:ℝ)*M)*‖e‖ := by
  have hz₀ : z∈U := hz.1
  have hz₁ : z+h • e∈U := hz.2
  have hDiff (y : P) (hy : y∈U) : DifferentiableAt ℝ f y :=
    ((hf y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hShift : (z+h • e)-z=h • e := by abel
  have hb : ‖f (z+h • e)-f z‖≤M*‖h • e‖ := by
    have hQ := Convex.norm_image_sub_le_of_norm_fderiv_le hDiff hD hConv hz₀ hz₁
    simpa only [hShift] using hQ
  refine ⟨native_hofer_CR_step_norm_cancel h hh e _ M hb,?_⟩
  have hdC : ‖C (z+h • e)-C z‖≤(K:ℝ)*‖h • e‖ := by
    have hh' := hLip.dist_le_mul (z+h • e) hz₁ z hz₀
    simpa only [dist_eq_norm,hShift] using hh'
  have hDS : ‖fderiv ℝ f (z+h • e) domainS‖≤M := by
    have hh' := (fderiv ℝ f (z+h • e)).le_opNorm domainS
    rw [native_hofer_CR_domain_basis_norm_one.1,mul_one] at hh'
    exact hh'.trans (hD _ hz₁)
  let A := C (z+h • e)-C z
  let q := fderiv ℝ f (z+h • e) domainS
  have hA : ‖A q‖≤((K:ℝ)*M)*‖h • e‖ := by
    calc
      ‖A q‖≤‖A‖*‖q‖ := A.le_opNorm q
      _≤((K:ℝ)*‖h • e‖)*M :=
        mul_le_mul hdC hDS (norm_nonneg q) (mul_nonneg K.property (norm_nonneg _))
      _=((K:ℝ)*M)*‖h • e‖ := by ring
  rw [actual_native_hofer_CR_vector_difference_residual_eq C f e h z
    (hDiff z hz₀) (hDiff _ hz₁) (hCR z hz₀) (hCR _ hz₁)]
  exact native_hofer_CR_step_norm_cancel h hh e (A q) ((K:ℝ)*M) hA

#print axioms native_hofer_CR_vector_difference_C1
#print axioms actual_native_hofer_CR_vector_difference_residual_eq
#print axioms actual_native_hofer_CR_vector_difference_uniform_bounds
end CannasHarness.Smooth.Ch11HoferNativeBoundary
