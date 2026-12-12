import CannasHarness.Chapter11HoferNativeStandardRealBoundaryReflection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Independent complex-differentiable form of the standard real
boundary reflection, using only the pinned elementary real/complex
coordinate equivalence and genuine derivative of the reflected
map. It does not import Morera or power-series regularity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8800000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
open Set Function Complex
open scoped ContDiff Topology ComplexConjugate
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def nativeHoferComplexComponent (l : V→L[ℝ]ℝ) : (V×V)→L[ℝ]ℂ :=
  (Complex.equivRealProdCLM.symm : P→L[ℝ]ℂ).comp
    ((l.comp (ContinuousLinearMap.fst ℝ V V)).prod (l.comp (ContinuousLinearMap.snd ℝ V V)))

theorem native_hofer_complex_component_standard_J (l : V→L[ℝ]ℝ) (w : V×V) :
    nativeHoferComplexComponent l (nativeHoferBoundaryStandardJ w)=
      Complex.I*nativeHoferComplexComponent l w := by
  change Complex.equivRealProdCLM.symm (l (-w.2),l w.1)=Complex.I*Complex.equivRealProdCLM.symm (l w.1,l w.2)
  rw [map_neg,Complex.equivRealProdCLM_symm_apply,Complex.equivRealProdCLM_symm_apply]
  push_cast
  linear_combination -((l w.2:ℝ):ℂ)*Complex.I_mul_I

theorem native_hofer_complex_component_conjugates (l : V→L[ℝ]ℝ) (w : V×V) :
    nativeHoferComplexComponent l (nativeHoferTargetConjugation w)=conj (nativeHoferComplexComponent l w) := by
  change Complex.equivRealProdCLM.symm (l w.1,l (-w.2))=conj (Complex.equivRealProdCLM.symm (l w.1,l w.2))
  rw [map_neg]
  apply Complex.ext <;> simp

theorem native_hofer_complex_left_mirror (z : ℂ) :
    CE (-conj z)=nativeHoferSourceMirror (CE z) := by
  rw [native_hofer_source_mirror_apply]
  apply Prod.ext <;> simp

private theorem real_clm_CR_is_complex_multiplication (A : ℂ→L[ℝ]ℂ)
    (hA : A Complex.I=Complex.I*A 1) (z : ℂ) : A z=z*A 1 := by
  have h : z.re • (1:ℂ)+z.im • Complex.I=z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  calc
    _=A (z.re • (1:ℂ)+z.im • Complex.I) := congrArg A h.symm
    _=(z.re:ℂ)*A 1+(z.im:ℂ)*(Complex.I*A 1) := by
      rw [map_add,map_smul,map_smul,hA,Complex.real_smul,Complex.real_smul]
    _=z*A 1 := by linear_combination (A 1)*(Complex.re_add_im z)

/-- Any genuine complex coordinate component of a real map satisfying
the standard equation is actually complex differentiable. -/
theorem actual_native_hofer_standard_CR_component_differentiableAt
    (l : V→L[ℝ]ℝ) (v : P→V×V) (z : ℂ)
    (hv : DifferentiableAt ℝ v (CE z))
    (hCR : fderiv ℝ v (CE z) domainT=nativeHoferBoundaryStandardJ (fderiv ℝ v (CE z) domainS)) :
    DifferentiableAt ℂ (fun w=>nativeHoferComplexComponent l (v (CE w))) z := by
  let E : ℂ→L[ℝ]P := CE
  let D := fderiv ℝ v (CE z)
  let Q := nativeHoferComplexComponent l
  let A : ℂ→L[ℝ]ℂ := Q.comp (D.comp E)
  have hvD : HasFDerivAt v D (E z) := hv.hasFDerivAt
  have hve : HasFDerivAt (v∘E) (D.comp E) z := hvD.comp z E.hasFDerivAt
  have hA : HasFDerivAt (fun w=>Q (v (E w))) A z := Q.hasFDerivAt.comp z hve
  have hI : A Complex.I=Complex.I*A 1 := by
    change Q (D domainT)=Complex.I*Q (D domainS)
    rw [show D domainT=nativeHoferBoundaryStandardJ (D domainS) from hCR]
    exact native_hofer_complex_component_standard_J l (D domainS)
  let B : ℂ→L[ℂ]ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight (A 1)
  have hBA : B.restrictScalars ℝ=A := by
    apply ContinuousLinearMap.ext
    intro w
    change w*A 1=A w
    exact (real_clm_CR_is_complex_multiplication A hI w).symm
  exact (hasFDerivAt_of_restrictScalars ℝ hA hBA).differentiableAt

/-- A holomorphic reflected component on the actual open complex
domain. This is the closed-C¹ input version of standard real
boundary reflection, not a continuous-only reflection theorem. -/
theorem actual_native_hofer_holomorphic_real_boundary_reflection
    (l : V→L[ℝ]ℝ) (v : P→V×V) {U : Set P} (hU : IsOpen U)
    (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hC1 : ContDiffOn ℝ 1 v (U∩nativeHoferCRClosedLeft))
    (hCR : ∀ z∈U∩nativeHoferCROpenLeft,fderiv ℝ v z domainT=nativeHoferBoundaryStandardJ (fderiv ℝ v z domainS)) :
    let Q := nativeHoferComplexComponent l
    let g := fun z : ℂ=>Q (nativeHoferEvenOddExtension v (CE z))
    IsOpen (CE ⁻¹' U) ∧ DifferentiableOn ℂ g (CE ⁻¹' U) ∧
      EqOn g (fun z=>Q (v (CE z))) (CE ⁻¹' (U∩nativeHoferCRClosedLeft)) ∧
      ∀ z∈CE ⁻¹' U,g (-conj z)=conj (g z) := by
  obtain ⟨hSmooth,hLeft,hParity,_,_,hCurl⟩ := actual_native_hofer_standard_real_boundary_reflection
    v hU hMirror hTrace hC1 hCR
  refine ⟨hU.preimage Complex.equivRealProdCLM.continuous,fun z hz=>?_,fun _ hz=>congrArg _ (hLeft hz),fun z hz=>?_⟩
  · have hDz := ((hSmooth _ hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    exact (actual_native_hofer_standard_CR_component_differentiableAt l (nativeHoferEvenOddExtension v) z
      hDz (hCurl _ hz)).differentiableWithinAt
  · change nativeHoferComplexComponent l (nativeHoferEvenOddExtension v (CE (-conj z)))=_
    rw [native_hofer_complex_left_mirror,hParity (CE z) hz,native_hofer_complex_component_conjugates]

#print axioms native_hofer_complex_component_standard_J
#print axioms native_hofer_complex_component_conjugates
#print axioms native_hofer_complex_left_mirror
#print axioms actual_native_hofer_standard_CR_component_differentiableAt
#print axioms actual_native_hofer_holomorphic_real_boundary_reflection
end CannasHarness.Smooth.Ch11HoferNativeBoundary
