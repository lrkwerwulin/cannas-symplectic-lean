import CannasHarness.Chapter29ActualFacetAuthorLinearDilation
import CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter29NativeHorizontalBilinearFactor
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "EA" => (↥A.indices → ℂ)
local notation "IE" => 𝓘(ℝ,EA)
local notation "D" => facetAuthorDilation A
local notation "ωz" => facetBookAmbientNativeForm A

/-- Bundled dx∧dy form in the author's literal coordinates. Its
evaluation below checks the coefficient is exactly one. -/
def facetAuthorStandardBilinear : EA →L[ℝ] EA →L[ℝ] ℝ :=
  ∑ i : ↥A.indices, ((facetReProjection A i).smulRight (facetImProjection A i) -
    (facetImProjection A i).smulRight (facetReProjection A i))

theorem facetAuthorStandardBilinear_eval (u v : EA) :
    facetAuthorStandardBilinear A u v = facetAmbientStandardTensor A u v := by
  simp only [facetAuthorStandardBilinear,facetAmbientStandardTensor,sum_apply,sub_apply,
    ContinuousLinearMap.smulRight_apply,facetReProjection,facetImProjection,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_apply,smul_eq_mul]

theorem facetAuthorStandardBilinear_self (u : EA) : facetAuthorStandardBilinear A u u = 0 := by
  rw [facetAuthorStandardBilinear_eval,facetAmbientStandardTensor]
  simp [mul_comm]

def facetAuthorAmbientNativeForm : Form EA EA 2 :=
  fun _ ↦ realContinuousBilinear_toTwoForm (facetAuthorStandardBilinear A)
    (facetAuthorStandardBilinear_self A)

local notation "ωw" => facetAuthorAmbientNativeForm A

theorem facetAuthorAmbientNativeForm_eval (w u v : EA) :
    Form.eval₂ ωw w u v = facetAmbientStandardTensor A u v :=
  facetAuthorStandardBilinear_eval A u v

private theorem ambient_const_inChart (B : EA [⋀^Fin 2]→L[ℝ] ℝ) (x y : EA) :
    Form.inChart (fun _ : EA ↦ B) x y = B := by
  unfold Form.inChart Form.pullback
  rw [chartAt_self_eq]
  change B.compContinuousLinearMap (mfderiv IE IE (id : EA → EA) y) = B
  rw [mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem ambient_const_smooth (B : EA [⋀^Fin 2]→L[ℝ] ℝ) :
    Form.IsSmooth (fun _ : EA ↦ B) := by
  intro x
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : EA ↦ B)).contDiffOn.congr
    (fun y _ ↦ ambient_const_inChart A B x y)

private theorem ambient_const_closed (B : EA [⋀^Fin 2]→L[ℝ] ℝ) :
    Form.IsClosed (fun _ : EA ↦ B) := by
  intro x y _
  rw [show Form.inChart (fun _ : EA ↦ B) x = Function.const EA B from
    funext (ambient_const_inChart A B x)]
  rw [extDerivWithin,fderivWithin_const]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ EA ℝ).map_zero

private theorem facetAuthorAmbientNativeForm_nondegenerate : Form.IsNondegenerate ωw := by
  intro w u hu
  apply facetBookAmbientTensorCLM_nondegenerate A u
  intro v
  rw [facetBookAmbientTensorCLM_eval,← facetAuthorAmbientNativeForm_eval A w u v,hu v,mul_zero]

private theorem facetNormalizedAmbientNativeForm_nondegenerate : Form.IsNondegenerate ωz := by
  intro z u hu
  exact facetBookAmbientTensorCLM_nondegenerate A u hu

/-- The true ambient native form in the original author coordinate. -/
def facetAuthorAmbientSymplecticForm : SymplecticForm EA EA :=
  ⟨ωw,ambient_const_smooth A _,ambient_const_closed A _,facetAuthorAmbientNativeForm_nondegenerate A⟩

/-- Same normalized ambient form already used by the quotient pullback,
now with the ambient smooth, closed and nondegenerate structure bundled. -/
def facetNormalizedAmbientSymplecticForm : SymplecticForm EA EA :=
  ⟨ωz,ambient_const_smooth A _,ambient_const_closed A _,facetNormalizedAmbientNativeForm_nondegenerate A⟩

def facetAuthorAmbientDiffeomorph : EA ≃ₘ⟮IE, IE⟯ EA where
  toEquiv := (D).toEquiv
  contMDiff_toFun := (D).toContinuousLinearMap.contDiff.contMDiff
  contMDiff_invFun := (D).symm.toContinuousLinearMap.contDiff.contMDiff

theorem facetAuthorDilation_mfderiv (w : EA) :
    mfderiv IE IE (D : EA → EA) w = (D).toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact (facetAuthorDilation_hasFDerivAt A w).fderiv

theorem facetAuthorDilation_inv_mfderiv (z : EA) :
    mfderiv IE IE ((D).symm : EA → EA) z = (D).symm.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact (facetAuthorDilation_inv_hasFDerivAt A z).fderiv

theorem facetAuthorDilation_native_pullback :
    Form.pullback (E := EA) (F := EA) (D : EA → EA) ωz = ωw := by
  funext w
  apply ContinuousAlternatingMap.ext
  intro v
  change (ωz (D w)) (fun j ↦ (mfderiv IE IE (D : EA → EA) w) (v j)) = (ωw w) v
  rw [facetAuthorDilation_mfderiv]
  change facetBookAmbientTensorCLM A (D (v 0)) (D (v 1)) =
    facetAuthorStandardBilinear A (v 0) (v 1)
  rw [facetBookAmbientTensorCLM_eval,facetAuthorStandardBilinear_eval]
  exact facetAuthorDilation_area_pullback A (v 0) (v 1)

/-- The actual linear author-to-normalized dilation is an ambient
symplectomorphism in the project's canonical native definition. -/
theorem facetAuthorAmbientDilation_isSymplectomorphism :
    IsSymplectomorphism (facetAuthorAmbientSymplecticForm A)
      (facetNormalizedAmbientSymplecticForm A) (facetAuthorAmbientDiffeomorph A) :=
  facetAuthorDilation_native_pullback A

#print axioms facetAuthorStandardBilinear_eval
#print axioms facetAuthorAmbientNativeForm_eval
#print axioms facetAuthorAmbientSymplecticForm
#print axioms facetNormalizedAmbientSymplecticForm
#print axioms facetAuthorAmbientDiffeomorph
#print axioms facetAuthorDilation_mfderiv
#print axioms facetAuthorDilation_inv_mfderiv
#print axioms facetAuthorDilation_native_pullback
#print axioms facetAuthorAmbientDilation_isSymplectomorphism
end CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic
