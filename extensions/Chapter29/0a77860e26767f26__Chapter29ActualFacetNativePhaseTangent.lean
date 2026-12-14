import CannasHarness.Chapter29ActualFacetNativeZeroJet
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetNativePhaseTangent
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

local instance facetPhaseTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance

local instance facetPhaseTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

def facetPhaseLinear (g : ↥A.indices → Circle) : (↥A.indices → ℂ) →L[ℝ] (↥A.indices → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.mul ℂ ℂ (g i : ℂ)).restrictScalars ℝ).comp (ContinuousLinearMap.proj i)

theorem facetPhaseLinear_value (g : ↥A.indices → Circle) (u : ↥A.indices → ℂ) :
    facetPhaseLinear A g u = facetRotation A g u := rfl

private theorem facetPhaseLinear_inverse (g : ↥A.indices → Circle) (u : ↥A.indices → ℂ) :
    facetPhaseLinear A g⁻¹ (facetPhaseLinear A g u) = u := by
  funext i
  change (((g i)⁻¹ : Circle) : ℂ) * ((g i : ℂ) * u i) = u i
  rw [← mul_assoc,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul]

def facetPhaseAmbient (g : ↥A.indices → Circle) : (↥A.indices → ℂ) ≃L[ℝ] (↥A.indices → ℂ) where
  __ := facetPhaseLinear A g
  invFun := facetPhaseLinear A g⁻¹
  left_inv := facetPhaseLinear_inverse A g
  right_inv := by
    intro u
    change facetPhaseLinear A g (facetPhaseLinear A g⁻¹ u) = u
    simpa only [inv_inv] using facetPhaseLinear_inverse A g⁻¹ u
  continuous_invFun := (facetPhaseLinear A g⁻¹).continuous

theorem facetRestrictedMoment_phase (g : ↥A.indices → Circle) (z : ↥A.indices → ℂ) :
    facetRestrictedMoment A (facetPhaseAmbient A g z) = facetRestrictedMoment A z := by
  ext a
  simp only [facetRestrictedMoment_value,facetAffineValue]
  change (∑ i, a.val i * (A.bounds i.val - Complex.normSq (facetRotation A g z i) / 2)) = _
  simp only [facetRotation_normSq]

theorem facetRestrictedMomentJet_phase (g : ↥A.indices → Circle) (z : ↥A.indices → ℂ) :
    (facetRestrictedMomentJet A (facetPhaseAmbient A g z)).comp (facetPhaseLinear A g) =
      facetRestrictedMomentJet A z := by
  have h := (facetRestrictedMoment_hasFDerivAt A (facetPhaseAmbient A g z)).comp z
    ((facetPhaseLinear A g).hasFDerivAt (x:=z))
  have hFunc : facetRestrictedMoment A ∘ facetPhaseAmbient A g = facetRestrictedMoment A :=
    funext (facetRestrictedMoment_phase A g)
  rw [hFunc] at h
  exact h.unique (facetRestrictedMoment_hasFDerivAt A z)

theorem facetPhase_tangent_iff (g : ↥A.indices → Circle) (z u : ↥A.indices → ℂ) :
    u ∈ facetLevelTangentKernel A z ↔
    facetPhaseAmbient A g u ∈ facetLevelTangentKernel A (facetPhaseAmbient A g z) := by
  change facetRestrictedMomentJet A z u = 0 ↔
    facetRestrictedMomentJet A (facetPhaseAmbient A g z) (facetPhaseAmbient A g u) = 0
  have h := DFunLike.congr_fun (facetRestrictedMomentJet_phase A g z) u
  change facetRestrictedMomentJet A (facetPhaseAmbient A g z) (facetPhaseAmbient A g u) =
    facetRestrictedMomentJet A z u at h
  rw [h]

/-- The actual tangent rotation for an element of the original monomial kernel. -/
def facetKernelPhaseTangent (g : (facetPhaseNormal A).ker) (z : facetLevel A) :
    facetLevelTangentKernel A z.val ≃L[ℝ]
      facetLevelTangentKernel A (facetLevelRotation A g.val z).val :=
  let L := facetPhaseAmbient A g.val
  let h := facetPhase_tangent_iff A g.val z.val
  { toFun := fun u ↦ ⟨L u.val,(h u.val).mp u.property⟩
    invFun := fun u ↦ ⟨L.symm u.val,(h _).mpr (by rw [L.apply_symm_apply]; exact u.property)⟩
    left_inv := fun u ↦ Subtype.ext (L.symm_apply_apply u.val)
    right_inv := fun u ↦ Subtype.ext (L.apply_symm_apply u.val)
    map_add' := fun _ _ ↦ Subtype.ext (L.map_add _ _)
    map_smul' := fun r u ↦ Subtype.ext (L.map_smul r u.val)
    continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

private theorem circle_ambient_area (g : Circle) (u v : ℂ) :
    ((g : ℂ)*u).re * ((g : ℂ)*v).im - ((g : ℂ)*u).im * ((g : ℂ)*v).re =
      u.re*v.im-u.im*v.re := by
  calc
    _ = Complex.normSq (g : ℂ) * (u.re*v.im-u.im*v.re) := by
      rw [Complex.normSq_apply]
      simp only [Complex.mul_re,Complex.mul_im]
      ring
    _ = _ := by rw [Circle.normSq_coe,one_mul]

theorem facetKernelPhaseTangent_book_tensor
    (g : (facetPhaseNormal A).ker) (z : facetLevel A) (u v : facetLevelTangentKernel A z.val) :
    (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A (facetKernelPhaseTangent A g z u).val
      (facetKernelPhaseTangent A g z v).val =
        (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A u.val v.val := by
  congr 1
  unfold facetAmbientStandardTensor
  apply Finset.sum_congr rfl
  intro i _
  exact circle_ambient_area (g.val i) (u.val i) (v.val i)

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

/-- The native tangent maps commute using the very same relabeled kernel
element as in the literal zero set and its orbit quotient, also at zero coordinates. -/
theorem facetKernelPhaseTangent_relabel
    (g : (facetPhaseNormal A).ker) (z : facetLevel A) (u : facetLevelTangentKernel A z.val) :
    (facetLevelTangentRelabel A B e he (facetLevelRotation A g.val z).val
      (facetKernelPhaseTangent A g z u)).val =
    (facetKernelPhaseTangent B (facetKernelMulEquiv A B e he g) (facetLevelHomeomorph A B e he z)
      (facetLevelTangentRelabel A B e he z.val u)).val := rfl

#print axioms facetRestrictedMomentJet_phase
#print axioms facetKernelPhaseTangent
#print axioms facetKernelPhaseTangent_book_tensor
#print axioms facetKernelPhaseTangent_relabel
end CannasHarness.Chapter29ActualFacetNativePhaseTangent
