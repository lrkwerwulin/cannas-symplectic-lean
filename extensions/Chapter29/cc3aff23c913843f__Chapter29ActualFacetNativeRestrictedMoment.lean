import CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators ContDiff
namespace CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

def facetRealNormalLinear : (↥A.indices → ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun := facetRealNormal A
  map_add' _ _ := by simp only [facetRealNormal,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [facetRealNormal,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,Finset.smul_sum]

abbrev facetNormalKernel := (facetRealNormalLinear A).ker
abbrev facetRestrictedMomentTarget := (facetNormalKernel A →L[ℝ] ℝ)

local instance facetAffineTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance

local instance facetAffineTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

/-- Continuous linear real pairing with the actual kernel coordinates, not their abstract dual model. -/
def facetDualPairing : (↥A.indices → ℝ) →L[ℝ] facetRestrictedMomentTarget A :=
  ∑ i : ↥A.indices, (ContinuousLinearMap.proj (R:=ℝ) i).smulRight
    ((ContinuousLinearMap.proj (R:=ℝ) i).comp (facetNormalKernel A).subtypeL)

theorem facetDualPairing_eval (v : ↥A.indices → ℝ) (a : facetNormalKernel A) :
    facetDualPairing A v a = ∑ i, a.val i * v i := by
  classical
  simp only [facetDualPairing,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,smul_apply,ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply,smul_eq_mul,mul_comm]

def facetAffineComponents (z : ↥A.indices → ℂ) (i : ↥A.indices) : ℝ :=
  A.bounds i.val - Complex.normSq (z i) / 2

/-- Actual affine moment restricted to the actual real kernel, in a normed continuous dual. -/
def facetRestrictedMoment (z : ↥A.indices → ℂ) : facetRestrictedMomentTarget A :=
  facetDualPairing A (facetAffineComponents A z)

theorem facetRestrictedMoment_value (z : ↥A.indices → ℂ) (a : facetNormalKernel A) :
    facetRestrictedMoment A z a = facetAffineValue A z a.val :=
  facetDualPairing_eval A _ a

theorem facetRestrictedMoment_zero_iff (z : ↥A.indices → ℂ) :
    facetRestrictedMoment A z = 0 ↔ facetAffineKernelLevel A z := by
  constructor
  · intro h a ha
    have hZ := DFunLike.congr_fun h (⟨a,ha⟩ : facetNormalKernel A)
    rw [facetRestrictedMoment_value] at hZ
    exact hZ
  · intro h
    ext a
    exact (facetRestrictedMoment_value A z a).trans (h a.val a.property)

def facetReProjection (i : ↥A.indices) : (↥A.indices → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

def facetImProjection (i : ↥A.indices) : (↥A.indices → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj i)

theorem facetAffineComponents_contDiff : ContDiff ℝ ∞ (facetAffineComponents A) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  let R := facetReProjection A i
  let I₀ := facetImProjection A i
  change ContDiff ℝ ∞ (fun z : ↥A.indices → ℂ ↦
    A.bounds i.val - (R z * R z + I₀ z * I₀ z) / 2)
  exact contDiff_const.sub (((R.contDiff.mul R.contDiff).add (I₀.contDiff.mul I₀.contDiff)).div_const 2)

theorem facetRestrictedMoment_contDiff : ContDiff ℝ ∞ (facetRestrictedMoment A) := by
  change ContDiff ℝ ∞ ((facetDualPairing A) ∘ facetAffineComponents A)
  exact (facetDualPairing A).contDiff.comp (facetAffineComponents_contDiff A)

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

/-- The actual ambient complex linear equivalence under the same coordinate relabeling. -/
def facetAmbientRelabel : (↥A.indices → ℂ) ≃L[ℝ] (↥B.indices → ℂ) where
  __ := facetReindexComplex A B e
  invFun := facetReindex B A e.symm
  left_inv := facetReindex_symm A B e
  right_inv := facetReindex_symm B A e.symm
  continuous_invFun := facetReindex_continuous B A e.symm

/-- The same real coordinate permutation restricts to a true equivalence of the original normal kernels. -/
def facetNormalKernelRelabel : facetNormalKernel A ≃L[ℝ] facetNormalKernel B :=
  (show facetNormalKernel A ≃ₗ[ℝ] facetNormalKernel B from
    { toFun := fun a ↦ ⟨facetReindex A B e a.val,by
        change facetRealNormal B (facetReindex A B e a.val) = 0
        exact (facetRealNormal_reindex A B e he a.val).trans a.property⟩
      invFun := fun b ↦ ⟨facetReindex B A e.symm b.val,by
        change facetRealNormal A (facetReindex B A e.symm b.val) = 0
        rw [← facetRealNormal_reindex A B e he]
        have hb : facetReindex A B e (facetReindex B A e.symm b.val) = b.val :=
          facetReindex_symm B A e.symm b.val
        rw [hb]
        exact b.property⟩
      left_inv := fun a ↦ Subtype.ext (facetReindex_symm A B e a.val)
      right_inv := fun b ↦ Subtype.ext (facetReindex_symm B A e.symm b.val)
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }).toContinuousLinearEquiv

def facetRestrictedMomentTargetRelabel :
    facetRestrictedMomentTarget A ≃L[ℝ] facetRestrictedMomentTarget B :=
  (facetNormalKernelRelabel A B e he).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem facetRestrictedMoment_relabel (z : ↥A.indices → ℂ) :
    facetRestrictedMoment B (facetAmbientRelabel A B e z) =
      facetRestrictedMomentTargetRelabel A B e he (facetRestrictedMoment A z) := by
  ext b
  let C := facetNormalKernelRelabel A B e he
  change facetRestrictedMoment B (facetReindex A B e z) b = facetRestrictedMoment A z (C.symm b)
  rw [facetRestrictedMoment_value,facetRestrictedMoment_value]
  have hb : facetReindex A B e (C.symm b).val = b.val :=
    congrArg Subtype.val (C.apply_symm_apply b)
  rw [← facetAffineValue_reindex A B e he,hb]

#print axioms facetRestrictedMoment_value
#print axioms facetRestrictedMoment_zero_iff
#print axioms facetRestrictedMoment_contDiff
#print axioms facetNormalKernelRelabel
#print axioms facetRestrictedMoment_relabel
end CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
