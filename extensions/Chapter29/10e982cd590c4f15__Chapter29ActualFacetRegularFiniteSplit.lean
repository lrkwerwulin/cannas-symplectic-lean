import CannasHarness.Chapter29ActualFacetRegularChartTransport
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetRegularFiniteSplit
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local instance facetSplitTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance

local instance facetSplitTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

/-- Finite dimension of the actual continuous dual, obtained via its
injective forgetful linear map into the algebraic dual of the literal kernel. -/
theorem facetRestrictedMomentTarget_finiteDimensional :
    FiniteDimensional ℝ (facetRestrictedMomentTarget A) := by
  let a : facetRestrictedMomentTarget A →ₗ[ℝ] Module.Dual ℝ (facetNormalKernel A) :=
    { toFun := fun f ↦ f.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective a (fun f g h ↦
    ContinuousLinearMap.ext (fun x ↦ DFunLike.congr_fun h x))

local instance facetSplitTargetFiniteDim (D : ActualPrimitiveFacetPresentation K I P) :
    FiniteDimensional ℝ (facetRestrictedMomentTarget D) :=
  facetRestrictedMomentTarget_finiteDimensional D

variable {z : ↥A.indices → ℂ}
local notation "F" => facetRestrictedMomentTarget A
local notation "D" => facetRestrictedMomentJet A z
local notation "W" => facetLevelTangentKernel A z

/-- A true continuous-linear right inverse built from the actual onto jet. -/
def facetRegularRightInverse (h : Surjective D) : F →L[ℝ] (↥A.indices → ℂ) :=
  (Classical.choose ((D).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h))).toContinuousLinearMap

theorem facetRegularRightInverse_value (h : Surjective D) (y : F) :
    D (facetRegularRightInverse A h y) = y := by
  have e := Classical.choose_spec ((D).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h))
  exact DFunLike.congr_fun e y

def facetRegularKernelProjection (h : Surjective D) :
    (↥A.indices → ℂ) →L[ℝ] W :=
  ((ContinuousLinearMap.id ℝ (↥A.indices → ℂ)) -
    (facetRegularRightInverse A h).comp D).codRestrict W (by
      intro x
      change D (x - facetRegularRightInverse A h (D x)) = 0
      rw [map_sub,facetRegularRightInverse_value,sub_self])

theorem facetRegularKernelProjection_value (h : Surjective D) (x : ↥A.indices → ℂ) :
    (facetRegularKernelProjection A h x).val = x - facetRegularRightInverse A h (D x) := rfl

theorem facetRegularKernelProjection_on_kernel (h : Surjective D) (x : W) :
    facetRegularKernelProjection A h x.val = x := by
  apply Subtype.ext
  rw [facetRegularKernelProjection_value,show D x.val=0 from x.property,map_zero,sub_zero]

/-- The augmented derivative is an actual continuous linear
equivalence, with inverse (y,k) ↦ R(y)+k for the chosen true section R. -/
def facetRegularSplitEquiv (h : Surjective D) :
    (↥A.indices → ℂ) ≃L[ℝ] (F × W) where
  __ := (D).prod (facetRegularKernelProjection A h)
  invFun := fun y ↦ facetRegularRightInverse A h y.1 + y.2.val
  left_inv x := by
    change facetRegularRightInverse A h (D x) + (facetRegularKernelProjection A h x).val = x
    rw [facetRegularKernelProjection_value]
    abel
  right_inv y := by
    have hD : D (facetRegularRightInverse A h y.1 + y.2.val) = y.1 := by
      rw [map_add,facetRegularRightInverse_value,show D y.2.val=0 from y.2.property,add_zero]
    refine Prod.ext hD (Subtype.ext ?_)
    change (facetRegularKernelProjection A h (facetRegularRightInverse A h y.1 + y.2.val)).val = y.2.val
    rw [facetRegularKernelProjection_value,hD]
    abel
  continuous_toFun := ((D).prod (facetRegularKernelProjection A h)).continuous
  continuous_invFun := ((facetRegularRightInverse A h).continuous.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)

theorem facetRegularSplitEquiv_inverse_kernel (h : Surjective D) (x : W) :
    (facetRegularSplitEquiv A h).symm (0,x) = x.val := by
  change facetRegularRightInverse A h 0 + x.val = x.val
  rw [map_zero,zero_add]

/-- The real augmented coordinate map uses the literal restricted moment,
not a substitute foliation and not an assumed normal chart. -/
def facetRegularAugmentedCoordinate (h : Surjective D) (x : ↥A.indices → ℂ) : F × W :=
  (facetRestrictedMoment A x,facetRegularKernelProjection A h (x-z))

theorem facetRegularAugmentedCoordinate_contDiff (h : Surjective D) :
    ContDiff ℝ ∞ (facetRegularAugmentedCoordinate A h) :=
  (facetRestrictedMoment_contDiff A).prodMk
    ((facetRegularKernelProjection A h).contDiff.comp (contDiff_id.sub contDiff_const))

theorem facetRegularAugmentedCoordinate_hasFDerivAt (h : Surjective D) :
    HasFDerivAt (facetRegularAugmentedCoordinate A h) (facetRegularSplitEquiv A h).toContinuousLinearMap z := by
  have hTr : HasFDerivAt (fun x : ↥A.indices → ℂ ↦ x-z)
      (ContinuousLinearMap.id ℝ (↥A.indices → ℂ)) z := by
    change HasFDerivAt ((id : (↥A.indices → ℂ) → (↥A.indices → ℂ)) - (fun _ ↦ z))
      (ContinuousLinearMap.id ℝ (↥A.indices → ℂ)) z
    simpa only [sub_zero] using (hasFDerivAt_id z).sub (hasFDerivAt_const z z)
  have hP := (facetRegularKernelProjection A h).hasFDerivAt.comp z hTr
  change HasFDerivAt (fun x ↦ (facetRestrictedMoment A x,
    ((facetRegularKernelProjection A h) ∘ (fun p ↦ p-z)) x))
    ((D).prod (facetRegularKernelProjection A h)) z
  simpa only [ContinuousLinearMap.comp_id] using
    (facetRestrictedMoment_hasFDerivAt A z).prodMk hP

#print axioms facetRestrictedMomentTarget_finiteDimensional
#print axioms facetRegularRightInverse_value
#print axioms facetRegularKernelProjection_on_kernel
#print axioms facetRegularSplitEquiv_inverse_kernel
#print axioms facetRegularAugmentedCoordinate_contDiff
#print axioms facetRegularAugmentedCoordinate_hasFDerivAt
end CannasHarness.Chapter29ActualFacetRegularFiniteSplit
