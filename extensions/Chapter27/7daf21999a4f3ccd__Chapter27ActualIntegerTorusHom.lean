import CannasHarness.Chapter27NativeIntegerPowerDerivative
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold

/-- The ACTUAL integer-matrix torus homomorphism, on unchanged products
of the stock native Circle, including negative integer powers. -/
def integerTorusHom {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) : (J → Circle) →* (I → Circle) where
  toFun z i := ∏ j, (z j)^(A i j)
  map_one' := by ext i; simp
  map_mul' := by intro z w; ext i; simp only [Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

/-- Actual jointly native smoothness in the exact STOCK product atlases. -/
theorem integerTorusHom_smooth {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    ContMDiff 𝓘(ℝ,CircleProductModel J) 𝓘(ℝ,CircleProductModel I) ∞ (integerTorusHom A) := by
  letI := standardCircleProductChartedSpace J
  letI := standardCircleProductChartedSpace I
  apply standardCircleProduct_contMDiff_of_coords I _ _
  intro i
  exact contMDiff_finsetProd (fun j _hj => actual_zpow_smooth
    (fun z : J → Circle => z j) (standardCircleProduct_eval_contMDiff J j) (A i j))

/-- The ACTUAL native differential of the genuine product projection is
the actual coordinate projection. It is computed from the unchanged
stock charts; no angular frame or derivative compatibility is assumed. -/
theorem actual_circle_product_eval_derivative (C : Type*) [Fintype C] (i : C) (z : C → Circle) :
    letI := standardCircleProductChartedSpace C
    (show CircleProductModel C →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ,CircleProductModel C) (𝓡 1) (fun w : C → Circle => w i) z) =
        ContinuousLinearMap.proj i := by
  letI := standardCircleProductChartedSpace C
  have hEq : writtenInExtChartAt 𝓘(ℝ,CircleProductModel C) (𝓡 1) z (fun w : C → Circle => w i) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ,CircleProductModel C) z z)]
      (fun y : CircleProductModel C => y i) := by
    filter_upwards [chart_target_mem_nhds (CircleProductModel C) z] with y hy
    change (chartAt (EuclideanSpace ℝ (Fin 1)) (z i))
      (((chartAt (CircleProductModel C) z).symm y) i) = y i
    exact congrFun ((chartAt (CircleProductModel C) z).right_inv hy) i
  have hdiff := (standardCircleProduct_eval_contMDiff C i).mdifferentiableAt (x := z) (by simp)
  have hd : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,CircleProductModel C) (𝓡 1) z
      (fun w : C → Circle => w i)) (extChartAt 𝓘(ℝ,CircleProductModel C) z z) =
        ContinuousLinearMap.proj i :=
    hEq.fderiv_eq.trans
      (ContinuousLinearMap.proj i : CircleProductModel C →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt.fderiv
  unfold mfderiv
  rw [if_pos hdiff]
  simpa only [modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ] using hd

#print axioms integerTorusHom
#print axioms integerTorusHom_smooth
#print axioms actual_circle_product_eval_derivative
end CannasHarness.Smooth.Ch27IntegerSubtorus
