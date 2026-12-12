import CannasHarness.Chapter27ActualIntegerTorusHom
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
section Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The REAL integer matrix on the actual stock tangent models. -/
def integerMatrixLinear (A : I → J → ℤ) : CircleProductModel J →ₗ[ℝ] CircleProductModel I where
  toFun X i := ∑ j, (A i j : ℝ) • X j
  map_add' X Y := by ext i; simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' a X := by
    funext i
    change (∑ j, (A i j : ℝ) • (a • X j)) = a • ∑ j, (A i j : ℝ) • X j
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    simp only [smul_smul,mul_comm (A i j : ℝ) a]

def integerMatrixCLM (A : I → J → ℤ) : CircleProductModel J →L[ℝ] CircleProductModel I :=
  (integerMatrixLinear A).toContinuousLinearMap

omit [Fintype I] in
theorem integerMatrixCLM_apply (A : I → J → ℤ) (X : CircleProductModel J) (i : I) :
    integerMatrixCLM A X i = ∑ j, (A i j : ℝ) • X j := rfl

/-- ACTUAL monomial-coordinate native differential. Every integer sign,
product derivative and STOCK circle projection jet has been derived. -/
theorem actual_integer_coordinate_derivative (A : I → J → ℤ) (i : I) :
    letI := standardCircleProductChartedSpace J
    (show CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ,CircleProductModel J) (𝓡 1)
        (fun z : J → Circle => integerTorusHom A z i) 1) =
      ∑ j, (A i j : ℝ) • (ContinuousLinearMap.proj j : CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  letI := standardCircleProductChartedSpace J
  let f (j : J) (z : J → Circle) : Circle := (z j)^(A i j)
  have hf (j : J) : ContMDiff 𝓘(ℝ,CircleProductModel J) (𝓡 1) ∞ (f j) :=
    actual_zpow_smooth (fun z : J → Circle => z j) (standardCircleProduct_eval_contMDiff J j) (A i j)
  have hp (j : J) : f j (1 : J → Circle) = 1 := by simp [f]
  have hd := actual_finite_product_derivative_at_unit Finset.univ f hf (1 : J → Circle) hp
  have hj (j : J) :
      (show CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ,CircleProductModel J) (𝓡 1) (f j) 1) =
      (A i j : ℝ) • (ContinuousLinearMap.proj j : CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    have hpow := actual_integer_power_derivative_at_unit (fun z : J → Circle => z j)
      (standardCircleProduct_eval_contMDiff J j) (1 : J → Circle) rfl (A i j)
    exact hpow.trans (congrArg (fun L : CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1) =>
      (A i j : ℝ) • L) (actual_circle_product_eval_derivative J j 1))
  exact hd.trans (Finset.sum_congr rfl (fun j _hj => hj j))

/-- Exact A calibration of the ACTUAL native derivative at the unit.
No linear differential, angular frame, or compatibility equation is input. -/
theorem actual_integer_torus_derivative (A : I → J → ℤ) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I
    (show CircleProductModel J →L[ℝ] CircleProductModel I from
      mfderiv 𝓘(ℝ,CircleProductModel J) 𝓘(ℝ,CircleProductModel I) (integerTorusHom A) 1) =
        integerMatrixCLM A := by
  letI := standardCircleProductChartedSpace J
  letI := standardCircleProductChartedSpace I
  let L : CircleProductModel J →L[ℝ] CircleProductModel I :=
    mfderiv 𝓘(ℝ,CircleProductModel J) 𝓘(ℝ,CircleProductModel I) (integerTorusHom A) 1
  apply ContinuousLinearMap.ext
  intro X
  funext i
  have hi := (standardCircleProduct_eval_contMDiff I i).mdifferentiableAt
    (x := integerTorusHom A 1) (by simp)
  have hρ := (integerTorusHom_smooth A).mdifferentiableAt (x := (1 : J → Circle)) (by simp)
  have hcomp : (show CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ,CircleProductModel J) (𝓡 1)
        ((fun z : I → Circle => z i) ∘ integerTorusHom A) 1) =
      (show CircleProductModel I →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ,CircleProductModel I) (𝓡 1) (fun z : I → Circle => z i)
          (integerTorusHom A 1)).comp L := mfderiv_comp 1 hi hρ
  have hproj := congrArg (fun P : CircleProductModel I →L[ℝ] EuclideanSpace ℝ (Fin 1) => P.comp L)
    (actual_circle_product_eval_derivative I i (integerTorusHom A 1))
  have he : (ContinuousLinearMap.proj i : CircleProductModel I →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp L =
      ∑ j, (A i j : ℝ) • (ContinuousLinearMap.proj j : CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    (hcomp.trans hproj).symm.trans (actual_integer_coordinate_derivative A i)
  have hx := congrArg (fun P : CircleProductModel J →L[ℝ] EuclideanSpace ℝ (Fin 1) => P X) he
  change L X i = integerMatrixCLM A X i
  rw [integerMatrixCLM_apply]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    sum_apply,smul_apply] using hx

#print axioms integerMatrixLinear
#print axioms integerMatrixCLM
#print axioms integerMatrixCLM_apply
#print axioms actual_integer_coordinate_derivative
#print axioms actual_integer_torus_derivative
end Matrix
end CannasHarness.Smooth.Ch27IntegerSubtorus
