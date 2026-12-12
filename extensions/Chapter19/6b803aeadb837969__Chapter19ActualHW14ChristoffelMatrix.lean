import CannasHarness.Chapter19ActualHW14EulerLagrangeMetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The literal finite matrix and printed Christoffel coefficients of
the actual coordinate metric. The inverse is proved to be the matrix
inverse, not an independently supplied tensor. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators Matrix

namespace CannasHarness.Smooth.Ch19HW14

open Ch06RiemannianCoordinates

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

def coordCovector (e : Module.Basis ι ℝ E) (i : ι) : Covector E :=
  LinearMap.toContinuousLinearMap (e.coord i)

def metricCoeff (e : Module.Basis ι ℝ E) (g : E → Gram E) (x : E) : Matrix ι ι ℝ :=
  fun i j => g x (e i) (e j)

def transportInverseMetricCoeff (e : Module.Basis ι ℝ E) (g : E → Gram E) (x : E) :
    Matrix ι ι ℝ :=
  fun l k => e.repr ((g x).inverse (coordCovector e l)) k

omit [DecidableEq ι] in
theorem covector_expand_in_coords (e : Module.Basis ι ℝ E) (f : Covector E) :
    f = ∑ i, f (e i) • coordCovector e i := by
  ext w
  have h := congrArg f (e.sum_repr w)
  change f w = ContinuousLinearMap.apply ℝ ℝ w (∑ i, f (e i) • coordCovector e i)
  rw [map_sum]
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,ContinuousLinearMap.apply_apply]
  change e.repr w i * f (e i) = f (e i) * e.repr w i
  ring

theorem actual_inverse_metric_coeff_eq_matrix_inverse (e : Module.Basis ι ℝ E)
    {U : Set E} {g : E → Gram E} {x : E} (hg : IsSmoothChartMetric U g) (hx : x ∈ U) :
    transportInverseMetricCoeff e g x = (metricCoeff e g x)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  ext i k
  have h := (chartGram_isInvertible hg hx).inverse_apply_eq.mpr
    (rfl : g x (e i) = g x (e i))
  have he := congrArg (coordCovector e k) h
  rw [covector_expand_in_coords e (g x (e i))] at he
  simp only [map_sum,map_smul] at he
  change (∑ l, g x (e i) (e l) * e.repr ((g x).inverse (coordCovector e l)) k) = e.repr (e i) k at he
  simpa [Matrix.mul_apply,metricCoeff,transportInverseMetricCoeff,Matrix.one_apply,
    Module.Basis.repr_self,Finsupp.single_apply,eq_comm] using he

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem metricCoeff_derivative (e : Module.Basis ι ℝ E) {g : E → Gram E} {x : E}
    (hg : DifferentiableAt ℝ g x) (i j : ι) (w : E) :
    fderiv ℝ (fun y => metricCoeff e g y i j) x w = fderiv ℝ g x w (e i) (e j) := by
  have hi := hasFDerivAt_const (𝕜 := ℝ) (e i) x
  have hj := hasFDerivAt_const (𝕜 := ℝ) (e j) x
  have hD := ((hg.hasFDerivAt.clm_apply hi).clm_apply hj).fderiv
  have hh := congrArg (fun f : Covector E => f w) hD
  simpa [metricCoeff] using hh

def bookChristoffelSymbol (e : Module.Basis ι ℝ E) (g : E → Gram E) (x : E)
    (k i j : ι) : ℝ :=
  (1/2 : ℝ) * ∑ l, ((metricCoeff e g x)⁻¹) l k *
    (fderiv ℝ (fun y => metricCoeff e g y l i) x (e j) +
      fderiv ℝ (fun y => metricCoeff e g y l j) x (e i) -
      fderiv ℝ (fun y => metricCoeff e g y i j) x (e l))

theorem actual_ChristoffelSymbol_eq_book (e : Module.Basis ι ℝ E) {U : Set E}
    {g : E → Gram E} {x : E} (hg : IsSmoothChartMetric U g) (hx : x ∈ U) (k i j : ι) :
    e.repr (christoffel g x (e i) (e j)) k = bookChristoffelSymbol e g x k i j := by
  let f := koszulCovector g x (e i) (e j)
  have hdf := (hg.smooth.contDiffAt (hg.open_target.mem_nhds hx)).differentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hf := congrArg ((coordCovector e k).comp (g x).inverse) (covector_expand_in_coords e f)
  simp only [map_sum,map_smul] at hf
  change e.repr (christoffel g x (e i) (e j)) k =
    ∑ l, f (e l) * e.repr ((g x).inverse (coordCovector e l)) k at hf
  rw [hf]
  simp only [bookChristoffelSymbol,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hr : e.repr ((g x).inverse (coordCovector e l)) k = ((metricCoeff e g x)⁻¹) l k :=
    congrArg (fun B : Matrix ι ι ℝ => B l k) (actual_inverse_metric_coeff_eq_matrix_inverse e hg hx)
  rw [hr,metricCoeff_derivative e hdf,metricCoeff_derivative e hdf,metricCoeff_derivative e hdf]
  dsimp only [f]
  rw [koszulCovector_apply,metricDerivative_symmetric hg hx (e i) (e j) (e l),
    metricDerivative_symmetric hg hx (e j) (e i) (e l)]
  ring

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem metricLagrangian_eq_book_sum (e : Module.Basis ι ℝ E) (g : E → Gram E) (x v : E) :
    metricLagrangian g x v = ∑ i, ∑ j, metricCoeff e g x i j * e.repr v i * e.repr v j := by
  have h := congrArg ((ContinuousLinearMap.apply ℝ ℝ v).comp (g x)) (e.sum_repr v)
  simp only [map_sum,map_smul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    smul_eq_mul] at h
  unfold metricLagrangian metricCoeff
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  have h' := congrArg (g x (e i)) (e.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul] at h'
  rw [← h',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms actual_inverse_metric_coeff_eq_matrix_inverse
#print axioms metricCoeff_derivative
#print axioms actual_ChristoffelSymbol_eq_book
#print axioms metricLagrangian_eq_book_sum

end CannasHarness.Smooth.Ch19HW14
