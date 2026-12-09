import CannasHarness.Chapter04MetricIdentification
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth genuine chart metric and its inverse

Cannas da Silva HW4.3: the actual pulled-back metric sends model
velocities to model covectors with smoothly varying coefficients.
Its inverse is smooth on the same actual chart, because each map is
invertible there by the native differential and the positive metric. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold BigOperators
open Set
open CannasHarness.Smooth.BookMetricChartCoefficients
open CannasHarness.Smooth.Ch04ChartKinetic
open CannasHarness.Smooth.Ch04SignedDistance
open CannasHarness.Smooth.Ch04MetricIdentification

namespace CannasHarness.Smooth.Ch04ChartMetricOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "IBase" => 𝓘(ℝ, E)
local notation "Dual" => E →L[ℝ] ℝ

/-- The Banach-space-valued metric coefficient readout in an actual chart. -/
def chartMetricOperator (g : SmoothRiemannianMetric E M) (p : M) (x : E) : E →L[ℝ] Dual :=
  continuousBilin (chartMetricBilinear g p x)

theorem chartMetricOperator_smooth [T2Space M] (g : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (chartMetricOperator g p) (chartAt E p).target := by
  let b := Module.finBasis ℝ E
  let coord (i : Fin (Module.finrank ℝ E)) : Dual := ⟨b.coord i,(b.coord i).continuous_of_finiteDimensional⟩
  let rankOne (i j : Fin (Module.finrank ℝ E)) : E →L[ℝ] Dual :=
    (coord i).smulRight (coord j)
  let C (i j : Fin (Module.finrank ℝ E)) (x : E) : ℝ := chartMetricBilinear g p x (b i) (b j)
  have hC (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (C i j) (chartAt E p).target := metricChartEval_smooth g p (b i) (b j)
  have hTerm (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun x ↦ C i j x • rankOne i j) (chartAt E p).target := by
    let L : ℝ →L[ℝ] (E →L[ℝ] Dual) := (ContinuousLinearMap.id ℝ ℝ).smulRight (rankOne i j)
    have hL : ContDiff ℝ ∞ (fun r : ℝ ↦ L r) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := E →L[ℝ] Dual) L
    exact hL.fun_comp_contDiffOn (hC i j)
  let H (x : E) : E →L[ℝ] Dual := ∑ i, ∑ j, C i j x • rankOne i j
  have hH : ContDiffOn ℝ ∞ H (chartAt E p).target :=
    ContDiffOn.sum (fun i _ ↦ ContDiffOn.sum (fun j _ ↦ hTerm i j))
  refine hH.congr ?_
  intro x _
  ext u v
  let B := chartMetricBilinear g p x
  have hu : (∑ i, coord i u • b i) = u := b.sum_repr u
  have hv : (∑ j, coord j v • b j) = v := b.sum_repr v
  change B u v = H x u v
  calc
    _ = B (∑ i, coord i u • b i) (∑ j, coord j v • b j) :=
      congrArg₂ (fun a d : E ↦ B a d) hu.symm hv.symm
    _ = ∑ i, ∑ j, coord i u * coord j v * B (b i) (b j) := by
      rw [LinearMap.map_sum₂]
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.map_smul₂,map_sum]
      simp only [map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]
    _ = _ := by
      simp only [H,sum_apply,smul_apply,rankOne,ContinuousLinearMap.smulRight_apply,smul_eq_mul,C,B]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

omit [FiniteDimensional ℝ E] in
/-- Both sides of the actual chart derivative are genuine inverses. -/
def inverseChartDifferential (p : M) (x : E) (hx : x ∈ (chartAt E p).target) : E ≃L[ℝ] E := by
  let e := chartAt E p
  let S : E →L[ℝ] E := mfderiv IBase IBase e.symm x
  let D : E →L[ℝ] E := mfderiv IBase IBase e (e.symm x)
  have hDS : D.comp S = ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_chart (I := IBase) p).comp_symm_deriv hx
  have hSD : S.comp D = ContinuousLinearMap.id ℝ E := by
    have h := (mdifferentiable_chart (I := IBase) p).symm_comp_deriv (e.map_target hx)
    change (mfderiv IBase IBase e.symm (e (e.symm x)) : E →L[ℝ] E).comp D =
      ContinuousLinearMap.id ℝ E at h
    rw [e.right_inv hx] at h
    exact h
  exact ContinuousLinearEquiv.equivOfInverse' S D hSD hDS

/-- The genuine chart metric is an equivalence, not a supplied matrix
or an arbitrary nonsingularity field. -/
def chartMetricEquiv (g : SmoothRiemannianMetric E M) (p : M) (x : E)
    (hx : x ∈ (chartAt E p).target) : E ≃L[ℝ] Dual :=
  let S := inverseChartDifferential p x hx
  let B : E ≃ₗ[ℝ] Dual := metricFiberEquiv g.metric ((chartAt E p).symm x)
  S.trans (B.toContinuousLinearEquiv.trans (S.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))

theorem chartMetricEquiv_coe (g : SmoothRiemannianMetric E M) (p : M) (x : E)
    (hx : x ∈ (chartAt E p).target) :
    (chartMetricEquiv g p x hx : E →L[ℝ] Dual) = chartMetricOperator g p x := by
  ext u v
  let S := inverseChartDifferential p x hx
  change (metricFiberEquiv g.metric ((chartAt E p).symm x) (S u)) (S v) =
    chartMetricBilinear g p x u v
  rw [metricFiberEquiv_apply]
  rfl

/-- Inverse of the actual metric coefficient, as a Banach-space-valued map. -/
theorem chartMetricInverse_smooth [T2Space M] (g : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (fun x ↦ ContinuousLinearMap.inverse (chartMetricOperator g p x))
      (chartAt E p).target := by
  intro x hx
  have hh : (chartMetricOperator g p x).IsInvertible :=
    ⟨chartMetricEquiv g p x hx,chartMetricEquiv_coe g p x hx⟩
  exact hh.contDiffAt_map_inverse.comp_contDiffWithinAt x (chartMetricOperator_smooth g p x hx)

end CannasHarness.Smooth.Ch04ChartMetricOperator
