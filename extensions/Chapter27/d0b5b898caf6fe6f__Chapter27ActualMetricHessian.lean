import CannasHarness.Chapter27ActualInvariantPositiveMetric
import CannasHarness.Chapter27NativeMetricCopy
import Mathlib.Analysis.InnerProductSpace.Symmetric
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open scoped InnerProductSpace
namespace CannasHarness.Smooth.Ch27MetricHessian
open Ch27MetricCopy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Algebraic bilinear form of the ACTUAL continuous Hessian operator. -/
def operatorBilinear (H : E →L[ℝ] E →L[ℝ] ℝ) : LinearMap.BilinForm ℝ E where
  toFun u := (H u).toLinearMap
  map_add' u v := by
    ext z
    exact congrArg (fun A : E →L[ℝ] ℝ => A z) (map_add H u v)
  map_smul' r u := by
    ext z
    exact congrArg (fun A : E →L[ℝ] ℝ => A z) (map_smul H r u)

/-- Constructed g-sharp of the true Hessian, not a metric-Hessian input. -/
def actualMetricHessian (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E :=
  (ch13MetricFlat g).symm.toLinearMap.comp (operatorBilinear H)

theorem actualMetricHessian_pairing (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    g.bilinear (actualMetricHessian g H u) v = H u v :=
  congrArg (fun a : Module.Dual ℝ E => a v) ((ch13MetricFlat g).apply_symm_apply (operatorBilinear H u))

/-- Actual R-invariance of g/H implies the CONSTRUCTED metric-Hessian
commutes with every ORIGINAL representation operator. -/
theorem actualMetricHessian_commutes {G : Type*} [Group G]
    (R : G →* (E ≃L[ℝ] E)) (g : PositiveInnerProduct E)
    (hg : ∀ a u v, g.bilinear (R a u) (R a v) = g.bilinear u v)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ a u v, H (R a u) (R a v) = H u v)
    (a : G) (u : E) : actualMetricHessian g H (R a u) = R a (actualMetricHessian g H u) := by
  apply (ch13MetricFlat g).injective
  ext v
  let z := (R a).symm v
  have hz : R a z = v := (R a).apply_symm_apply v
  have hQ : H (R a u) v = H u z := by simpa only [hz] using hH a u z
  have hM : g.bilinear (R a (actualMetricHessian g H u)) v = g.bilinear (actualMetricHessian g H u) z := by
    simpa only [hz] using hg a (actualMetricHessian g H u) z
  exact (actualMetricHessian_pairing g H (R a u) v).trans
    (hQ.trans ((actualMetricHessian_pairing g H u z).symm.trans hM.symm))

/-- Genuine transport of the actual metric-Hessian to its separate
native inner-product metric copy. -/
def metricCopyHessian (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ) :
    MetricCopy g →ₗ[ℝ] MetricCopy g :=
  (copyLinearEquiv g).symm.toLinearMap.comp
    ((actualMetricHessian g H).comp (copyLinearEquiv g).toLinearMap)

theorem metricCopyHessian_val (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (u : MetricCopy g) :
    (copyLinearEquiv g) (metricCopyHessian g H u) = actualMetricHessian g H ((copyLinearEquiv g) u) :=
  (copyLinearEquiv g).apply_symm_apply _

theorem metricCopyHessian_pairing (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (u v : MetricCopy g) : ⟪metricCopyHessian g H u,v⟫_ℝ = H u.val v.val := by
  change g.bilinear ((copyLinearEquiv g) (metricCopyHessian g H u)) v.val = H u.val v.val
  rw [metricCopyHessian_val]
  exact actualMetricHessian_pairing g H u.val v.val

/-- Native self-adjointness is DERIVED from true Hessian symmetry, using
actual g-sharp and the exact constructed inner product on the new copy. -/
theorem metricCopyHessian_isSymmetric (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) : (metricCopyHessian g H).IsSymmetric := by
  intro u v
  exact (metricCopyHessian_pairing g H u v).trans
    ((hH u.val v.val).trans ((metricCopyHessian_pairing g H v u).symm.trans
      (real_inner_comm (metricCopyHessian g H v) u).symm))

#print axioms operatorBilinear
#print axioms actualMetricHessian
#print axioms actualMetricHessian_pairing
#print axioms actualMetricHessian_commutes
#print axioms metricCopyHessian
#print axioms metricCopyHessian_val
#print axioms metricCopyHessian_pairing
#print axioms metricCopyHessian_isSymmetric
end CannasHarness.Smooth.Ch27MetricHessian
