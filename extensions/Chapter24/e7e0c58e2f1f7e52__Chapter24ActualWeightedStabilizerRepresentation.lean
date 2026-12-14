import CannasHarness.Chapter24ActualWeightedStabilizerChart
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Cannas da Silva §24.5, printed pp. 150–151. The literal derivative
of the actual residual stabilizer in the genuine transverse affine chart
is its coordinatewise continuous linear rotation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

noncomputable section
open Set Filter Function Topology

namespace CannasHarness.Chapter24ActualWeightedStabilizerRepresentation

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedStabilizerChart

variable {n : ℕ}

/-- The exact diagonal continuous complex-linear automorphism associated
to the actual unit in the finite residual group. -/
def actualWeightedResidualLinear (w : Fin n → ℕ) (i : Fin n) (g : Residual w i) :
    Transverse i ≃L[ℂ] Transverse i :=
  ContinuousLinearEquiv.piCongrRight fun t =>
    ContinuousLinearEquiv.smulLeft ((g.val : ℂˣ) ^ w t.val)

theorem actualWeightedResidualLinear_apply (w : Fin n → ℕ) (i : Fin n) (g : Residual w i)
    (x : Transverse i) : actualWeightedResidualLinear w i g x = residualScale w i g x := by
  funext t
  change (((g.val : ℂˣ) ^ w t.val : ℂˣ) : ℂ)*x t =
    ((g.val : ℂˣ) : ℂ)^w t.val * x t
  rw [Units.val_pow_eq_pow_val]

/-- The actual stabilizer action on affine tangent coordinates is a
representation, not merely a list of pointwise rotations. -/
def actualWeightedStabilizerRepresentation (w : Fin n → ℕ) (i : Fin n) (v : Transverse i) :
    actualWeightedAffineStabilizer w i v →* (Transverse i ≃L[ℂ] Transverse i) where
  toFun g := actualWeightedResidualLinear w i g.val
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext x
    rw [actualWeightedResidualLinear_apply]
    funext t
    change (1 : ℂ)^w t.val * x t = x t
    rw [one_pow,one_mul]
  map_mul' g h := by
    apply ContinuousLinearEquiv.ext
    funext x
    change actualWeightedResidualLinear w i (g.val*h.val) x =
      actualWeightedResidualLinear w i g.val (actualWeightedResidualLinear w i h.val x)
    rw [actualWeightedResidualLinear_apply, actualWeightedResidualLinear_apply w i h.val,
      actualWeightedResidualLinear_apply]
    exact (residualAction w i).mul_smul g.val h.val x

theorem actualWeightedResidual_hasFDerivAt (w : Fin n → ℕ) (i : Fin n) (g : Residual w i)
    (x : Transverse i) :
    HasFDerivAt (residualScale w i g) (actualWeightedResidualLinear w i g).toContinuousLinearMap x := by
  have h : (residualScale w i g) =
      ((actualWeightedResidualLinear w i g).toContinuousLinearMap : Transverse i → Transverse i) :=
    funext fun y => (actualWeightedResidualLinear_apply w i g y).symm
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

theorem actualWeightedStabilizer_fderiv (w : Fin n → ℕ) (i : Fin n) (v : Transverse i)
    (g : actualWeightedAffineStabilizer w i v) :
    fderiv ℂ (residualScale w i g.val) v = (actualWeightedStabilizerRepresentation w i v g).toContinuousLinearMap :=
  (actualWeightedResidual_hasFDerivAt w i g.val v).fderiv

theorem actualWeightedStabilizer_real_fderiv (w : Fin n → ℕ) (i : Fin n) (v : Transverse i)
    (g : actualWeightedAffineStabilizer w i v) :
    fderiv ℝ (residualScale w i g.val) v =
      (actualWeightedStabilizerRepresentation w i v g).toContinuousLinearMap.restrictScalars ℝ :=
  ((actualWeightedResidual_hasFDerivAt w i g.val v).restrictScalars ℝ).fderiv

/-- Exact affine centering of the actual restricted action on the actual
ball. The identity uses the true fixed point, not a linearization assumption. -/
theorem actualWeightedStabilizerBall_center_conjugacy (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (g : actualWeightedAffineStabilizer w i v)
    (x : ActualWeightedStabilizerBall i v r) :
    letI := actualWeightedStabilizerBallAction w i hi v r
    (g • x).val - v = (actualWeightedStabilizerRepresentation w i v g) (x.val - v) := by
  let L := actualWeightedResidualLinear w i g.val
  have hFix : L v = v :=
    (actualWeightedResidualLinear_apply w i g.val v).trans
      ((actualWeightedAffineStabilizer_mem w i v g.val).1 g.property)
  change residualScale w i g.val x.val - v = L (x.val - v)
  rw [map_sub,hFix,actualWeightedResidualLinear_apply]

#print axioms actualWeightedStabilizerRepresentation
#print axioms actualWeightedStabilizer_fderiv
#print axioms actualWeightedStabilizer_real_fderiv
#print axioms actualWeightedStabilizerBall_center_conjugacy

end CannasHarness.Chapter24ActualWeightedStabilizerRepresentation
