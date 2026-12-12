import CannasHarness.Chapter21ActualHW16HermitianOrbitCoordinateSymplectic

/-! Actual coordinate changes for a fixed orbit preserve the exact local
trace-derived two-forms. All local representatives therefore describe
one tensor as opposed to a choice-dependent collection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open Filter
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

omit [DecidableEq ι] in
private theorem hw16OrbitVelocityForm_of_same_ambient {y z : H} (h : y = z)
    (v w : hw16LiftableOrbitVelocities y) (v' w' : hw16LiftableOrbitVelocities z)
    (hv : (v:H) = (v':H)) (hw : (w:H) = (w':H)) :
    hw16OrbitVelocityForm y v w = hw16OrbitVelocityForm z v' w' := by
  subst z
  have hv' : v = v' := Subtype.ext hv
  have hw' : w = w' := Subtype.ext hw
  rw [hv',hw']

namespace Hw16OrbitClosedFormPatch

def coordinateTransition {ξ η ζ : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (Q : Hw16OrbitClosedFormPatch ξ ζ) :
    hw16LiftableOrbitVelocities η → hw16LiftableOrbitVelocities ζ :=
  Q.coordinateInverse ∘ P.coordinateMap

theorem coordinateTransition_smoothAt {ξ η ζ : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (Q : Hw16OrbitClosedFormPatch ξ ζ) (x : hw16LiftableOrbitVelocities η)
    (hx : x ∈ P.coordinateDomain) (hQ : P.coordinateMap x ∈ Q.slice.chart.target) :
    ContDiffAt ℝ ∞ (P.coordinateTransition Q) x :=
  (Q.coordinateInverse_smooth.contDiffAt (Q.slice.chart.open_target.mem_nhds hQ)).comp x
    (P.coordinateMap_smooth.contDiffAt (P.coordinateDomain_open.mem_nhds hx))

theorem coordinateTransition_mem_target_domain {ξ η ζ : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (Q : Hw16OrbitClosedFormPatch ξ ζ) (x : hw16LiftableOrbitVelocities η)
    (hx : x ∈ P.coordinateDomain) (hQ : P.coordinateMap x ∈ Q.slice.chart.target) :
    P.coordinateTransition Q x ∈ Q.coordinateDomain := by
  have h0 := (Q.straightens_fixed _ hQ).1 (P.coordinateMap_mem_orbit x hx)
  have h1 : (P.coordinateTransition Q x,(0:Q.slice.normal)) =
      Q.slice.chart.symm (P.coordinateMap x) := Prod.ext rfl h0.symm
  change (P.coordinateTransition Q x,(0:Q.slice.normal)) ∈ Q.slice.chart.source
  rw [h1]
  exact Q.slice.chart.map_target hQ

theorem coordinateTransition_inverse {ξ η ζ : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (Q : Hw16OrbitClosedFormPatch ξ ζ) (x : hw16LiftableOrbitVelocities η)
    (hx : x ∈ P.coordinateDomain) (hQ : P.coordinateMap x ∈ Q.slice.chart.target) :
    Q.coordinateTransition P (P.coordinateTransition Q x) = x := by
  change P.coordinateInverse (Q.coordinateMap (Q.coordinateInverse (P.coordinateMap x))) = x
  rw [Q.coordinateMap_inverse _ hQ (P.coordinateMap_mem_orbit x hx),P.coordinateInverse_map x hx]

theorem coordinateTransition_preserves_twoForm {ξ η ζ : H} (P : Hw16OrbitClosedFormPatch ξ η)
    (Q : Hw16OrbitClosedFormPatch ξ ζ) (x : hw16LiftableOrbitVelocities η)
    (hx : x ∈ P.coordinateDomain) (hQ : P.coordinateMap x ∈ Q.slice.chart.target)
    (v w : hw16LiftableOrbitVelocities η) :
    Q.coordinateTwoForm (P.coordinateTransition Q x)
      ![fderiv ℝ (P.coordinateTransition Q) x v, fderiv ℝ (P.coordinateTransition Q) x w] =
      P.coordinateTwoForm x ![v,w] := by
  let τ := P.coordinateTransition Q
  let y := τ x
  have hy := P.coordinateTransition_mem_target_domain Q x hx hQ
  have hz : Q.coordinateMap y = P.coordinateMap x :=
    Q.coordinateMap_inverse _ hQ (P.coordinateMap_mem_orbit x hx)
  have h1 := P.coordinateTransition_smoothAt Q x hx hQ
  have h2 := Q.coordinateMap_smooth.contDiffAt (Q.coordinateDomain_open.mem_nhds hy)
  have h3 := P.coordinateMap_smooth.contDiffAt (P.coordinateDomain_open.mem_nhds hx)
  have hnear : ∀ᶠ z in 𝓝 x, P.coordinateMap z ∈ Q.slice.chart.target :=
    h3.continuousAt (Q.slice.chart.open_target.mem_nhds hQ)
  have he : Q.coordinateMap ∘ τ =ᶠ[𝓝 x] P.coordinateMap := by
    filter_upwards [hnear,P.coordinateDomain_open.mem_nhds hx] with z hz hz'
    exact Q.coordinateMap_inverse _ hz (P.coordinateMap_mem_orbit z hz')
  have hDf := (((h2.differentiableAt (by simp)).hasFDerivAt.comp x
    (h1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he.symm).unique
      (h3.differentiableAt (by simp)).hasFDerivAt
  have hdv := DFunLike.congr_fun hDf v
  have hdw := DFunLike.congr_fun hDf w
  rw [Q.coordinateTwoForm_eq_orbit y hy,P.coordinateTwoForm_eq_orbit x hx]
  exact hw16OrbitVelocityForm_of_same_ambient hz _ _ _ _ hdv hdw

end Hw16OrbitClosedFormPatch

#print axioms Hw16OrbitClosedFormPatch.coordinateTransition_smoothAt
#print axioms Hw16OrbitClosedFormPatch.coordinateTransition_inverse
#print axioms Hw16OrbitClosedFormPatch.coordinateTransition_preserves_twoForm
end CannasHarness.Smooth.Ch21HW16
