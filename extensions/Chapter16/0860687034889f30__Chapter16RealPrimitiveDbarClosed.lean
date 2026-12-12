import CannasHarness.Chapter16NativeDbarProjection
import CannasHarness.Chapter28LocalRadialPrimitive

/-! Constructively useful16.5 analytic prerequisite for actual VARIABLE
smooth closed real(1,1)-forms. The original checked radial Bochner integral
is reused, and its native(0,1) part is proved to have genuine vanishing
(0,2) exterior derivative. No dbar primitive or scalar potential is assumed
or claimed. Old radial/Poincare results are reused, not recounted. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16RealPrimitiveDbarClosed
open Ch16NativeDbarProjection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def realPrimitive (W : E → E [⋀^Fin 2]→L[ℝ] ℝ) (p : E) : E → RealDual E :=
  CannasHarness.Chapter28LocalRadialPrimitive.radialPrimitive W p

def antiholoPrimitive (J : E →L[ℝ] E) (W : E → E [⋀^Fin 2]→L[ℝ] ℝ) (p : E) :
    E → E [⋀^Fin 1]→L[ℝ] ℂ := barOne J (realPrimitive W p)

/-- Every actual closed real(1,1)-form on a coordinate neighborhood has a
constructed smooth real primitive whose true(0,1) projection is bar-closed.
The(0,2) projection is the actual alternating idempotent operator above. -/
theorem exists_ball_realPrimitive_dbarClosed (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (W : E → E [⋀^Fin 2]→L[ℝ] ℝ) {U : Set E} (hU : IsOpen U)
    (hW : ContDiffOn ℝ ∞ W U) (hc : ∀ x ∈ U, extDeriv W x = 0)
    (hInv : ∀ x ∈ U, ∀ u v, W x ![J u,J v] = W x ![u,v]) (p : E) (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U ∧
      ContDiffOn ℝ ∞ (realPrimitive W p) (ball p r) ∧ realPrimitive W p p = 0 ∧
      (∀ x ∈ ball p r, extDeriv (realOne (realPrimitive W p)) x = W x) ∧
      ContDiffOn ℝ ∞ (antiholoPrimitive J W p) (ball p r) ∧
      (∀ x ∈ ball p r, ∀ v, antiholoPrimitive J W p x ![J v] =
        -Complex.I * antiholoPrimitive J W p x ![v]) ∧
      ∀ x ∈ ball p r, projection02 J (extDeriv (antiholoPrimitive J W p) x) = 0 := by
  obtain ⟨r,hr,hsub,hl,hd,h0⟩ :=
    CannasHarness.Chapter28LocalRadialPrimitive.exists_ball_radialPrimitive W hU hW hc p hp
  have hDiff (x : E) (hx : x ∈ ball p r) : DifferentiableAt ℝ (realPrimitive W p) x :=
    ((hl x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨r,hr,hsub,hl,h0,?_,barOne_smooth J _ hl,?_,?_⟩
  · intro x hx
    ext vs
    have hvs : vs = ![vs 0,vs 1] := by funext i; fin_cases i <;> rfl
    rw [hvs,realOne_extDeriv_pair _ x (hDiff x hx)]
    exact hd x hx _ _
  · intro x _ v
    exact barOne_antilinear J hJ _ x v
  · intro x hx
    exact projected_derivative_zero J hJ _ x (hDiff x hx) (W x) (hd x hx) (hInv x (hsub hx))

#print axioms exists_ball_realPrimitive_dbarClosed
end CannasHarness.Smooth.Ch16RealPrimitiveDbarClosed
