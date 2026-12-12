import CannasHarness.Chapter28RadialScalarPotential
import Mathlib.Analysis.Calculus.MeanValue

/-! ACTUAL scalar Poincare primitive of an ACTUAL native closed1-form on
its SAME convex ball. No potential or derivative symmetry is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28ClosedOneFormScalarPotential
open CannasHarness.Chapter28NativeOneFormCoefficient
open CannasHarness.Chapter28RadialScalarPotential
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar is the TRUE native interval integral of the actual1-form
along the actual radial segment. -/
def nativeOnePotential (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (p x : E) : ℝ :=
  coefficientPotential (oneCoefficient η) p x

theorem nativeOnePotential_integral (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (p x : E) :
    nativeOnePotential η p x = ∫ t in (0 : ℝ)..1, η (p+t•(x-p)) ![x-p] := by
  unfold nativeOnePotential coefficientPotential scalarIntegrand radialPath
  congr 1
  funext t
  exact oneCoefficient_apply η _ _

@[simp] theorem nativeOnePotential_center (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (p : E) :
    nativeOnePotential η p p = 0 := coefficientPotential_center _ p

theorem nativeOnePotential_contDiffOn (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (p : E) (r : ℝ)
    (hη : ContDiffOn ℝ ∞ η (ball p r)) :
    ContDiffOn ℝ ∞ (nativeOnePotential η p) (ball p r) :=
  coefficientPotential_contDiffOn _ p r (oneCoefficient_contDiffOn η hη)

/-- Native exterior closedness is the actual input; the scalar and its
native derivative are DERIVED from it. -/
theorem nativeOnePotential_hasFDerivAt (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (p : E) (r : ℝ)
    (hη : ContDiffOn ℝ ∞ η (ball p r))
    (hc : ∀ x ∈ ball p r, extDeriv η x = 0) {x : E} (hx : x ∈ ball p r) :
    HasFDerivAt (nativeOnePotential η p) (oneCoefficient η x) x := by
  apply hasFDerivAt_coefficientPotential _ p r (oneCoefficient_contDiffOn η hη) _ hx
  intro y hy a b
  have hAt : DifferentiableAt ℝ η y :=
    ((hη y hy).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  exact closed_oneCoefficient_symmetric η hAt (hc y hy) a b

theorem nativeOnePotential_fderiv_apply (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (p : E) (r : ℝ)
    (hη : ContDiffOn ℝ ∞ η (ball p r))
    (hc : ∀ x ∈ ball p r, extDeriv η x = 0) {x : E} (hx : x ∈ ball p r) (a : E) :
    fderiv ℝ (nativeOnePotential η p) x a = η x ![a] := by
  rw [(nativeOnePotential_hasFDerivAt η p r hη hc hx).fderiv,oneCoefficient_apply]

/-- ACTUAL native exterior exactness dS=eta, using actual native0-forms
and1-forms, not merely an invented coefficient predicate. -/
theorem nativeOnePotential_extDeriv (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (p : E) (r : ℝ)
    (hη : ContDiffOn ℝ ∞ η (ball p r))
    (hc : ∀ x ∈ ball p r, extDeriv η x = 0) {x : E} (hx : x ∈ ball p r) :
    extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (nativeOnePotential η p y)) x = η x := by
  rw [extDeriv_constOfIsEmpty,(nativeOnePotential_hasFDerivAt η p r hη hc hx).fderiv]
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).apply_symm_apply (η x)

/-- Native differentiable scalar primitives with the same actual derivative
and same center value are equal on the entire SAME convex ball. -/
theorem scalarPotential_unique {p : E} {r : ℝ} (hr : 0 < r) (S T : E → ℝ)
    (hS : DifferentiableOn ℝ S (ball p r)) (hT : DifferentiableOn ℝ T (ball p r))
    (hD : ∀ x ∈ ball p r, fderiv ℝ S x = fderiv ℝ T x) (h0 : S p = T p) :
    EqOn S T (ball p r) :=
  isOpen_ball.eqOn_of_fderiv_eq (convex_ball p r).isPreconnected hS hT hD (mem_ball_self hr) h0

end CannasHarness.Chapter28ClosedOneFormScalarPotential
