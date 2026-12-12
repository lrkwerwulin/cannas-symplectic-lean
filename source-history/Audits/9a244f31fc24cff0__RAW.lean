import CannasHarness.Chapter26ActualHW20UnitaryAffineMoment

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex
open scoped Matrix Matrix.Norms.Operator InnerProductSpace ComplexConjugate
open scoped CannasHarness.Smooth.Ch25HW19Unitary
namespace CannasHomework20UnitaryIndependent
open CannasHarness.Smooth.Ch26HW20Hopf
open CannasHarness.Smooth.Ch25HW19Unitary

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin (n+1))
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ
local notation "K" => UnitaryModel (Fin (n+1))
local notation "IP" => inner ℂ
local instance : NormedAddCommGroup K := (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))

theorem raw_native_projective_unitary_orbit_coordinate (i : Fin (n+1)) (X : K)
    (w : A) (t : ℝ) (j : Fin n) :
    let a := (unitaryExp (t • X) : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    let p := (a:M) *ᵥ WithLp.ofLp (bookChartRep i w)
    bookUnitaryPivotOrbit i X (bookChartRep i w) t j = p (i.succAbove j) / p i :=
  bookDehomog_apply i (unitaryRayCurve X (bookChartRep i w) t) j

theorem raw_signed_local_unitary_equation (i : Fin (n+1)) (X : K) (w u : A) :
    let H : A → ℝ := fun a =>
      -(1/2) * (IP (bookChartRep i a) (ambientUnitaryGenerator X (bookChartRep i a))).im /
        (‖a‖^2+1)
    let G := deriv (bookUnitaryPivotOrbit i X (bookChartRep i w)) 0
    let r : ℂ := ((‖w‖^2+1 : ℝ) : ℂ)
    fderiv ℝ H w u = (IP G u / r - IP G w * IP w u / r^2).im := by
  let H : A → ℝ := fun a =>
    -(1/2) * (IP (bookChartRep i a) (ambientUnitaryGenerator X (bookChartRep i a))).im /
      (‖a‖^2+1)
  have h : H = bookAffineUnitaryMoment i X := funext fun a => (bookAffineUnitaryMoment_formula i X a).symm
  change fderiv ℝ H w u =
    (bookAffineFSKernel w (deriv (bookUnitaryPivotOrbit i X (bookChartRep i w)) 0) u).im
  rw [h]
  exact homework20_3_unitary_affine_hamiltonian_equation i X w u

#print axioms raw_native_projective_unitary_orbit_coordinate
#print axioms raw_signed_local_unitary_equation
end CannasHomework20UnitaryIndependent
