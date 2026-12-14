import CannasHarness.Chapter20ActualLocalHamiltonEulerLagrange

/- Literal local partial formulas and the original restricted real-clock equations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualLocalHamiltonEulerLagrange

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance
open CannasHarness.Chapter20ActualLocalHamiltonEulerLagrange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem raw_printed_first_partials_on_the_open
    (U : Set E) (hU : IsOpen U) (F : E × E → ℝ)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hb : FibersBijective U F) (hnd : FibersRegular U F)
    (x v dx : E) (hx : x ∈ U) (dξ : E →L[ℝ] ℝ) :
    let p := (x,fderiv ℝ (fun w : E => F (x,w)) v)
    fderiv ℝ (hamiltonianOn U F hb) p (dx,0) =
      -(fderiv ℝ (fun y : E => F (y,v)) x dx) ∧
    fderiv ℝ (hamiltonianOn U F hb) p (0,dξ) = dξ v :=
  local_hamiltonian_first_partials U hU F hf hb hnd
    (⟨hx,trivial⟩ : (x,v) ∈ tangentProduct U E) dx dξ

theorem raw_printed_signed_curve_equations_on_the_actual_clock
    (U : Set E) (hU : IsOpen U) (F : E × E → ℝ)
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hb : FibersBijective U F) (hnd : FibersRegular U F)
    (S : Set ℝ) (q : ℝ → E) (hqU : MapsTo q S U) (hq : DifferentiableOn ℝ q S) :
    let phaseCurve := fun t => (q t, fderiv ℝ (fun w : E => F (q t,w)) (derivWithin q S t))
    (∀ t ∈ S, HasDerivWithinAt phaseCurve
      (nativeHamiltonVector (fderiv ℝ (hamiltonianOn U F hb) (phaseCurve t))) S t) ↔
    (∀ t ∈ S, HasDerivWithinAt (fun s => (phaseCurve s).2)
      (fderiv ℝ (fun x : E => F (x,derivWithin q S t)) (q t)) S t) :=
  actual_local_clock_hamilton_iff_euler_lagrange U hU F hf hb hnd S q hqU hq

#print axioms raw_printed_first_partials_on_the_open
#print axioms raw_printed_signed_curve_equations_on_the_actual_clock

end CannasHarness.RAW.Chapter20ActualLocalHamiltonEulerLagrange
