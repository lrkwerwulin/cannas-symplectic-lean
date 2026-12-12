import CannasHarness.Chapter18ActualLocalHamiltonianFromPreservingFlow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Interval
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch18RadialPrimitive
open CannasHarness.Smooth.Ch18ActualFlowPreservation

theorem audit_actual_literal_radial_interval_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E→E→L[ℝ]ℝ) (p : E) (U : Set E) (hO : IsOpen U) (hStar : StarConvex ℝ p U)
    (hA : ContDiffOn ℝ ∞ A U)
    (hC : ∀ x∈U, ∀ u v : E, fderiv ℝ A x u v=fderiv ℝ A x v u)
    (x : E) (hx : x∈U) :
    HasFDerivAt (fun z : E => ∫ t in (0:ℝ)..1, A (p+t • (z-p)) (z-p)) (A x) x :=
  actual_star_radial_potential_hasFDerivAt A p hO hStar hA hC x hx

theorem audit_actual_radial_quadratic_normalization (x : ℝ) :
    starRadialPotential (fun z : ℝ => z • ContinuousLinearMap.id ℝ ℝ) 0 x=x^2/2 := by
  have hEq (t : ℝ) :
      starRadialIntegrand (fun z : ℝ => z • ContinuousLinearMap.id ℝ ℝ) 0 (x,t)=t*x*x := by
    simp [starRadialIntegrand,starRadialPoint,smul_eq_mul]
  let G : ℝ→ℝ := fun t => t*t*(x*x)/2
  have hD (t : ℝ) : HasDerivAt G (t*x*x) t := by
    have h := (((hasDerivAt_id t).mul (hasDerivAt_id t)).mul_const (x*x)).div_const 2
    change HasDerivAt G ((1*t+t*1)*(x*x)/2) t at h
    have he : (1*t+t*1)*(x*x)/2=t*x*x := by ring
    rw [he] at h
    exact h
  have hInt : IntervalIntegrable (fun t : ℝ => t*x*x) volume 0 1 :=
    ((continuous_id.mul continuous_const).mul continuous_const).intervalIntegrable _ _
  rw [starRadialPotential,intervalIntegral.integral_congr (fun t _ => hEq t),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) hInt]
  dsimp [G]
  ring

section GenuineM
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem audit_actual_open_local_Hamiltonian_without_primitive_input
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLoc : ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      x∈V ∧ ActualOriginalLocalFlowOn X Φ T V ∧
      (∀ t∈T, ∀ z∈V, Form.pullback (fun q : M => Φ (t,q)) w.form z=w.form z))
    (p : M) :
    ∃ (U : Set M) (H : M→ℝ), IsOpen U ∧ p∈U ∧ ContMDiffOn IE IR ∞ H U ∧ H p=0 ∧
      ∀ x∈U, ∀ v : TangentSpace IE x, w.form x ![X x,v]=mfderiv IE IR H x v :=
  actual_native_preserving_flow_is_hamiltonian_near_each_point w X hLoc p
end GenuineM

#print axioms audit_actual_literal_radial_interval_derivative
#print axioms audit_actual_radial_quadratic_normalization
#print axioms audit_actual_open_local_Hamiltonian_without_primitive_input
