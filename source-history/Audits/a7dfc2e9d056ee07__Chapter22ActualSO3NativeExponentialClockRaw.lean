import CannasHarness.Chapter22ActualSO3CotangentLift
import CannasHarness.Chapter22ActualSO3CotangentExterior
import CannasHarness.Chapter22ActualSO3GramIdentityChart
import CannasHarness.Chapter22ActualSO3GramAtlas
import CannasHarness.Chapter22ActualSO3CoadjointAngular
import CannasHarness.Chapter22ActualSO3NativeExponentialClock

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NormedSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter22ActualSO3NativeExponentialClockRaw
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
open Chapter22ActualSO3CotangentLift (Position Cov NativeCotangent nativeCotangentRotation)
open Chapter22ActualSO3CotangentExterior Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3NativeExponentialClock
local instance : ChartedSpace Skew SO3 := actualSO3GramChartedSpace
local notation "IG" => 𝓘(ℝ,Skew)
local instance : IsManifold IG ∞ SO3 := actualSO3Gram_isManifold
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))

theorem raw_literal_actual_exp_and_tangent (A : Skew) :
    (∀ t : ℝ, (actualGramExpClock A t).val = exp (t • A.val)) ∧
      (mfderiv IR IG (actualGramExpClock A) (0 : ℝ) (1 : ℝ) : Skew) = A := by
  refine ⟨actualGramExpClock_val A,?_⟩
  have h := DFunLike.congr_fun (actualGramExpClock_hasMFDerivAt_zero A).mfderiv (1 : ℝ)
  exact h.trans (one_smul ℝ A)

theorem raw_literal_exp_orbit_moment (A : Skew) (q : NativeCotangent) (v : Position × Cov) :
    (-nativeTautologicalExterior q)
      ![(mfderiv IR IT (fun t : ℝ => nativeCotangentRotation (actualGramExpClock A t) q)
        (0 : ℝ) (1 : ℝ) : Position × Cov),v] =
      mfderiv IT IR (fun p : NativeCotangent => actualSO3AngularDual p A) q v :=
  actualGramExpCotangent_Hamilton A q v

#print axioms raw_literal_actual_exp_and_tangent
#print axioms raw_literal_exp_orbit_moment
end CannasHarness.Chapter22ActualSO3NativeExponentialClockRaw
