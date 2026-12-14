import CannasHarness.Chapter22ActualSO3CotangentLift
import CannasHarness.Chapter22ActualSO3CotangentExterior
import CannasHarness.Chapter22ActualSO3GramIdentityChart
import CannasHarness.Chapter22ActualSO3GramAtlas
import CannasHarness.Chapter22ActualSO3NativeAngular
import CannasHarness.Chapter22ActualSO3CoadjointAngular
import CannasHarness.Chapter22ActualSO3NativeExponentialClock
import CannasHarness.Chapter22ActualSO3NativeExponentialFlow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter22ActualSO3NativeExponentialFlowRaw
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
open Chapter22ActualSO3CotangentLift (Position Cov NativeCotangent nativeCotangentRotation)
open Chapter22ActualSO3CotangentExterior Chapter22ActualSO3NativeAngular
  Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3NativeExponentialClock
  Chapter22ActualSO3NativeExponentialFlow
local instance : ChartedSpace Skew SO3 := actualSO3GramChartedSpace
local notation "IG" => 𝓘(ℝ,Skew)
local instance : IsManifold IG ∞ SO3 := actualSO3Gram_isManifold
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))

theorem raw_literal_exp_angular_integral_curve (A : Skew) (q : NativeCotangent) (t : ℝ) :
    (mfderiv IR IT (fun s : ℝ => nativeCotangentRotation (actualGramExpClock A s) q)
      t (1 : ℝ) : Position × Cov) =
      mfderiv IG IT (actualSO3Orbit (nativeCotangentRotation (actualGramExpClock A t) q)) 1 A :=
  actualAngularExpFlow_derivative A q t

theorem raw_literal_exp_orbit_Hamilton_all_time (A : Skew) (q : NativeCotangent)
    (t : ℝ) (v : Position × Cov) :
    (-nativeTautologicalExterior (nativeCotangentRotation (actualGramExpClock A t) q))
      ![(mfderiv IR IT (fun s : ℝ => nativeCotangentRotation (actualGramExpClock A s) q)
        t (1 : ℝ) : Position × Cov),v] =
      mfderiv IT IR (fun p : NativeCotangent => actualSO3AngularDual p A)
        (nativeCotangentRotation (actualGramExpClock A t) q) v :=
  actualAngularExpFlow_Hamilton_all_time A q t v

#print axioms raw_literal_exp_angular_integral_curve
#print axioms raw_literal_exp_orbit_Hamilton_all_time
end CannasHarness.Chapter22ActualSO3NativeExponentialFlowRaw
