import CannasHarness.Chapter22ActualSO3NativeExponentialClock

/-! The actual all-time orbit of the original §22.1 exponential,
lifted to the same native §22.4 cotangent manifold. This does not
substitute a Euclidean ODE or infer an abstract complete-flow theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
noncomputable section

open Function Bundle
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3NativeExponentialFlow
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
open Chapter22ActualSO3CotangentLift (Position Cov NativeCotangent nativeCotangentRotation
  nativeCotangentRotation_one nativeCotangentRotation_mul)
open Chapter22ActualSO3CotangentGlobal Chapter22ActualSO3NativeAngular
  Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3NativeExponentialClock
open Chapter22ActualSO3CotangentExterior (nativeCanonicalTwo)
local instance : ChartedSpace Skew SO3 := actualSO3GramChartedSpace
local notation "IG" => 𝓘(ℝ,Skew)
local instance : IsManifold IG ∞ SO3 := actualSO3Gram_isManifold
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
local notation "W" => Position × Cov

def actualAngularExpFlow (A : Skew) (t : ℝ) (q : NativeCotangent) : NativeCotangent :=
  nativeCotangentRotation (actualGramExpClock A t) q

def actualAngularExpField (A : Skew) (q : NativeCotangent) : W :=
  mfderiv IG IT (actualSO3Orbit q) 1 A

@[simp] theorem actualAngularExpFlow_zero (A : Skew) (q : NativeCotangent) :
    actualAngularExpFlow A 0 q = q := by
  rw [actualAngularExpFlow,actualGramExpClock_zero,nativeCotangentRotation_one]

theorem actualAngularExpFlow_add (A : Skew) (s t : ℝ) (q : NativeCotangent) :
    actualAngularExpFlow A (s+t) q = actualAngularExpFlow A s (actualAngularExpFlow A t q) := by
  unfold actualAngularExpFlow
  rw [actualGramExpClock_add]
  exact nativeCotangentRotation_mul (actualGramExpClock A s) (actualGramExpClock A t) q

theorem actualAngularExpFlow_clock_smooth (A : Skew) (q : NativeCotangent) :
    ContMDiff IR IT ∞ (fun t : ℝ => actualAngularExpFlow A t q) := by
  have hh : ContMDiff IR IT ∞ (actualSO3Orbit q ∘ actualGramExpClock A) :=
    (actualSO3Orbit_isSmooth q).comp (actualGramExpClock_smooth A)
  exact hh

/-- Actual unit-time tangent on the same cotangent manifold at every
time, obtained by recentering the original trajectory at that time. -/
theorem actualAngularExpFlow_derivative (A : Skew) (q : NativeCotangent) (t : ℝ) :
    (mfderiv IR IT (fun s => actualAngularExpFlow A s q) t (1 : ℝ) : W) =
      actualAngularExpField A (actualAngularExpFlow A t q) := by
  let p := actualAngularExpFlow A t q
  let C := fun s => actualAngularExpFlow A s p
  let S := fun s : ℝ => s-t
  have he : (fun s => actualAngularExpFlow A s q) = C ∘ S := by
    funext s
    change actualAngularExpFlow A s q =
      actualAngularExpFlow A (s-t) (actualAngularExpFlow A t q)
    rw [← actualAngularExpFlow_add,sub_add_cancel]
  have hS : HasMFDerivAt IR IR S t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).sub_const t).hasMFDerivAt
  have hC : MDifferentiableAt IR IT C (S t) :=
    (actualAngularExpFlow_clock_smooth A p (S t)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (f := S) (g := C) t hC hS.mdifferentiableAt (1 : ℝ)
  rw [hS.mfderiv] at h
  have hs : S t = 0 := sub_self t
  change (mfderiv IR IT (C ∘ S) t (1 : ℝ) : W) =
    mfderiv IR IT C (S t) (1 : ℝ) at h
  rw [he]
  exact h.trans ((congrArg (fun s : ℝ => (mfderiv IR IT C s (1 : ℝ) : W)) hs).trans
    (actualGramExpCotangent_generator A p))

/-- The actual Hamilton equation now holds along the full literal
exponential orbit, with the same sign and the same moment component. -/
theorem actualAngularExpFlow_Hamilton_all_time (A : Skew) (q : NativeCotangent) (t : ℝ) (v : W) :
    nativeCanonicalTwo (actualAngularExpFlow A t q)
      ![(mfderiv IR IT (fun s => actualAngularExpFlow A s q) t (1 : ℝ) : W),v] =
      mfderiv IT IR (fun p : NativeCotangent => actualSO3AngularDual p A)
        (actualAngularExpFlow A t q) v := by
  rw [actualAngularExpFlow_derivative]
  exact actualSO3AngularDual_Hamilton A (actualAngularExpFlow A t q) v

#print axioms actualAngularExpFlow_add
#print axioms actualAngularExpFlow_clock_smooth
#print axioms actualAngularExpFlow_derivative
#print axioms actualAngularExpFlow_Hamilton_all_time
end CannasHarness.Chapter22ActualSO3NativeExponentialFlow
