import CannasHarness.Chapter22ActualSO3CotangentLift
import CannasHarness.Chapter22ActualSO3NativeFreeKinetic
import CannasHarness.Chapter22ActualSO3NativeFreeFlow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Chapter22ActualSO3NativeFreeFlowRaw
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3NativeCotangentComoment
  Chapter22ActualSO3NativeFreeKinetic Chapter22ActualSO3NativeFreeFlow
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))

theorem raw_literal_free_flight_equation (m : ℝ) (q : NativeCotangent) (t : ℝ) :
    (mfderiv IR IT
        (fun s : ℝ => cotPack (q.proj + s • (m⁻¹ • rieszVector q.snd),q.snd))
        t (1 : ℝ) : Position × Cov) =
      actualNativeCotangentHamiltonian (actualFreeKinetic m)
        (cotPack (q.proj + t • (m⁻¹ • rieszVector q.snd),q.snd)) :=
  actualFreeFlow_solves_kinetic m q t

theorem raw_literal_free_flight_unique (m : ℝ) (γ : ℝ → NativeCotangent)
    (hγ : MDifferentiable IR IT γ)
    (hode : ∀ s : ℝ, (mfderiv IR IT γ s (1 : ℝ) : Position × Cov) =
      actualNativeCotangentHamiltonian (actualFreeKinetic m) (γ s)) (t : ℝ) :
    γ t = cotPack ((γ 0).proj + t • (m⁻¹ • rieszVector (γ 0).snd),(γ 0).snd) :=
  actualFreeFlow_unique_whole_clock m γ hγ hode t

#print axioms raw_literal_free_flight_equation
#print axioms raw_literal_free_flight_unique
end CannasHarness.Chapter22ActualSO3NativeFreeFlowRaw
