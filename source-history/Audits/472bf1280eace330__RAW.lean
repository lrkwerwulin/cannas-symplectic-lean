import CannasHarness.Chapter22ActualSO3CotangentGlobal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
namespace CannasHarness.RAW.Chapter22ActualSO3CotangentGlobal

open CannasHarness.Chapter22ActualSO3GramIdentityChart
  CannasHarness.Chapter22ActualSO3GramAtlas
  CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter22ActualSO3CotangentGlobal

attribute [local instance] actualSO3GramChartedSpace

local notation "IB" => (𝓘(ℝ,Position))
local notation "IT" => (ModelWithCorners.prod IB (𝓘(ℝ,Cov)))

/-- Independent literal statement on the original carrier, expanding
both actual cotangent coordinates directly. In particular the second
coordinate uses the derivative of the true inverse group action. -/
theorem actual_inverse_derivative_cotangent_lift_is_jointly_smooth :
    ContMDiff (ModelWithCorners.prod (𝓘(ℝ,Skew)) IT) IT ∞
      (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × NativeCotangent ↦
        (⟨rotationDiffeomorph p.1 p.2.proj,
          p.2.snd.comp (mfderiv IB IB (rotationDiffeomorph p.1).symm
            (rotationDiffeomorph p.1 p.2.proj))⟩ : NativeCotangent)) :=
  originalCotangentRotation_global_smooth

#print axioms actual_inverse_derivative_cotangent_lift_is_jointly_smooth
end CannasHarness.RAW.Chapter22ActualSO3CotangentGlobal
