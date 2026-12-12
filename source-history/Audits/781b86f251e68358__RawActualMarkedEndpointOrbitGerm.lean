import CannasHarness.Chapter28ActualMarkedEndpointOrbitGerm
import CannasHarness.Chapter29StandardCircleProductManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
namespace ActualMarkedEndpointOrbitGermRAW
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMarkedEndpointOrbitGerm
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "A" => (Fin 2→Circle)
local notation "D" => CircleProductModel (Fin 2)
local notation "IA" => 𝓘(ℝ,D)
local instance rawAtlas : ChartedSpace D A := standardCircleProductChartedSpace (Fin 2)
local instance rawLie : LieGroup IA ∞ A := standardCircleProductLieGroup (Fin 2)

def rawActualTwoPhase : SmoothAction D A D A where
  action g x := g*x
  one := one_mul
  mul := mul_assoc
  smooth := contMDiff_fst.mul contMDiff_snd

theorem raw_original_native_action_compose_two_phases (g h p : A) :
    letI := actualNativeMomentComparisonMulAction rawActualTwoPhase
    g•(h•p)=(g*h)*p :=
  (mul_assoc g h p).symm

end ActualMarkedEndpointOrbitGermRAW

#print axioms CannasHarness.Chapter28ActualMarkedEndpointOrbitGerm.actualNativeMomentComparisonMulAction
#print axioms CannasHarness.Chapter28ActualMarkedEndpointOrbitGerm.exists_actualMarkedEndpointOrbitGerm
#print axioms ActualMarkedEndpointOrbitGermRAW.raw_original_native_action_compose_two_phases
