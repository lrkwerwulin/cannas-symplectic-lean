import CannasHarness.Chapter22ActualSO3NativeAngular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.RAW.Chapter22ActualSO3NativeAngular

open CannasHarness.Chapter22ActualSO3GramIdentityChart
  CannasHarness.Chapter22ActualSO3GramAtlas
  CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter22ActualSO3CotangentJoint
  CannasHarness.Chapter22ActualSO3CotangentExterior
  CannasHarness.Chapter22ActualSO3NativeAngular

attribute [local instance] actualSO3GramChartedSpace

local notation "IG" => (𝓘(ℝ,Skew))
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

/-- Literal printed components on the original actual phase point and
the actual group differential with no chart-parameter placeholder. -/
theorem signed_original_angular_component_on_real_cotangent_bundle
    (a x y : Position) (v : W) :
    let q := phaseRieszPack (x,y)
    nativeCanonicalTwo q
      ![mfderiv IG IT (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          nativeCotangentRotation g q) 1 (bookAxialSkew a),v] =
      mfderiv IT (𝓘(ℝ,ℝ))
        (fun r : NativeCotangent ↦ rieszCovector (bookCross r.proj (rieszVector r.snd)) a) q v :=
  actualSO3Orbit_matches_actual_angular_Hamilton_equation a (phaseRieszPack (x,y)) v

#print axioms signed_original_angular_component_on_real_cotangent_bundle
end CannasHarness.RAW.Chapter22ActualSO3NativeAngular
