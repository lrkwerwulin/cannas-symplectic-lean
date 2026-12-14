import CannasHarness.Chapter22ActualSO3CotangentLift
import CannasHarness.Chapter22ActualSO3CotangentExterior
import CannasHarness.Chapter22ActualSO3GramIdentityChart
import CannasHarness.Chapter22ActualSO3GramAdjoint
import CannasHarness.Chapter22ActualSO3GramInfinitesimalAdjoint
import CannasHarness.Chapter22ActualSO3CoadjointAngular
import CannasHarness.Chapter22ActualSO3NativeCotangentComoment
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3NativeCotangentComoment.Raw
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3GramInfinitesimalAdjoint Chapter22ActualSO3CoadjointAngular
open Chapter22ActualSO3GramIdentityChart (Skew)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
local notation "IR" => 𝓘(ℝ,ℝ)

theorem literal_native_cotangent_negative_exterior_pairing
    (q : NativeCotangent) (u v : Position × Cov) :
    actualNativeCanonicalContraction u v = (-nativeTautologicalExterior q) ![u,v] :=
  actualNativeCanonicalContraction_eval q u v

theorem literal_native_angular_comoment (A B : Skew) (q : NativeCotangent) :
    let U : Position × Cov := actualNativeCanonicalContraction.symm
      (mfderiv IT IR (fun z => actualSO3AngularDual z A) q)
    let V : Position × Cov := actualNativeCanonicalContraction.symm
      (mfderiv IT IR (fun z => actualSO3AngularDual z B) q)
    (-nativeTautologicalExterior q) ![U,V] = actualSO3AngularDual q (actualGramCommutator A B) :=
  actualNativeSO3Comoment_poisson A B q

#print axioms literal_native_cotangent_negative_exterior_pairing
#print axioms literal_native_angular_comoment
end CannasHarness.Chapter22ActualSO3NativeCotangentComoment.Raw
