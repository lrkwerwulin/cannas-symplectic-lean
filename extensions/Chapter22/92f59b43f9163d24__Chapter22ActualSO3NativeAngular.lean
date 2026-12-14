import CannasHarness.Chapter22ActualSO3CotangentGlobal
import CannasHarness.Chapter22ActualSO3CotangentExterior

/-! Cannas da Silva §22.4 b009 and next page b001. The actual
differential of the original group orbit on the accepted Gram
manifold gives the printed angular Hamiltonian equation for the
same native −dα. No coadjoint or full moment-map class is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3NativeAngular

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentJoint
  Chapter22ActualSO3CotangentGlobal Chapter22ActualSO3CotangentExterior

local notation "IG" => (𝓘(ℝ,Skew))
local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

/-- Genuine group orbit of the given actual cotangent point. -/
def actualSO3Orbit (q : NativeCotangent) (g : Rotation) : NativeCotangent :=
  originalCotangentRotation (g,q)

theorem actualSO3Orbit_isSmooth (q : NativeCotangent) :
    ContMDiff IG IT ∞ (actualSO3Orbit q) := by
  have h : ContMDiff IG (ModelWithCorners.prod IG IT) ∞ (fun g : Rotation ↦ (g,q)) :=
    (contMDiff_id : ContMDiff IG IG ∞ (@id Rotation)).prodMk contMDiff_const
  exact originalCotangentRotation_global_smooth.comp h

private theorem groupExtChartAt_one_center :
    extChartAt IG (1:Rotation) (1:Rotation) = 0 := by
  rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp,actualSO3Gram_chartAt,
    translatedGramChart_at_one]
  exact actualSO3IdentityGramChart_at_one.2

private theorem groupExtChartAt_one_inverse :
    ((extChartAt IG (1:Rotation)).symm : Skew → Rotation) = actualSO3IdentityGramChart.symm := by
  rw [extChartAt_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id,
    actualSO3Gram_chartAt,translatedGramChart_at_one]

/-- This derivative is at the identity of the actual group manifold,
not merely of an independently parameterized matrix-valued orbit. -/
theorem actualSO3Orbit_hasMFDerivAt_one (q : NativeCotangent) :
    HasMFDerivAt IG IT (actualSO3Orbit q) (1:Rotation) (gramCotangentVelocity q) := by
  refine ⟨(actualSO3Orbit_isSmooth q).continuous.continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ,groupExtChartAt_one_center]
  have h : writtenInExtChartAt IG IT (1:Rotation) (actualSO3Orbit q) =
      cotCoords ∘ gramCotangentOrbit q := by
    funext X
    simp only [writtenInExtChartAt,Function.comp_apply,groupExtChartAt_one_inverse,
      cotangent_extChart_coordinates,actualSO3Orbit,originalCotangentRotation,
      gramCotangentOrbit,gramJointRotation]
  rw [h]
  exact gramCotangentOrbit_hasFDerivAt_in_native_chart q

/-- At every original native cotangent point the original axial
skew element generates the same vector used in the signed −dα computation. -/
theorem actualSO3Orbit_derivative_axial (a : Position) (q : NativeCotangent) :
    mfderiv IG IT (actualSO3Orbit q) (1:Rotation) (bookAxialSkew a) =
      nativeAngularTangent a q := by
  rw [(actualSO3Orbit_hasMFDerivAt_one q).mfderiv]
  change gramCotangentVelocity q (bookAxialSkew a) =
    (bookCross a q.proj,rieszCovector (bookCross a (rieszVector q.snd)))
  rw [gramCotangentVelocity_coordinates,gramSkewAt_bookAxial,gramSkewAt_bookAxial]

/-- The printed vector μ(x,y)=x×y, with y read in the genuine Riesz
dual of the actual covector fiber. -/
def actualNativeAngularMomentum (q : NativeCotangent) : Position :=
  bookCross q.proj (rieszVector q.snd)

def actualNativeAngularMomentumComponent (a : Position) (q : NativeCotangent) : ℝ :=
  rieszCovector (actualNativeAngularMomentum q) a

theorem actualNativeAngularMomentumComponent_eq (a : Position) :
    actualNativeAngularMomentumComponent a = nativeAngularHamiltonian a := by
  funext q
  obtain ⟨⟨x,y⟩,hp⟩ := phaseRieszEquiv.surjective q
  change phaseRieszPack (x,y) = q at hp
  rw [← hp,nativeAngularHamiltonian_printed]
  change rieszCovector (bookCross x (rieszVector (rieszCovector y))) a =
    rieszCovector (bookCross x y) a
  rw [rieszVector_covector]

/-- The actual group infinitesimal action and the same native −dα
satisfy the Hamilton equation of the printed angular component. -/
theorem actualSO3Orbit_matches_actual_angular_Hamilton_equation
    (a : Position) (q : NativeCotangent) (v : W) :
    nativeCanonicalTwo q ![mfderiv IG IT (actualSO3Orbit q) (1:Rotation) (bookAxialSkew a),v] =
      mfderiv IT IR (actualNativeAngularMomentumComponent a) q v := by
  rw [actualSO3Orbit_derivative_axial,actualNativeAngularMomentumComponent_eq]
  exact nativeAngular_contract_negative_exterior a q v

#print axioms actualSO3Orbit_isSmooth
#print axioms actualSO3Orbit_hasMFDerivAt_one
#print axioms actualSO3Orbit_derivative_axial
#print axioms actualNativeAngularMomentumComponent_eq
#print axioms actualSO3Orbit_matches_actual_angular_Hamilton_equation
end CannasHarness.Chapter22ActualSO3NativeAngular
