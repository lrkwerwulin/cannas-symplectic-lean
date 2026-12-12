import CannasHarness.Chapter28ActualFullStabilizerProductTorus
import CannasHarness.Chapter28ActualCircleProductPeriods
/-! Actual global full-H exponential/one-parameter maps transported
through the proved SAME character group/homeomorphism. Native original
smoothness and tangent realization are proved downstream, not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualNativeStabilizerExponential
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28ActualCharacterNativeFullRank
open CannasHarness.Chapter28CircleProductOpenImage
open CannasHarness.Chapter28ActualFullStabilizerProductTorus
open CannasHarness.Chapter28ActualCircleProductPeriods
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (F : ActualOrbitLocalFactorization ψ p)
local notation "N" => NativeHermitianModel (actualSliceHermitianData eta S)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "rhoN" => actualHermitianSliceUnitaryRepresentation eta hPres S


variable [IsMulCommutative G]
local notation "hcN" => actualHermitianSliceUnitaryRepresentation_orbit_continuous eta hPres S
local notation "eN" => nativeTrueCharacterOrthonormalBasis rhoN hcN




variable [FiniteDimensional ℝ D] [PreconnectedSpace M]
  (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
  (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E)

/-- Genuine actual full-H group-valued map, using the true native
angular derivative, rather than an abstract identified tangent. -/
def actualNativeStabilizerExponential (b : K) : ↥(ψ.stabilizer p) :=
  (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm
    (nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b))

theorem actualNativeStabilizerExponential_coordinates (b : K) :
    actualOrthonormalCharacterHom eta hPres S
      (actualNativeStabilizerExponential eta hPres S F hEff hHalf b)=
    nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b) :=
  (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).apply_symm_apply _

theorem actualNativeStabilizerExponential_zero :
    actualNativeStabilizerExponential eta hPres S F hEff hHalf 0=1 := by
  apply actualFullStabilizerCharacterHom_injective eta hPres S hEff
  rw [actualNativeStabilizerExponential_coordinates,map_zero,nativeCircleProductExp_zero,map_one]

theorem actualNativeStabilizerExponential_add (b c : K) :
    actualNativeStabilizerExponential eta hPres S F hEff hHalf (b+c)=
      actualNativeStabilizerExponential eta hPres S F hEff hHalf b*
      actualNativeStabilizerExponential eta hPres S F hEff hHalf c := by
  apply actualFullStabilizerCharacterHom_injective eta hPres S hEff
  rw [map_mul,actualNativeStabilizerExponential_coordinates,actualNativeStabilizerExponential_coordinates,
    actualNativeStabilizerExponential_coordinates,map_add,nativeCircleProductExp_add]

theorem actualNativeStabilizerExponential_continuous :
    Continuous (actualNativeStabilizerExponential eta hPres S F hEff hHalf) :=
  (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm.continuous.comp
    (nativeCircleProductExp_continuous.comp (actualNativeAngularCoordinateJet eta hPres S F).continuous)

theorem actualNativeStabilizerExponential_one_iff (b : K) :
    actualNativeStabilizerExponential eta hPres S F hEff hHalf b=1 ↔
      ∃m : Fin (Module.finrank ℂ N)→ℤ,∀i,
        actualNativeAngularCoordinateJet eta hPres S F b i=(2*Real.pi)*(m i : ℝ) := by
  rw [← (actualFullStabilizerCharacterHom_injective eta hPres S hEff).eq_iff,
    actualNativeStabilizerExponential_coordinates,map_one,nativeCircleProductExp_one_iff]

def actualNativeStabilizerOneParameter (b : K) (t : ℝ) : ↥(ψ.stabilizer p) :=
  actualNativeStabilizerExponential eta hPres S F hEff hHalf (t•b)

theorem actualNativeStabilizerOneParameter_add (b : K) (t s : ℝ) :
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b (t+s)=
      actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t*
      actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b s := by
  unfold actualNativeStabilizerOneParameter
  rw [add_smul,actualNativeStabilizerExponential_add]

theorem actualNativeStabilizerOneParameter_coordinates (b : K) (t : ℝ) (i : Fin (Module.finrank ℂ N)) :
    actualNativeOrthonormalCharacter eta hPres S i
      (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t)=
      Circle.exp (t*actualNativeAngularCoordinateJet eta hPres S F b i) := by
  have h := congrFun (actualNativeStabilizerExponential_coordinates eta hPres S F hEff hHalf (t•b)) i
  change actualNativeOrthonormalCharacter eta hPres S i
    (actualNativeStabilizerExponential eta hPres S F hEff hHalf (t•b))=
      Circle.exp (actualNativeAngularCoordinateJet eta hPres S F (t•b) i) at h
  simpa only [actualNativeStabilizerOneParameter,map_smul,Pi.smul_apply,smul_eq_mul] using h

theorem actualNativeStabilizerOneParameter_fixes (b : K) (t : ℝ) :
    ψ.action (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t).val p=p :=
  (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t).property

end CannasHarness.Chapter28ActualNativeStabilizerExponential
