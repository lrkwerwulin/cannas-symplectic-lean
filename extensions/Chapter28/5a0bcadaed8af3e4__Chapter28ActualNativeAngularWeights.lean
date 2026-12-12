import CannasHarness.Chapter28ActualHermitianKernelFamily
import CannasHarness.Chapter28NativeSignedWeightQuadratic
import CannasHarness.Chapter28CanonicalNativeIsotropyDerivative

/-! Actual native angular weights, true character smoothness on the
original K patch, and exact signed original quadratic momentum. No
stabilizer Lie atlas, integral weight basis or full rank is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28CanonicalNativeIsotropyDerivative
open CannasHarness.Chapter28ActualHermitianKernelFamily
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeRayleighAngularJets
open CannasHarness.Chapter28NativeSignedWeightQuadratic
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

/-- A true isometric common-character basis, fully constructed. -/
def actualNativeOrthonormalBasis : OrthonormalBasis (Fin (Module.finrank ℂ N)) ℂ N := eN

def actualNativeOrthonormalCharacter (i : Fin (Module.finrank ℂ N)) : ↥(ψ.stabilizer p)→ₜ*Circle :=
  nativeOrthonormalCharacter rhoN hcN i

theorem actualNativeOrthonormalBasis_action (h : ↥(ψ.stabilizer p)) (i : Fin (Module.finrank ℂ N)) :
    rhoN h (actualNativeOrthonormalBasis eta hPres S i)=
      (actualNativeOrthonormalCharacter eta hPres S i h : ℂ)•actualNativeOrthonormalBasis eta hPres S i :=
  nativeTrueCharacterOrthonormalBasis_action rhoN hcN h i

def actualNativeAngularWeight (i : Fin (Module.finrank ℂ N)) : K→L[ℝ]ℝ :=
  nativeAngularWeight rhoN hcN (actualHermitianKernelDerivative eta S F) i

/-- The genuine continuous full-H characters have an ACTUAL C∞
Rayleigh formula in the original native stabilizer parameter window. -/
theorem actualOrthonormalCharacter_smoothOn (i : Fin (Module.finrank ℂ N)) :
    ContDiffOn ℝ ∞
      (fun b : K ↦ (nativeOrthonormalCharacter rhoN hcN i (actualKernelStabilizerPatch F b) : ℂ))
      (actualKernelPatchWindow F) := by
  apply (nativeRayleighCharacterValue_smoothOn rhoN hcN (actualHermitianKernelOperators eta S F)
    _ (actualHermitianKernelOperators_smoothOn eta S F) i).congr
  intro b _hb
  exact (nativeRayleighCharacterValue_actual rhoN hcN (actualHermitianKernelOperators eta S F)
    (actualKernelStabilizerPatch F) (actualHermitianKernelOperators_family eta hPres S F) i b).symm

/-- Exact derivative of those same original characters, with no
supplied derivative/rank or periodicity/normalization hypothesis. -/
theorem actualOrthonormalCharacter_hasFDerivAt (i : Fin (Module.finrank ℂ N)) :
    HasFDerivAt
      (fun b : K ↦ (nativeOrthonormalCharacter rhoN hcN i (actualKernelStabilizerPatch F b) : ℂ))
      (nativeRayleighCharacterJet rhoN hcN (actualHermitianKernelDerivative eta S F) i) 0 := by
  apply (nativeRayleighCharacterValue_hasFDerivAt rhoN hcN (actualHermitianKernelOperators eta S F)
    (actualHermitianKernelDerivative eta S F) (actualHermitianKernelDerivative_hasFDerivAt eta S F) i).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun b ↦
    (nativeRayleighCharacterValue_actual rhoN hcN (actualHermitianKernelOperators eta S F)
      (actualKernelStabilizerPatch F) (actualHermitianKernelOperators_family eta hPres S F) i b).symm)

theorem actualOrthonormalCharacter_jet_pure_imaginary (i : Fin (Module.finrank ℂ N)) (b : K) :
    nativeRayleighCharacterJet rhoN hcN (actualHermitianKernelDerivative eta S F) i b=
      Complex.I*(actualNativeAngularWeight eta hPres S F i b : ℂ) :=
  nativeRayleighCharacterJet_pure_imaginary rhoN hcN (actualHermitianKernelOperators eta S F)
    (actualHermitianKernelDerivative eta S F) (actualKernelStabilizerPatch F)
    (actualHermitianKernelOperators_family eta hPres S F)
    (actualHermitianKernelDerivative_hasFDerivAt eta S F) (actualKernelStabilizerPatch_zero F) i b

/-- Literal original B(A_bw,w), not a new diagonal quadratic substituted
as a model. The ambient native derivative comparison fixes the sign. -/
theorem actualNativeAngularWeight_signed_quadratic (b : K) (v : N) :
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v.down b=
      -(1/2 : ℝ)*∑i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S F i b*‖(eN).repr v i‖^2 := by
  have hB : (inner ℂ (actualHermitianKernelDerivative eta S F b v) v).im=
      originalFormBilinear eta.form p (actualKernelIsotropyDerivative F b v.down.val) v.down.val := by
    rw [actualHermitianSlice_pair_imaginary]
    have hn := actualHermitianKernelDerivative_native eta hPres S F b v
    change (actualHermitianKernelDerivative eta S F b v).down.val=_ at hn
    rw [hn]
    exact (originalFormBilinear_apply eta.form p _ _).symm
  change (1/2 : ℝ)*originalFormBilinear eta.form p (actualKernelIsotropyDerivative F b v.down.val) v.down.val=_
  rw [← hB]
  exact nativeAngularWeights_signed_quadratic rhoN hcN (actualHermitianKernelOperators eta S F)
    (actualHermitianKernelDerivative eta S F) (actualKernelStabilizerPatch F)
    (actualHermitianKernelOperators_family eta hPres S F)
    (actualHermitianKernelDerivative_hasFDerivAt eta S F) (actualKernelStabilizerPatch_zero F) b v

/-- Faithfulness is NOT substituted for derivative injectivity. This
proves the exact still-open native kernel that must be eliminated for
full-rank character coordinates and an integral basis later. -/
theorem actualNativeAngularWeight_zero_iff_native_slice_kernel (b : K) :
    (∀i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S F i b=0) ↔
      ∀w : S.W,actualKernelIsotropyDerivative F b w.val=0 := by
  unfold actualNativeAngularWeight
  rw [nativeAngularWeights_zero_iff_infinitesimal_zero rhoN hcN (actualHermitianKernelOperators eta S F)
    (actualHermitianKernelDerivative eta S F) (actualKernelStabilizerPatch F)
    (actualHermitianKernelOperators_family eta hPres S F)
    (actualHermitianKernelDerivative_hasFDerivAt eta S F) (actualKernelStabilizerPatch_zero F)]
  constructor
  · intro hA w
    have hn := actualHermitianKernelDerivative_native eta hPres S F b (ULift.up w : N)
    rw [hA] at hn
    change actualHermitianSliceInclude eta S (0 : N)=actualKernelIsotropyDerivative F b w.val at hn
    rw [map_zero] at hn
    exact hn.symm
  · intro hA
    apply ContinuousLinearMap.ext
    intro v
    apply ULift.ext
    apply Subtype.ext
    have hn := actualHermitianKernelDerivative_native eta hPres S F b v
    change (actualHermitianKernelDerivative eta S F b v).down.val=_ at hn
    rw [hA] at hn
    exact hn

omit [IsMulCommutative G] in
include hPres in
/-- The actual derivative is intrinsic to the original tangent b:
changing the constructed original readout/patch does not change it. -/
theorem actualHermitianKernelDerivative_independent (F' : ActualOrbitLocalFactorization ψ p) :
    actualHermitianKernelDerivative eta S F=actualHermitianKernelDerivative eta S F' := by
  ext b v
  apply ULift.ext
  apply Subtype.ext
  have h1 := actualHermitianKernelDerivative_native eta hPres S F b v
  have h2 := actualHermitianKernelDerivative_native eta hPres S F' b v
  change (actualHermitianKernelDerivative eta S F b v).down.val=_ at h1
  change (actualHermitianKernelDerivative eta S F' b v).down.val=_ at h2
  rw [actualKernelIsotropyDerivative_independent F F'] at h1
  exact h1.trans h2.symm

theorem actualNativeAngularWeight_independent (F' : ActualOrbitLocalFactorization ψ p)
    (i : Fin (Module.finrank ℂ N)) :
    actualNativeAngularWeight eta hPres S F i=actualNativeAngularWeight eta hPres S F' i := by
  unfold actualNativeAngularWeight
  rw [actualHermitianKernelDerivative_independent eta hPres S F F']

/-- Actual real angular-coordinate differential on the LITERAL K. -/
def actualNativeAngularCoordinateJet : K→L[ℝ](Fin (Module.finrank ℂ N)→ℝ) :=
  ContinuousLinearMap.pi (actualNativeAngularWeight eta hPres S F)

/-- True derivative of the original full character-coordinate map. -/
def actualNativeComplexCharacterJet : K→L[ℝ](Fin (Module.finrank ℂ N)→ℂ) :=
  ContinuousLinearMap.pi (nativeRayleighCharacterJet rhoN hcN (actualHermitianKernelDerivative eta S F))

theorem actualNativeCharacterCoordinates_hasFDerivAt :
    HasFDerivAt
      (fun b : K ↦ fun i : Fin (Module.finrank ℂ N) ↦
        (actualNativeOrthonormalCharacter eta hPres S i (actualKernelStabilizerPatch F b) : ℂ))
      (actualNativeComplexCharacterJet eta hPres S F) 0 :=
  hasFDerivAt_pi.mpr (actualOrthonormalCharacter_hasFDerivAt eta hPres S F)

/-- This exact native kernel, not mere faithful continuous dimension,
remains to be ruled out before asserting full rank/open image. -/
theorem actualNativeAngularCoordinateJet_kernel (b : K) :
    b∈(actualNativeAngularCoordinateJet eta hPres S F).ker ↔
      ∀w : S.W,actualKernelIsotropyDerivative F b w.val=0 := by
  have hEq : b∈(actualNativeAngularCoordinateJet eta hPres S F).ker ↔
      ∀i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S F i b=0 := by
    change (fun i ↦ actualNativeAngularWeight eta hPres S F i b)=(0 : Fin (Module.finrank ℂ N)→ℝ) ↔ _
    exact funext_iff
  exact hEq.trans (actualNativeAngularWeight_zero_iff_native_slice_kernel eta hPres S F b)

end CannasHarness.Chapter28ActualNativeAngularWeights
