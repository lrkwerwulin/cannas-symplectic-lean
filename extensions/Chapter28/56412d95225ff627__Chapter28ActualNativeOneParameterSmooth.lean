import CannasHarness.Chapter28ActualNativeExponentialGerm
/-! Actual full-H one-parameter maps are globally C∞ as ORIGINAL-G
maps and have the literal prescribed original native tangent. The
proved smooth germ is propagated only by true native multiplication. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualNativeOneParameterSmooth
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
open CannasHarness.Chapter28ActualNativeStabilizerExponential
open CannasHarness.Chapter28ActualNativeExponentialGerm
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



theorem actualNativeStabilizerExponential_native_smooth :
    ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,D) ∞
      (fun b ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val) := by
  intro b
  have hs : ContDiffAt ℝ ∞ (fun x : K ↦ x-b) b :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hg := actualNativeStabilizerExponential_native_smoothAt eta hPres S F hEff hHalf
  have hComp : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,D) ∞
      (fun x : K ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf (x-b)).val) b :=
    hg.comp_of_eq hs.contMDiffAt (sub_self b)
  have hLeft : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞
      (fun g : G ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val*g) :=
    contMDiff_mul_left
  apply (hLeft.contMDiffAt.comp b hComp).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun x ↦ by
    have he := congrArg Subtype.val (actualNativeStabilizerExponential_add eta hPres S F hEff hHalf b (x-b))
    have hsum : b+(x-b)=x := by abel
    rw [hsum] at he
    exact he)

theorem actualNativeStabilizerOneParameter_native_smooth (b : K) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞
      (fun t ↦ (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t).val) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ ↦ t•b) := contDiff_id.smul contDiff_const
  exact (actualNativeStabilizerExponential_native_smooth eta hPres S F hEff hHalf).comp h.contMDiff

theorem actualNativeStabilizerOneParameter_zero (b : K) :
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b 0=1 := by
  unfold actualNativeStabilizerOneParameter
  rw [zero_smul,actualNativeStabilizerExponential_zero]

/-- Exact original-G initial tangent. Thus the globally defined true
one-parameter group is genuinely the native direction b, not an
unrelated abstract topological parameter. -/
theorem actualNativeStabilizerOneParameter_native_jet (b : K) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D)
      (fun t ↦ (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf b t).val) 0 (1 : ℝ)=b.val := by
  let L : ℝ→L[ℝ]K := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  have hp : HasMFDerivAt 𝓘(ℝ,K) 𝓘(ℝ,D)
      (fun v ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf v).val) 0 (K).subtypeL := by
    have hd := (actualNativeStabilizerExponential_native_smoothAt eta hPres S F hEff hHalf).mdifferentiableAt (by simp)
    convert! hd.hasMFDerivAt using 1
    exact (actualNativeStabilizerExponential_native_jet eta hPres S F hEff hHalf).symm
  have hpL : HasMFDerivAt 𝓘(ℝ,K) 𝓘(ℝ,D)
      (fun v ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf v).val) (L 0) (K).subtypeL := by
    rw [show L (0 : ℝ)=(0 : K) from map_zero L]
    exact hp
  have hL : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,K) L 0 L := L.hasFDerivAt.hasMFDerivAt
  have h := hpL.comp (0 : ℝ) hL
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D)
      ((fun v ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf v).val) ∘ L) 0 : ℝ→L[ℝ]D) (1 : ℝ)=b.val
  rw [h.mfderiv]
  change ((1 : ℝ)•b).val=b.val
  rw [one_smul]

end CannasHarness.Chapter28ActualNativeOneParameterSmooth
