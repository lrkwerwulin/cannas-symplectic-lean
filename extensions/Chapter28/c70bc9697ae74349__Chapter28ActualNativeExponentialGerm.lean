import CannasHarness.Chapter28ActualNativeStabilizerExponential
/-! The actual global full-H exponential has true native original-G
C∞ germ and the literal native inclusion jet. This uses the CONSTRUCTED
Imχ local inverse, never a supplied stabilizer Lie atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualNativeExponentialGerm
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


local notation "A" => actualNativeAngularDerivativeEquiv eta hPres S F hEff hHalf
local notation "e" => actualPositiveImaginaryCharacterChart eta hPres S F hEff hHalf

def actualNativeExponentialLocalParameter (b : K) : K :=
  (e).symm (nativeCircleProductImag (nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b)))

theorem actualPositiveImaginaryCharacterChart_zero : (e) (0 : K)=0 :=
  actualImaginaryCharacterCoordinates_zero eta hPres S F

theorem actualPositiveImaginaryCharacterChart_zero_target : (0 : Fin (Module.finrank ℂ N)→ℝ)∈(e).target := by
  have h := (e).map_source (actualPositiveImaginaryCharacterChart_zero_mem eta hPres S F hEff hHalf)
  rw [actualPositiveImaginaryCharacterChart_zero] at h
  exact h

theorem actualPositiveImaginaryCharacterChart_inverse_zero : (e).symm 0=(0 : K) := by
  rw [← actualPositiveImaginaryCharacterChart_zero eta hPres S F hEff hHalf]
  exact (e).left_inv (actualPositiveImaginaryCharacterChart_zero_mem eta hPres S F hEff hHalf)

/-- Actual local inverse composition is C∞ with IDENTITY native
parameter derivative; the angular rates and their inverse cancel. -/
theorem actualNativeExponentialLocalParameter_spec :
    actualNativeExponentialLocalParameter eta hPres S F hEff hHalf 0=0 ∧
    ContDiffAt ℝ ∞ (actualNativeExponentialLocalParameter eta hPres S F hEff hHalf) 0 ∧
    HasFDerivAt (actualNativeExponentialLocalParameter eta hPres S F hEff hHalf)
      (ContinuousLinearMap.id ℝ K) 0 := by
  letI : CompleteSpace K := FiniteDimensional.complete ℝ K
  let f : K→(Fin (Module.finrank ℂ N)→ℝ) := fun b ↦
    nativeCircleProductImag (nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b))
  have hf0 : f 0=0 := by
    change nativeCircleProductImag (nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F 0))=0
    rw [map_zero,nativeCircleProductExp_zero]
    rfl
  have hfD : HasFDerivAt f (A : K→L[ℝ](Fin (Module.finrank ℂ N)→ℝ)) 0 := by
    have hFirst : HasFDerivAt (fun x : Fin (Module.finrank ℂ N)→ℝ ↦ nativeCircleProductImag (nativeCircleProductExp x))
        (ContinuousLinearMap.id ℝ (Fin (Module.finrank ℂ N)→ℝ))
        (actualNativeAngularCoordinateJet eta hPres S F (0 : K)) := by
      simpa only [map_zero] using (nativeCircleProductImag_exp_hasFDerivAt (n := Module.finrank ℂ N))
    have hd := hFirst.comp (0 : K) (actualNativeAngularCoordinateJet eta hPres S F).hasFDerivAt
    exact hd
  have hfSmooth : ContDiffAt ℝ ∞ f 0 :=
    (nativeCircleProductImag_exp_smooth.comp (actualNativeAngularCoordinateJet eta hPres S F).contDiff).contDiffAt
  have heInv0 := actualPositiveImaginaryCharacterChart_inverse_zero eta hPres S F hEff hHalf
  have hTarget := actualPositiveImaginaryCharacterChart_zero_target eta hPres S F hEff hHalf
  have heD : HasFDerivAt (e) (A : K→L[ℝ](Fin (Module.finrank ℂ N)→ℝ)) 0 :=
    actualImaginaryCharacterCoordinates_hasFDerivAt eta hPres S F
  have heSmooth : ContDiffAt ℝ ∞ (e) 0 :=
    ((actualImaginaryCharacterCoordinates_smoothOn eta hPres S F) 0
      (actualKernelPatchWindow_zero F)).contDiffAt
      ((actualKernelPatchWindow_open F).mem_nhds (actualKernelPatchWindow_zero F))
  have hInvD : HasFDerivAt (e).symm ((A).symm : (Fin (Module.finrank ℂ N)→ℝ)→L[ℝ]K) 0 := by
    apply (e).hasFDerivAt_symm hTarget
    simpa only [heInv0] using heD
  have hInvSmooth : ContDiffAt ℝ ∞ (e).symm 0 := by
    apply (e).contDiffAt_symm hTarget
    · simpa only [heInv0] using heD
    · simpa only [heInv0] using heSmooth
  refine ⟨?_,?_,?_⟩
  · change (e).symm (f 0)=0
    rw [hf0,heInv0]
  · exact (hf0.symm ▸ hInvSmooth).comp 0 hfSmooth
  · have h := (hf0.symm ▸ hInvD).comp 0 hfD
    convert! h using 1
    apply ContinuousLinearMap.ext
    intro b
    exact ((A).symm_apply_apply b).symm

/-- True original-G expression of the transported global exponential
on a genuine zero neighborhood, not an assumed native comparison. -/
theorem actualNativeStabilizerExponential_eventually_patch :
    (fun b : K ↦ actualNativeStabilizerExponential eta hPres S F hEff hHalf b)=ᶠ[𝓝 (0 : K)]
      (fun b ↦ actualKernelStabilizerPatch F
        (actualNativeExponentialLocalParameter eta hPres S F hEff hHalf b)) := by
  let f : K→(Fin (Module.finrank ℂ N)→ℝ) := fun b ↦
    nativeCircleProductImag (nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b))
  have hf0 : f 0=0 := by rw [show f 0=nativeCircleProductImag (nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F 0)) from rfl,map_zero,nativeCircleProductExp_zero];rfl
  have hf : Continuous f := nativeCircleProductImag_continuous.comp
    (nativeCircleProductExp_continuous.comp (actualNativeAngularCoordinateJet eta hPres S F).continuous)
  have hTarget : ∀ᶠb in 𝓝 (0 : K),f b∈(e).target := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [hf0]
    exact (e).open_target.mem_nhds (actualPositiveImaginaryCharacterChart_zero_target eta hPres S F hEff hHalf)
  have hPositive : ∀ᶠb in 𝓝 (0 : K),nativeCircleProductPositive
      (nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b)) := by
    have hc : ContinuousAt (fun b : K ↦ nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b)) (0 : K) :=
      (nativeCircleProductExp_continuous.comp (actualNativeAngularCoordinateJet eta hPres S F).continuous).continuousAt
    change (fun b : K ↦ nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b)) ⁻¹'
      {z | nativeCircleProductPositive z} ∈ 𝓝 (0 : K)
    apply hc.preimage_mem_nhds
    rw [map_zero,nativeCircleProductExp_zero]
    apply nativeCircleProductPositive_open.mem_nhds
    intro i
    change (0 : ℝ)<1
    exact zero_lt_one
  filter_upwards [hTarget,hPositive] with b hb hPos
  let v := (e).symm (f b)
  have hv : v∈(e).source := (e).map_target hb
  have hPatchPos := actualPositiveCharacterWindow_positive eta hPres S F v hv.2
  have hIm : nativeCircleProductImag (actualOrthonormalCharacterHom eta hPres S
      (actualKernelStabilizerPatch F v))=nativeCircleProductImag
        (nativeCircleProductExp (actualNativeAngularCoordinateJet eta hPres S F b)) :=
    (e).right_inv hb
  apply actualFullStabilizerCharacterHom_injective eta hPres S hEff
  rw [actualNativeStabilizerExponential_coordinates]
  funext i
  exact nativeCircle_positive_im_injective _ _ (hPos i) (hPatchPos i) (congrFun hIm i).symm

theorem actualNativeStabilizerExponential_native_smoothAt :
    ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,D) ∞
      (fun b ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val) 0 := by
  obtain ⟨h0,hs,_hD⟩ := actualNativeExponentialLocalParameter_spec eta hPres S F hEff hHalf
  have h := (h0.symm ▸ actualKernelStabilizerPatch_smoothAt F).comp 0 hs.contMDiffAt
  apply h.congr_of_eventuallyEq
  exact (actualNativeStabilizerExponential_eventually_patch eta hPres S F hEff hHalf).mono
    (fun _ hb ↦ congrArg Subtype.val hb)

/-- The literal ORIGINAL native group tangent, not an abstract H
coordinate derivative. -/
theorem actualNativeStabilizerExponential_native_jet :
    mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D)
      (fun b ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val) 0=(K).subtypeL := by
  obtain ⟨h0,_hs,hD⟩ := actualNativeExponentialLocalParameter_spec eta hPres S F hEff hHalf
  have heq := (actualNativeStabilizerExponential_eventually_patch eta hPres S F hEff hHalf).mono
    (fun _ hb ↦ congrArg Subtype.val hb)
  have hj : (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D)
      (fun b ↦ (actualNativeStabilizerExponential eta hPres S F hEff hHalf b).val) 0 : K→L[ℝ]D)=
      mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) (fun b ↦ (actualKernelStabilizerPatch F
        (actualNativeExponentialLocalParameter eta hPres S F hEff hHalf b)).val) 0 :=
    Filter.EventuallyEq.mfderiv_eq heq
  have hp := (h0.symm ▸ actualKernelStabilizerPatch_smoothAt F).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (0 : K) hp hD.differentiableAt.mdifferentiableAt
  change (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D)
      ((fun v ↦ (actualKernelStabilizerPatch F v).val) ∘
        actualNativeExponentialLocalParameter eta hPres S F hEff hHalf) 0 : K→L[ℝ]D)=_ at hc
  have hc0 : (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D)
      ((fun v ↦ (actualKernelStabilizerPatch F v).val) ∘
        actualNativeExponentialLocalParameter eta hPres S F hEff hHalf) 0 : K→L[ℝ]D)=(K).subtypeL := by
    rw [hc,h0,actualKernelStabilizerPatch_native_jet,mfderiv_eq_fderiv,hD.fderiv]
    apply ContinuousLinearMap.ext
    intro b
    rfl
  exact hj.trans hc0

end CannasHarness.Chapter28ActualNativeExponentialGerm
