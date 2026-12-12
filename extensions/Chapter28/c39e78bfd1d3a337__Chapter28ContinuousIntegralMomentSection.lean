import CannasHarness.Chapter28ActualIntegralSliceMomentCone
import CannasHarness.Chapter28ActualProductCouplingPotential
/-! Actual CONTINUOUS square-root right inverse for the full signed
annihilator-plus-quadratic native moment cone. This is a neighborhood
control ingredient, not an assumption of a local moment-image theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ContinuousIntegralMomentSection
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
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualPrimitivePeriodCircles
open CannasHarness.Chapter28ActualIntegralSliceMomentCone
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28ActualProductCouplingPotential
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







local notation "BR" => actualNativePeriodRealBasis eta hPres S F hEff hHalf
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×S.W

def actualIntegralMomentCone : Set (D→L[ℝ]ℝ) :=
  {lambda | ∀i : Fin (Module.finrank ℂ N),lambda (BR i).val≤0}

def actualSquareRootHermitian (lambda : D→L[ℝ]ℝ) : N :=
  (eN).repr.symm (WithLp.toLp 2 (fun i : Fin (Module.finrank ℂ N) ↦
    (Real.sqrt (-lambda (BR i).val/Real.pi) : ℂ)))

theorem actualSquareRootHermitian_continuous : Continuous (actualSquareRootHermitian eta hPres S F hEff hHalf) := by
  apply (eN).repr.symm.continuous.comp
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℂ N) ↦ ℂ)).comp
  apply continuous_pi
  intro i
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (((ContinuousLinearMap.apply ℝ ℝ (BR i).val).continuous.neg).div_const Real.pi))

theorem actualSquareRootHermitian_zero : actualSquareRootHermitian eta hPres S F hEff hHalf 0=0 := by
  apply (eN).repr.injective
  unfold actualSquareRootHermitian
  rw [map_zero,(eN).repr.apply_symm_apply]
  change WithLp.toLp 2 (fun i : Fin (Module.finrank ℂ N) ↦ (Real.sqrt (-(0 : D→L[ℝ]ℝ) (BR i).val/Real.pi) : ℂ))=0
  ext i
  simp

theorem actualSquareRootHermitian_coefficient (lambda : D→L[ℝ]ℝ)
    (hCone : lambda∈actualIntegralMomentCone eta hPres S F hEff hHalf)
    (i : Fin (Module.finrank ℂ N)) :
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W
      (actualSquareRootHermitian eta hPres S F hEff hHalf lambda).down (BR i)=lambda (BR i).val := by
  rw [actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf]
  have hNon : 0≤-lambda (BR i).val/Real.pi := div_nonneg (neg_nonneg.mpr (hCone i)) Real.pi_pos.le
  have hNorm : ‖(eN).repr (actualSquareRootHermitian eta hPres S F hEff hHalf lambda) i‖^2=
      -lambda (BR i).val/Real.pi := by
    change ‖(eN).repr ((eN).repr.symm _) i‖^2=_
    rw [(eN).repr.apply_symm_apply]
    change ‖(Real.sqrt (-lambda (BR i).val/Real.pi) : ℂ)‖^2=_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hNon]
  rw [hNorm]
  field_simp [Real.pi_ne_zero]

theorem actualSquareRootHermitian_momentum (lambda : D→L[ℝ]ℝ)
    (hCone : lambda∈actualIntegralMomentCone eta hPres S F hEff hHalf) :
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W
      (actualSquareRootHermitian eta hPres S F hEff hHalf lambda).down=lambda.comp (K).subtypeL := by
  have he : (actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W
      (actualSquareRootHermitian eta hPres S F hEff hHalf lambda).down).toLinearMap=
      (lambda.comp (K).subtypeL).toLinearMap :=
    (BR).ext (actualSquareRootHermitian_coefficient eta hPres S F hEff hHalf lambda hCone)
  apply ContinuousLinearMap.ext
  intro b
  exact congrArg (fun L : K→ₗ[ℝ]ℝ ↦ L b) he

/-- Actual native annihilator component, defined for ALL covectors. -/
def actualMomentAnnihilatorSection (lambda : D→L[ℝ]ℝ) : AnnK :=
  ⟨lambda.comp ((ContinuousLinearMap.id ℝ D)-(K).subtypeL.comp (nativeKernelProjection ψ p)),by
    intro b
    change lambda (b.val-(nativeKernelProjection ψ p b.val).val)=0
    rw [nativeKernelProjection_on,sub_self,map_zero]⟩

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [IsMulCommutative G] [PreconnectedSpace M] in
theorem actualMomentAnnihilatorSection_continuous :
    Continuous (actualMomentAnnihilatorSection (ψ := ψ) (p := p)) := by
  apply Continuous.subtype_mk
  exact continuous_id.clm_comp_const _

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [IsMulCommutative G] [PreconnectedSpace M] in
theorem actualMomentAnnihilatorSection_zero : actualMomentAnnihilatorSection (ψ := ψ) (p := p) 0=0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro d
  rfl

def actualIntegralMomentSection (lambda : D→L[ℝ]ℝ) : Fiber :=
  (actualMomentAnnihilatorSection (ψ := ψ) (p := p) lambda,
    (actualSquareRootHermitian eta hPres S F hEff hHalf lambda).down)

theorem actualIntegralMomentSection_continuous :
    Continuous (actualIntegralMomentSection eta hPres S F hEff hHalf) :=
  actualMomentAnnihilatorSection_continuous.prodMk
    ((nativeHermitianModel_down_continuous (actualSliceHermitianData eta S)).comp
      (actualSquareRootHermitian_continuous eta hPres S F hEff hHalf))

theorem actualIntegralMomentSection_zero : actualIntegralMomentSection eta hPres S F hEff hHalf 0=0 := by
  apply Prod.ext
  · exact actualMomentAnnihilatorSection_zero
  · change (actualSquareRootHermitian eta hPres S F hEff hHalf 0).down=0
    rw [actualSquareRootHermitian_zero]
    rfl

/-- Exact full-native-covector right inverse on the ACTUAL integral
cone, with a globally continuous section tending to zero. -/
theorem actualIntegralMomentSection_rightInverse (lambda : D→L[ℝ]ℝ)
    (hCone : lambda∈actualIntegralMomentCone eta hPres S F hEff hHalf) :
    actualProductMomentum F (originalFormBilinear eta.form p) S.W
      (actualIntegralMomentSection eta hPres S F hEff hHalf lambda)=lambda := by
  apply ContinuousLinearMap.ext
  intro d
  change lambda (d-(nativeKernelProjection ψ p d).val)+
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W
      (actualSquareRootHermitian eta hPres S F hEff hHalf lambda).down (nativeKernelProjection ψ p d)=lambda d
  rw [actualSquareRootHermitian_momentum eta hPres S F hEff hHalf lambda hCone]
  change lambda (d-(nativeKernelProjection ψ p d).val)+lambda (nativeKernelProjection ψ p d).val=lambda d
  rw [map_sub]
  ring

theorem actualProductMomentum_mem_integralCone (s : Fiber) :
    actualProductMomentum F (originalFormBilinear eta.form p) S.W s∈
      actualIntegralMomentCone eta hPres S F hEff hHalf := by
  intro i
  change s.1.val (BR i).val+
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W s.2
      (nativeKernelProjection ψ p (BR i).val)≤0
  rw [s.1.property (BR i),nativeKernelProjection_on,zero_add]
  have h := actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf i (ULift.up s.2)
  change actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W s.2 (BR i)=_ at h
  rw [h]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)

theorem actualIntegralMomentCone_closed : IsClosed (actualIntegralMomentCone eta hPres S F hEff hHalf) := by
  have he : actualIntegralMomentCone eta hPres S F hEff hHalf=
      ⋂i : Fin (Module.finrank ℂ N),{lambda : D→L[ℝ]ℝ | lambda (BR i).val≤0} := by
    ext lambda
    simp [actualIntegralMomentCone]
  rw [he]
  exact isClosed_iInter (fun i ↦ isClosed_le (ContinuousLinearMap.apply ℝ ℝ (BR i).val).continuous continuous_const)

theorem actualIntegralMomentCone_convex : Convex ℝ (actualIntegralMomentCone eta hPres S F hEff hHalf) := by
  intro x hx y hy a b ha hb _hab i
  simpa only [add_apply,smul_apply,smul_eq_mul] using
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i))

end CannasHarness.Chapter28ContinuousIntegralMomentSection
