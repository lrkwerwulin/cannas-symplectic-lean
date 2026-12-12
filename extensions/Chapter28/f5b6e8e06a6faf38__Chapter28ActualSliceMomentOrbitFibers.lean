import CannasHarness.Chapter28ComplexEqualNormPhase
import CannasHarness.Chapter28ActualPrimitivePeriodCircles
/-! Actual singular SLICE moment fibers are full-H orbits. Character
phases and zeros are constructed from the true entire-H surjection,
not assumed. This is not a claim about global original-M fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualSliceMomentOrbitFibers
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
open CannasHarness.Chapter28ComplexEqualNormPhase
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28ActualPrimitivePeriodCircles
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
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

def actualSliceCoordinateNorm (w : S.W) (i : Fin (Module.finrank ℂ N)) : ℝ :=
  ‖(eN).repr (ULift.up w) i‖

include hEff hHalf in
theorem actualHermitian_equal_norm_coordinates_full_H (v w : N)
    (hNorm : ∀i : Fin (Module.finrank ℂ N),‖(eN).repr v i‖=‖(eN).repr w i‖) :
    ∃h : ↥(ψ.stabilizer p),rhoN h v=w := by
  classical
  have hPhase (i : Fin (Module.finrank ℂ N)) :
      ∃c : Circle,(c : ℂ)*(eN).repr v i=(eN).repr w i :=
    exists_circle_mul_of_norm_eq _ _ (hNorm i)
  choose c hc using hPhase
  obtain ⟨h,hh⟩ := actualFullStabilizerCharacterHom_surjective eta hPres S hEff hHalf c
  refine ⟨h,(eN).repr.injective ?_⟩
  ext i
  rw [nativeOrthonormalCoordinates_action]
  have hci : actualNativeOrthonormalCharacter eta hPres S i h=c i := congrFun hh i
  change (actualNativeOrthonormalCharacter eta hPres S i h : ℂ)*(eN).repr v i=(eN).repr w i
  rw [hci]
  exact hc i

include hEff hHalf in
theorem actualSlice_equal_coordinate_norms_full_H (v w : S.W)
    (hNorm : ∀i : Fin (Module.finrank ℂ N),
      actualSliceCoordinateNorm eta hPres S v i=actualSliceCoordinateNorm eta hPres S w i) :
    ∃h : ↥(ψ.stabilizer p),
      (⟨stabilizerRepresentation ψ p h v.val,S.slice_invariant h v⟩ : S.W)=w := by
  obtain ⟨h,hh⟩ := actualHermitian_equal_norm_coordinates_full_H eta hPres S hEff hHalf
    (ULift.up v) (ULift.up w) hNorm
  refine ⟨h,Subtype.ext ?_⟩
  have hv := congrArg (fun z : N ↦ z.down.val) hh
  exact hv

include hEff hHalf in
/-- Actual signed native moment equality is EQUIVALENT to the full
coordinate magnitudes; zero coordinates are not removed. -/
theorem actualSliceQuadraticMomentum_eq_iff_norms (v w : S.W) :
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v=
      actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W w ↔
    ∀i : Fin (Module.finrank ℂ N),actualSliceCoordinateNorm eta hPres S v i=
      actualSliceCoordinateNorm eta hPres S w i := by
  constructor
  · intro h i
    have he := congrArg (fun L : K→L[ℝ]ℝ ↦ L (BR i)) h
    have hv := actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf i (ULift.up v)
    have hw := actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf i (ULift.up w)
    change actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v (BR i)=_ at hv
    change actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W w (BR i)=_ at hw
    rw [hv,hw] at he
    have hs := mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  · intro hNorm
    have he : (actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v).toLinearMap=
        (actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W w).toLinearMap := by
      apply (BR).ext
      intro i
      have hv := actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf i (ULift.up v)
      have hw := actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf i (ULift.up w)
      change actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v (BR i)=_ at hv
      change actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W w (BR i)=_ at hw
      exact hv.trans ((congrArg (fun r : ℝ ↦ -Real.pi*r^2) (hNorm i)).trans hw.symm)
    apply ContinuousLinearMap.ext
    intro b
    exact congrArg (fun L : K→ₗ[ℝ]ℝ ↦ L b) he

include hPres hEff hHalf in
theorem actualSliceMoment_fiber_one_full_H_orbit (v w : S.W)
    (hMoment : actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v=
      actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W w) :
    ∃h : ↥(ψ.stabilizer p),
      (⟨stabilizerRepresentation ψ p h v.val,S.slice_invariant h v⟩ : S.W)=w :=
  actualSlice_equal_coordinate_norms_full_H eta hPres S hEff hHalf v w
    ((actualSliceQuadraticMomentum_eq_iff_norms eta hPres S F hEff hHalf v w).mp hMoment)

end CannasHarness.Chapter28ActualSliceMomentOrbitFibers
