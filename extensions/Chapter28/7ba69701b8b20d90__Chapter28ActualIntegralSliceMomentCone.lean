import CannasHarness.Chapter28ActualPrimitivePeriodCircles
import Mathlib.Analysis.Real.Sqrt
/-! Exact projected SLICE-QUADRATIC cone in the constructed genuine
integral tangent basis. This is an actual canonical-model covector range,
NOT yet the nonlinear original-M local moment-image germ. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualIntegralSliceMomentCone

def nativeNegativeQuadraticCoordinates {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : Fin n→ℝ :=
  fun i ↦ -Real.pi*‖z i‖^2

theorem nativeNegativeQuadraticCoordinates_range {n : ℕ} :
    Set.range (nativeNegativeQuadraticCoordinates (n := n))={r : Fin n→ℝ | ∀i,r i≤0} := by
  ext r
  constructor
  · rintro ⟨z,rfl⟩ i
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  · intro hr
    let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
      (fun i ↦ (Real.sqrt (-r i/Real.pi) : ℂ))
    refine ⟨z,?_⟩
    funext i
    have hNon : 0≤-r i/Real.pi := div_nonneg (neg_nonneg.mpr (hr i)) Real.pi_pos.le
    have hNorm : ‖z i‖^2=-r i/Real.pi := by
      change ‖(Real.sqrt (-r i/Real.pi) : ℂ)‖^2=-r i/Real.pi
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hNon]
    change -Real.pi*‖z i‖^2=r i
    rw [hNorm]
    field_simp [Real.pi_ne_zero]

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






def actualNativeSliceMomentCoordinates (v : N) : Fin (Module.finrank ℂ N)→ℝ :=
  fun i ↦ actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v.down
    (actualNativePeriodRealBasis eta hPres S F hEff hHalf i)

theorem actualNativeSliceMomentCoordinates_formula (v : N) :
    actualNativeSliceMomentCoordinates eta hPres S F hEff hHalf v=
      nativeNegativeQuadraticCoordinates ((eN).repr v) := by
  funext i
  exact actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf i v

theorem actualNativeSliceMomentCoordinates_range :
    Set.range (actualNativeSliceMomentCoordinates eta hPres S F hEff hHalf)=
      {r : Fin (Module.finrank ℂ N)→ℝ | ∀i,r i≤0} := by
  ext r
  constructor
  · rintro ⟨v,rfl⟩ i
    rw [actualNativeSliceMomentCoordinates_formula]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  · intro hr
    have hRange : r∈Set.range (nativeNegativeQuadraticCoordinates (n := Module.finrank ℂ N)) := by
      rw [nativeNegativeQuadraticCoordinates_range]
      exact hr
    obtain ⟨z,hz⟩ := hRange
    refine ⟨(eN).repr.symm z,?_⟩
    rw [actualNativeSliceMomentCoordinates_formula,(eN).repr.apply_symm_apply,hz]

/-- Literal covectors on the ORIGINAL native kernel: negative orthant
is now defined by the genuinely constructed integral period basis. -/
theorem actualNativeSliceQuadraticMomentum_range :
    Set.range (fun v : N ↦ actualSliceQuadraticMomentum F
      (originalFormBilinear eta.form p) S.W v.down)=
    {alpha : K→L[ℝ]ℝ | ∀i : Fin (Module.finrank ℂ N),
      alpha (actualNativePeriodRealBasis eta hPres S F hEff hHalf i)≤0} := by
  ext alpha
  constructor
  · rintro ⟨v,rfl⟩ i
    rw [actualNativePeriodBasis_signed_quadratic eta hPres S F hEff hHalf]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  · intro hAlpha
    let r : Fin (Module.finrank ℂ N)→ℝ := fun i ↦
      alpha (actualNativePeriodRealBasis eta hPres S F hEff hHalf i)
    have hr : r∈Set.range (actualNativeSliceMomentCoordinates eta hPres S F hEff hHalf) := by
      rw [actualNativeSliceMomentCoordinates_range]
      exact hAlpha
    obtain ⟨v,hv⟩ := hr
    refine ⟨v,?_⟩
    have hLinear : (actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v.down).toLinearMap=
        alpha.toLinearMap :=
      (actualNativePeriodRealBasis eta hPres S F hEff hHalf).ext (fun i ↦ congrFun hv i)
    apply ContinuousLinearMap.ext
    intro b
    exact congrArg (fun L : K→ₗ[ℝ]ℝ ↦ L b) hLinear

end CannasHarness.Chapter28ActualIntegralSliceMomentCone
