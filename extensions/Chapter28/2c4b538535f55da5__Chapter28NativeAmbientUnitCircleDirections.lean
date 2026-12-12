import CannasHarness.Chapter28ActualPrimitivePeriodCircles
import CannasHarness.Chapter28ActualNativeOneParameterSmooth
/-! New ORIGINAL-G certificates for actual local normal directions:
a true injective continuous Circle subgroup, globally native-smooth
exp(2pi t) parametrization, literal original tangent and exact Z time
kernel. This is not yet an ambient-G lattice BASIS extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28NativeAmbientUnitCircleDirections
section Certificate
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
structure NativeUnitPeriodCircleDirection (b : D) where
  circle : Circle→ₜ*G
  circle_injective : Function.Injective circle
  native_smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (fun t : ℝ ↦ circle (Circle.exp (2*Real.pi*t)))
  native_jet : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t : ℝ ↦ circle (Circle.exp (2*Real.pi*t))) 0 (1 : ℝ)=b
  native_time_kernel : ∀t : ℝ,circle (Circle.exp (2*Real.pi*t))=1 ↔ ∃m : ℤ,t=(m : ℝ)
  nonzero : b≠0
end Certificate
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






open CannasHarness.Chapter28ActualPrimitivePeriodCircles
open CannasHarness.Chapter28ActualNativeOneParameterSmooth

theorem actual_native_period_basis_ambient_unit_circle (i : Fin (Module.finrank ℂ N)) :
    Nonempty (NativeUnitPeriodCircleDirection (G := G)
      (actualNativePeriodRealBasis eta hPres S F hEff hHalf i).val) := by
  let cH := actualNativePrimitiveCircle eta hPres S hEff hHalf i
  let rho : Circle→ₜ*G := {
    toFun := fun z ↦ (cH z).val
    map_one' := congrArg Subtype.val cH.map_one
    map_mul' := fun z w ↦ congrArg Subtype.val (cH.map_mul z w)
    continuous_toFun := continuous_subtype_val.comp cH.continuous}
  have hinj : Function.Injective rho := by
    intro z w he
    exact actualNativePrimitiveCircle_injective eta hPres S hEff hHalf i (Subtype.ext he)
  have hcurve : (fun t : ℝ ↦ rho (Circle.exp (2*Real.pi*t)))=
      (fun t : ℝ ↦ (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf
        (actualNativePeriodRealBasis eta hPres S F hEff hHalf i) t).val) := by
    funext t
    exact (congrArg Subtype.val (actualNativePeriodBasis_standardCircle eta hPres S F hEff hHalf i t)).symm
  refine ⟨{circle := rho,circle_injective := hinj,native_smooth := ?_,native_jet := ?_,native_time_kernel := ?_,nonzero := ?_}⟩
  · rw [hcurve]
    exact actualNativeStabilizerOneParameter_native_smooth eta hPres S F hEff hHalf _
  · rw [hcurve]
    exact actualNativeStabilizerOneParameter_native_jet eta hPres S F hEff hHalf _
  · intro t
    change (actualNativePrimitiveCircle eta hPres S hEff hHalf i (Circle.exp (2*Real.pi*t))).val=1 ↔ _
    rw [← actualNativePeriodBasis_standardCircle eta hPres S F hEff hHalf i t]
    constructor
    · intro h
      exact (actualNativePeriodBasis_unit_time_kernel eta hPres S F hEff hHalf i t).mp (Subtype.ext h)
    · intro h
      exact congrArg Subtype.val ((actualNativePeriodBasis_unit_time_kernel eta hPres S F hEff hHalf i t).mpr h)
  · intro h
    apply (actualNativePeriodRealBasis eta hPres S F hEff hHalf).ne_zero i
    exact Subtype.ext h

end CannasHarness.Chapter28NativeAmbientUnitCircleDirections
