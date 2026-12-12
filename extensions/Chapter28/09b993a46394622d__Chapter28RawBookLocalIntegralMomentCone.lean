import CannasHarness.Chapter28OriginalIntegralMomentConeGerm
import CannasHarness.Chapter28RawBookNativeIntegralPeriods
import CannasHarness.Chapter28ActualIntegralSliceMomentCone
import CannasHarness.Chapter28RawBookNativeStabilizerProduct
import CannasHarness.Chapter28RawBookFullHCharacters

/-! RAW original toric geometry gives an actual open invariant
original-M orbit neighborhood whose genuine local moment-image germ is
the affine native integral cone. No cone, neighborhood-image, inverse,
period basis or nonlinear comparison is an input. Global28.2 separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawBookLocalIntegralMomentCone
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookFullHCharacters
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Chapter28ActualCharacterNativeFullRank
open CannasHarness.Chapter28ActualFullStabilizerProductTorus
open CannasHarness.Chapter28NativeInfinitesimalFaithfulness
open CannasHarness.Chapter28RawBookNativeStabilizerProduct
open CannasHarness.Chapter28ActualNativeStabilizerExponential
open CannasHarness.Chapter28ActualNativeOneParameterSmooth
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28ActualPrimitivePeriodCircles
open CannasHarness.Chapter28ActualIntegralSliceMomentCone
open CannasHarness.Chapter28RawBookNativeIntegralPeriods
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)




omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- RAW original IsSymplecticToric data at every point construct the
actual ORIGINAL-M affine integral moment-cone germ on a true open
invariant neighborhood containing the entire original orbit. -/
theorem exists_raw_book_local_integral_moment_cone :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0)
      (_J0 : ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu),
      (let hPres := originalToric_pointPreservation psi eta mu ht
       let F0 := P0.uniform.factorization
       let N := NativeHermitianModel (actualSliceHermitianData eta S0)
       let BR := actualNativePeriodRealBasis eta hPres S0 F0 ht.effective ht.half_dimension
       let L := actualNativePeriodLattice eta hPres S0 F0 ht.effective ht.half_dimension
       Nonempty (Module.Basis (Fin (Module.finrank ℂ N)) ℤ L) ∧
       ∃V : TopologicalSpace.Opens M,
         Set.range (fun g : G ↦ psi.action g p)⊆(V : Set M) ∧
         (∀(g : G)(x : M),x∈V→psi.action g x∈V) ∧
         ∃U : TopologicalSpace.Opens (D→L[ℝ]ℝ),(0 : D→L[ℝ]ℝ)∈U ∧
           {lambda | mu p+lambda∈mu '' (V : Set M)} ∩ (U : Set (D→L[ℝ]ℝ))=
             {lambda : D→L[ℝ]ℝ | ∀i : Fin (Module.finrank ℂ N),lambda (BR i).val≤0} ∩
               (U : Set (D→L[ℝ]ℝ))) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,_F0,⟨J0⟩,_hBasis,_hVal,_hLattice,_hCircle,_hSmooth,_hJet,_hPhase,_hPeriods,_hRates,_hQuadraticCone⟩ :=
    exists_raw_book_native_integral_periods psi eta mu ht p
  let hPres := originalToric_pointPreservation psi eta mu ht
  refine ⟨S0,C0,P0,J0,
    ⟨actualNativeIntegralPeriodBasis eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension⟩,
    ⟨actualMomentMatchingOriginalImage eta hPres S0 C0 P0 J0.comparison.data J0.comparison.flow,J0.original_image_open⟩,
    J0.contains_original_orbit,J0.original_image_invariant,?_⟩
  exact actualOriginalMomentImage_cone_germ eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0

end CannasHarness.Chapter28RawBookLocalIntegralMomentCone
