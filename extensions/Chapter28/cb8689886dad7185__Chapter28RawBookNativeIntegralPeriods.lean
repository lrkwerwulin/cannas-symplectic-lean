import CannasHarness.Chapter28ActualNativeOneParameterSmooth
import CannasHarness.Chapter28ActualIntegralSliceMomentCone
import CannasHarness.Chapter28RawBookNativeStabilizerProduct
import CannasHarness.Chapter28RawBookFullHCharacters

/-! Original raw toric input constructs the actual native full-H
period-one integral lattice, standard primitive Circle subgroups, true
original-G C∞ one-parameter groups and tangent/2π calibration. The exact
slice-quadratic covector cone is derived, not assumed. Original-M local
moment-image germ/global polytope and Delzant28.2 remain separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawBookNativeIntegralPeriods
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
/-- Raw original geometry constructs the TRUE native period lattice,
its integral basis and actual faithful standard circle generators; no
periods, lattice basis, native exponential or moment cone is supplied. -/
theorem exists_raw_book_native_integral_periods :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0) (F0 : ActualOrbitLocalFactorization psi p),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      (let hPres := originalToric_pointPreservation psi eta mu ht
       let N := NativeHermitianModel (actualSliceHermitianData eta S0)
       let K := nativeOrbitKernel (ψ := psi) (p := p)
       let L := actualNativePeriodLattice eta hPres S0 F0 ht.effective ht.half_dimension
       let BR := actualNativePeriodRealBasis eta hPres S0 F0 ht.effective ht.half_dimension
       let BZ := actualNativeIntegralPeriodBasis eta hPres S0 F0 ht.effective ht.half_dimension
       Nonempty (Module.Basis (Fin (Module.finrank ℂ N)) ℤ L) ∧
       (∀i,(BZ i).val=BR i) ∧
       (∀b : K,b∈L ↔ actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension b 1=1) ∧
       (∀i,Function.Injective (actualNativePrimitiveCircle eta hPres S0 ht.effective ht.half_dimension i)) ∧
       (∀b : K,ContMDiff IR ID ∞
         (fun t ↦ (actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension b t).val)) ∧
       (∀b : K,mfderiv IR ID
         (fun t ↦ (actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension b t).val) 0 (1 : ℝ)=b.val) ∧
       (∀i t,actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension (BR i) t=
         actualNativePrimitiveCircle eta hPres S0 ht.effective ht.half_dimension i (Circle.exp (2*Real.pi*t))) ∧
       (∀i t,actualNativeStabilizerOneParameter eta hPres S0 F0 ht.effective ht.half_dimension (BR i) t=1 ↔
         ∃m : ℤ,t=(m : ℝ)) ∧
       (∀i j,actualNativeAngularCoordinateJet eta hPres S0 F0 (BR i) j=
         if i=j then 2*Real.pi else 0) ∧
       (Set.range (fun v : N ↦ actualSliceQuadraticMomentum F0
          (originalFormBilinear eta.form p) S0.W v.down)=
         {alpha : K→L[ℝ]ℝ | ∀i,alpha (BR i)≤0})) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,F0,hK,_hJet,_hPhi,_hMul,_hHomeo,_hConn,_hInf,_hdim⟩ :=
    exists_raw_book_native_stabilizer_product psi eta mu ht p
  let hPres := originalToric_pointPreservation psi eta mu ht
  exact ⟨S0,C0,P0,F0,hK,
    ⟨actualNativeIntegralPeriodBasis eta hPres S0 F0 ht.effective ht.half_dimension⟩,
    actualNativeIntegralPeriodBasis_val eta hPres S0 F0 ht.effective ht.half_dimension,
    mem_actualNativePeriodLattice_iff eta hPres S0 F0 ht.effective ht.half_dimension,
    actualNativePrimitiveCircle_injective eta hPres S0 ht.effective ht.half_dimension,
    actualNativeStabilizerOneParameter_native_smooth eta hPres S0 F0 ht.effective ht.half_dimension,
    actualNativeStabilizerOneParameter_native_jet eta hPres S0 F0 ht.effective ht.half_dimension,
    actualNativePeriodBasis_standardCircle eta hPres S0 F0 ht.effective ht.half_dimension,
    actualNativePeriodBasis_unit_time_kernel eta hPres S0 F0 ht.effective ht.half_dimension,
    actualNativePeriodRealBasis_angular eta hPres S0 F0 ht.effective ht.half_dimension,
    actualNativeSliceQuadraticMomentum_range eta hPres S0 F0 ht.effective ht.half_dimension⟩

end CannasHarness.Chapter28RawBookNativeIntegralPeriods
