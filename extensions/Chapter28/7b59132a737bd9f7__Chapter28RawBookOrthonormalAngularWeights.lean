import CannasHarness.Chapter28ActualNativeAngularWeights
import CannasHarness.Chapter28RawBookFullHCharacters

/-! Original book input constructs actual ON character coordinates,
true smooth Rayleigh native angular jets and signed quadratic momentum.
No ON basis, infinitesimal weights, model/rank or lattice is supplied.
This is a verified local subtarget, NOT general Delzant28.2. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawBookOrthonormalAngularWeights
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
/-- RAW original toric data at every point. Actual smooth native K
character values, ON basis, signed original quadratic and exact residual
kernel are constructed internally, not added as input hypotheses. -/
theorem exists_raw_book_orthonormal_angular_weights :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0) (F0 : ActualOrbitLocalFactorization psi p),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      (let hPres := originalToric_pointPreservation psi eta mu ht
       let N := NativeHermitianModel (actualSliceHermitianData eta S0)
       let e := actualNativeOrthonormalBasis eta hPres S0
       Orthonormal ℂ e ∧
       (∀(h : ↥(psi.stabilizer p)) (i : Fin (Module.finrank ℂ N)),
         actualHermitianSliceUnitaryRepresentation eta hPres S0 h (e i)=
         (actualNativeOrthonormalCharacter eta hPres S0 i h : ℂ)•e i) ∧
       (∀i : Fin (Module.finrank ℂ N),ContDiffOn ℝ ∞
         (fun b : nativeOrbitKernel (ψ := psi) (p := p) ↦
           (actualNativeOrthonormalCharacter eta hPres S0 i (actualKernelStabilizerPatch F0 b) : ℂ))
         (actualKernelPatchWindow F0)) ∧
       (∀(b : nativeOrbitKernel (ψ := psi) (p := p)) (v : N),
         actualSliceQuadraticMomentum F0 (originalFormBilinear eta.form p) S0.W v.down b=
           -(1/2 : ℝ)*∑i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S0 F0 i b*‖e.repr v i‖^2) ∧
       (∀b : nativeOrbitKernel (ψ := psi) (p := p),
         (∀i : Fin (Module.finrank ℂ N),actualNativeAngularWeight eta hPres S0 F0 i b=0) ↔
           ∀w : S0.W,actualKernelIsotropyDerivative F0 b w.val=0) ∧
       Module.finrank ℂ N=Module.finrank ℝ (actualToricOrbitLinear psi p).ker) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,hK,_hSupport,_Z,_hClosed,_hInj,hdim⟩ :=
    exists_raw_book_fullH_character_coordinates psi eta mu ht p
  obtain ⟨F0⟩ := exists_actual_original_orbit_local_factorization psi p
  refine ⟨S0,C0,P0,F0,hK,?_,?_,?_,?_,?_,hdim⟩
  · exact (actualNativeOrthonormalBasis eta (originalToric_pointPreservation psi eta mu ht) S0).orthonormal
  · exact actualNativeOrthonormalBasis_action eta (originalToric_pointPreservation psi eta mu ht) S0
  · exact actualOrthonormalCharacter_smoothOn eta (originalToric_pointPreservation psi eta mu ht) S0 F0
  · exact actualNativeAngularWeight_signed_quadratic eta (originalToric_pointPreservation psi eta mu ht) S0 F0
  · exact actualNativeAngularWeight_zero_iff_native_slice_kernel eta
      (originalToric_pointPreservation psi eta mu ht) S0 F0

end CannasHarness.Chapter28RawBookOrthonormalAngularWeights
