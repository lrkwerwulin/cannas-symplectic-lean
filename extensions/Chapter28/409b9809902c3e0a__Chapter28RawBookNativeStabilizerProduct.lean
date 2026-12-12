import CannasHarness.Chapter28ActualFullStabilizerProductTorus
import CannasHarness.Chapter28RawBookFullHCharacters

/-! Original book toric input at an arbitrary original point gives
native infinitesimal faithfulness and full-rank actual character jets,
then actual full-H topological GROUP identification with a circle product.
No stabilizer connectedness, Lie atlas, diagonalization, rank or product
comparison is supplied. Integral lattice calibration and a local moment
cone / global Delzant28.2 remain separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawBookNativeStabilizerProduct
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
/-- Every original toric point: the full stabilizer is genuinely the
entire product circle group via the actual slice eigencharacters, not a
supplied abstract torus. Native rank and connectedness are conclusions. -/
theorem exists_raw_book_native_stabilizer_product :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0) (F0 : ActualOrbitLocalFactorization psi p),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      (let hPres := originalToric_pointPreservation psi eta mu ht
       let N := NativeHermitianModel (actualSliceHermitianData eta S0)
       Function.Bijective (actualNativeAngularCoordinateJet eta hPres S0 F0) ∧
       Function.Bijective (actualOrthonormalCharacterHom eta hPres S0) ∧
       Nonempty (↥(psi.stabilizer p)≃*(Fin (Module.finrank ℂ N)→Circle)) ∧
       Nonempty (↥(psi.stabilizer p)≃ₜ(Fin (Module.finrank ℂ N)→Circle)) ∧
       ConnectedSpace ↥(psi.stabilizer p) ∧
       (∀b : nativeOrbitKernel (ψ := psi) (p := p),actualKernelIsotropyDerivative F0 b=0→b=0) ∧
       Module.finrank ℂ N=Module.finrank ℝ (actualToricOrbitLinear psi p).ker) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,hK,_hSupport,_Z,_hClosed,_hInj,hdim⟩ :=
    exists_raw_book_fullH_character_coordinates psi eta mu ht p
  obtain ⟨F0⟩ := exists_actual_original_orbit_local_factorization psi p
  let hPres := originalToric_pointPreservation psi eta mu ht
  exact ⟨S0,C0,P0,F0,hK,
    actualNativeAngularCoordinateJet_bijective eta hPres S0 F0 ht.effective ht.half_dimension,
    ⟨actualFullStabilizerCharacterHom_injective eta hPres S0 ht.effective,
      actualFullStabilizerCharacterHom_surjective eta hPres S0 ht.effective ht.half_dimension⟩,
    ⟨actualFullStabilizerProductMulEquiv eta hPres S0 ht.effective ht.half_dimension⟩,
    ⟨actualFullStabilizerProductHomeomorph eta hPres S0 ht.effective ht.half_dimension⟩,
    actual_full_stabilizer_connected eta hPres S0 ht.effective ht.half_dimension,
    actual_native_isotropy_infinitesimal_kernel_trivial F0 ht.effective,hdim⟩

end CannasHarness.Chapter28RawBookNativeStabilizerProduct
