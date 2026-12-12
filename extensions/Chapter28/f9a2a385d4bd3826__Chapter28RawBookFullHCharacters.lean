import CannasHarness.Chapter28ActualHermitianSliceCharacters
import CannasHarness.Chapter28RawBookToricComplexSlice

/-! RAW original book toric input constructs actual full-H Hermitian
character coordinates. No invariant metric/J, unitary representation,
character, diagonalization, stabilizer connectedness or lattice basis
is a premise. This is a LOCAL representation/topology ingredient only. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawBookFullHCharacters
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookToricComplexSlice
open CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28ActualHermitianSliceCharacters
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
/-- RAW original IsSymplecticToric constructs the genuine full-H
Hermitian character decomposition and closed-subgroup embedding at ANY
point, with exactly dim ker dOrbit complex character lines including
multiplicity. It preserves the earlier actual Hamiltonian comparison.
No assertion that H is connected, weights independent/integral basis,
image a full torus or moment image a polyhedral cone is made. -/
theorem exists_raw_book_fullH_character_coordinates :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      Nonempty (ActualToricSliceComplexSupport S0) ∧
      ∃ Z : NativeCharacterDecomposition (actualHermitianSliceUnitaryRepresentation eta
        (originalToric_pointPreservation psi eta mu ht) S0),
      IsClosedEmbedding (nativeCharacterCoordinateHom _ Z) ∧
      Function.Injective (nativeCharacterCoordinateHom _ Z) ∧
      Module.finrank ℂ (NativeHermitianModel (actualSliceHermitianData eta S0))=
        Module.finrank ℝ (actualToricOrbitLinear psi p).ker := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,hK,hSupport,_hComplex⟩ :=
    exists_raw_book_toric_complex_slice (psi := psi) (eta := eta) (mu := mu) (ht := ht) (p := p)
  refine ⟨S0,C0,P0,hK,hSupport,actualHermitianSliceCharacterDecomposition eta
    (originalToric_pointPreservation psi eta mu ht) S0,?_,?_,?_⟩
  · exact actualFullStabilizerCharacterHom_closedEmbedding eta
      (originalToric_pointPreservation psi eta mu ht) S0 ht.effective
  · exact actualFullStabilizerCharacterHom_injective eta
      (originalToric_pointPreservation psi eta mu ht) S0 ht.effective
  · exact actualHermitianSlice_toric_dimension eta S0 ht.half_dimension

end CannasHarness.Chapter28RawBookFullHCharacters
