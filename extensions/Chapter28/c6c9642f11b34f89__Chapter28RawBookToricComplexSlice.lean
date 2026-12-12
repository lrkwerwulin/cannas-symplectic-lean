import CannasHarness.Chapter28RawToricSliceComplexSupport
import CannasHarness.Chapter28ActualNativeComplexSliceRepresentation

/-! Original book toric input constructs the genuine complex full-H
slice action, not an assumed unitary/weight model. The native topological
group instance is DERIVED from the original Lie structure in this raw
entry. Integral weights, their basis and the local polyhedral moment
cone remain separate unproved goals; no Delzant28.2 credit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawBookToricComplexSlice
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28ActualNativeComplexSliceRepresentation
open CannasHarness.Chapter28NativeToricSliceDimension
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
/-- RAW ORIGINAL book toric manifold at ANY point: the same actual
canonical Hamiltonian comparison plus ACTUAL faithful complex-linear
full stabilizer representation of complex dimension dim ker dOrbit.
No complex module, weight basis, connected stabilizer, model, chart or
cone witness is an input. This is the necessary slice representation
bridge toward the manifold-to-Delzant-image direction, not a cone theorem. -/
theorem exists_raw_book_toric_complex_slice :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      Nonempty (ActualToricSliceComplexSupport S0) ∧
      (letI : Module ℂ S0.W := actualSliceComplexModule eta S0
       Function.Injective (actualNativeComplexSliceRepresentation eta
         (originalToric_pointPreservation psi eta mu ht) S0) ∧
       Module.finrank ℂ S0.W=Module.finrank ℝ (actualToricOrbitLinear psi p).ker) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,hK,hSupport⟩ := exists_raw_original_toric_slice_complex_support (psi := psi) (eta := eta) (p := p) mu ht
  exact ⟨S0,C0,P0,hK,hSupport,
    actual_effective_complexSliceRepresentation_injective eta (originalToric_pointPreservation psi eta mu ht) S0 ht.effective,
    actual_toric_complexSlice_dimension eta S0 ht.half_dimension⟩

end CannasHarness.Chapter28RawBookToricComplexSlice
