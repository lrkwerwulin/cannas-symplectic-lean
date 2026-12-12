import CannasHarness.Chapter09WeinsteinCotangentOpen
import CannasHarness.CodexAIGCWeinstein
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09WeinsteinCotangentHistoricalBridge
open Ch09CanonicalZeroSection Ch09WeinsteinCotangentEndpoint Ch09WeinsteinCotangentOpen
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local instance : IsManifold IC ∞ C:=Ch02Cotangent.cotangent_manifold

/-- A bridge into the exact archived statement declaration. Nonempty
is needed ONLY by its total ambient partial-inverse representation;
it is NOT a restriction added to original9.3, whose native Opens
main theorem is already empty-inclusive. -/
theorem historical_api_from_original9_3 [SigmaCompactSpace M] [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) :
    weinsteinCotangentNeighborhoodStatement S w := by
  intro hLag
  obtain ⟨r,hr,hPB⟩:=exists_weinstein_cotangent_partial S w hLag
  refine ⟨r.toOpenPartialHomeomorph,?_,?_,?_,r.contMDiffOn_toFun,r.contMDiffOn_invFun,hPB⟩
  · rintro _ ⟨p,rfl⟩
    exact (hr p).1
  · rintro _ ⟨p,rfl⟩
    exact (hr p).2.1
  · intro p
    exact (hr p).2.2

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- Literal historical total-map statement has a real representation
obstruction at empty source/nonempty ambient. This does NOT refute
the book theorem, whose correct open-subset conclusion is proved. -/
theorem historical_empty_representation_obstruction [IsEmpty N] [Nonempty M]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ¬weinsteinCotangentNeighborhoodStatement S w := by
  intro h
  obtain ⟨e,_,_,_,_,_,_⟩:=h hLag
  exact IsEmpty.false (e.symm (Classical.arbitrary M)).proj

#print axioms historical_api_from_original9_3
#print axioms historical_empty_representation_obstruction
end CannasHarness.Smooth.Ch09WeinsteinCotangentHistoricalBridge
