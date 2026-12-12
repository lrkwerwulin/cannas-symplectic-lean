import CannasHarness.Chapter28NormalizedOrbitMomentMatching

/-! The actual smaller MOMENT-MATCHING neighborhood has a genuine open
invariant image in original M containing the whole original orbit.
This is not the larger old tube falsely called globally symplectic. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawInvariantOrbitMoserData
open CannasHarness.Chapter28ControlledOrbitMoserFlow
open CannasHarness.Chapter28OrbitRelativeSymplecticComparison
open CannasHarness.Chapter28NormalizedOrbitMomentMatching
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance actualQuotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube
local instance actualQuotientManifold : IsManifold IE ∞ Q := tube_isManifold P.tube




variable (A : ActualInvariantOrbitMoserData eta hPres S C P)
  (F : ActualControlledOrbitMoserFlow eta hPres S C P A)



def actualMomentMatchingOriginalImage : Set M :=
  actualOrbitComparisonMap eta hPres S C P A F '' actualMomentMatchingDomain eta hPres S C P A F

theorem actualMomentMatchingOriginalImage_open : IsOpen (actualMomentMatchingOriginalImage eta hPres S C P A F) := by
  let e := actualOrbitComparisonDiffeomorph eta hPres S C P A F
  have h := (tubeOpen P.tube).isOpen.isOpenMap_subtype_val _
    (e.toHomeomorph.isOpenMap _ (actualMomentMatchingDomain_open eta hPres S C P A F))
  rw [←image_comp] at h
  change IsOpen (actualMomentMatchingOriginalImage eta hPres S C P A F) at h
  exact h

theorem actualMomentMatchingOriginalImage_invariant (a : G) (x : M)
    (hx : x∈actualMomentMatchingOriginalImage eta hPres S C P A F) :
    ψ.action a x∈actualMomentMatchingOriginalImage eta hPres S C P A F := by
  obtain ⟨q,hq,rfl⟩ := hx
  exact ⟨quotientAction P.tube a q,(actualMomentMatchingDomain_invariant eta hPres S C P A F a q).mpr hq,
    actual_original_orbit_comparison_equivariant eta hPres S C P A F a q
      (actualMomentMatchingDomain_subset eta hPres S C P A F hq)⟩

theorem actualMomentMatchingOriginalImage_contains_orbit :
    range (fun g : G ↦ ψ.action g p)⊆actualMomentMatchingOriginalImage eta hPres S C P A F := by
  rintro _ ⟨g,rfl⟩
  exact ⟨tubeProjection P.tube (g,⟨0,P.tube.normal_zero⟩),
    actualMomentMatchingDomain_contains_orbit eta hPres S C P A F ⟨g,rfl⟩,
    actual_original_orbit_comparison_zero_representative eta hPres S C P A F g⟩

end CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
