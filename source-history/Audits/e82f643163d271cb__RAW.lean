import CannasHarness.Chapter24ActualFirstOrbitProjectionSurjective

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitProjectionRaw

open Ch22OrbitStabilizer Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstOrbitSmoothAtlas Ch30ActualSliceLevelAtlas
open Ch24ActualFirstOrbitProjectionSmooth Ch24ActualFirstOrbitProjectionSurjective

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))
  (hN : IsClosed (N : Set G))

local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi

/-- This audit uses the literal quotient constructor on every true native
point, and the untouched saturated product for every normalized chart. -/
theorem literalFirstProjectionCoordinatesAndSubmersive (p : L) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    letI : MulAction N L := asMulAction a
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    let Q := Quotient (MulAction.orbitRel N L)
    let q : L → Q := Quotient.mk (MulAction.orbitRel N L)
    letI : ChartedSpace F Q := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    letI := nativeActionSliceProductCharts C N (actualSliceComplement (actualFirstLevelGeneratorMap ψ w μ hm N hi p))
    let s := (actualFirstOrbitAtlasPatch ψ w μ hm N hi hN p).val
    let c := actualFirstOrbitCommonChart ψ w μ hm N hi hN p
    (q ⁻¹' c.source = (s.R : Set L)) ∧
    (∀ x : s.R, c (q x.val) = (actualFirstOrbitEuclideanEquiv ψ w μ hm N hi p) (s.product.symm x).val.2) ∧
    ContMDiff IK 𝓘(ℝ,F) ∞ q ∧
    (∀ x : L, Surjective (show K →L[ℝ] F from mfderiv IK 𝓘(ℝ,F) q x)) := by
  letI := A
  let h := actual_firstOrbitProjection_patch ψ w μ hm N hi hN p
  exact ⟨h.1,h.2,actual_firstOrbitProjection_smooth ψ w μ hm N hi hN,
    actual_firstOrbitProjection_mfderiv_surjective ψ w μ hm N hi hN⟩

#print axioms literalFirstProjectionCoordinatesAndSubmersive
end CannasHarness.Smooth.Ch24ActualFirstOrbitProjectionRaw

