import CannasHarness.Chapter24ActualFirstOrbitSmoothAtlas

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitSmoothAtlasRaw

open Ch22OrbitStabilizer Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFirstOrbitSmoothAtlas Ch30ActualSliceLevelAtlas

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

local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi

/-- Literal quotient, Euclidean common model, chart family and native
orbit derivative; no Hausdorffness or projection smoothness promised. -/
theorem literalFirstOrbitQuotientManifoldAndAtlas (hN : IsClosed (N : Set G)) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    letI : MulAction N L := asMulAction a
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ K - Module.finrank ℝ C))
    let Q := Quotient (MulAction.orbitRel N L)
    let c := actualFirstOrbitCommonChart ψ w μ hm N hi hN
    letI : ChartedSpace F Q := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    IsManifold 𝓘(ℝ,F) ∞ Q ∧
      atlas F Q = Set.range c ∧
      (∀ p : L, Quotient.mk (MulAction.orbitRel N L) p ∈ (c p).source) ∧
      (∀ p : L,
        let S : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p) 1
        Module.finrank ℝ (actualSliceComplement S) = Module.finrank ℝ K - Module.finrank ℝ C) ∧
      Module.finrank ℝ F = Module.finrank ℝ E - (Module.finrank ℝ C + Module.finrank ℝ C) := by
  letI := A
  exact ⟨actualFirstOrbitIsManifold ψ w μ hm N hi hN,
    actual_firstOrbitAtlas_eq ψ w μ hm N hi hN,
    actual_firstOrbitCommonChart_contains ψ w μ hm N hi hN,
    actual_firstLevel_complement_finrank ψ w μ hm N hi,
    native_firstOrbitModel_finrank_ambient C E⟩

#print axioms literalFirstOrbitQuotientManifoldAndAtlas
end CannasHarness.Smooth.Ch24ActualFirstOrbitSmoothAtlasRaw

