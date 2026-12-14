import CannasHarness.Chapter24ActualOrbitProjectionCoordinates

/-! The unchanged first orbit projection is smooth in the newly
installed actual common-model atlas, with exact local formulas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitProjectionSmooth

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualOrbitProjectionCoordinates Ch30ActualSliceLevelAtlas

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

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "c" => actualFirstOrbitCommonChart ψ w μ hm N hi hN
local notation "AP" => actualFirstOrbitAtlasPatch ψ w μ hm N hi hN
local notation "Euc" => actualFirstOrbitEuclideanEquiv ψ w μ hm N hi
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN

theorem actual_firstOrbitProjection_patch (p : L) :
    letI := A
    letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
    let s := (AP p).val
    (π₀ ⁻¹' (c p).source = (s.R : Set L)) ∧
      (∀ z : s.R, c p (π₀ z.val) = Euc p (s.product.symm z).val.2) := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  exact ⟨native_normalizedOrbit_source_preimage aN s.B s.R s.product s.patch (Euc p) s.saturated,
    native_normalizedOrbit_coordinate aN s.B s.R s.product s.patch (Euc p)⟩

theorem actual_firstOrbitCommonChart_mem_maximalAtlas (p : L) :
    letI := AQ
    c p ∈ IsManifold.maximalAtlas IF ∞ Q := by
  letI := AQ
  letI := actualFirstOrbitIsManifold ψ w μ hm N hi hN
  have hc : c p ∈ atlas F Q := by
    rw [actual_firstOrbitAtlas_eq ψ w μ hm N hi hN]
    exact ⟨p,rfl⟩
  exact IsManifold.subset_maximalAtlas hc

theorem actual_firstOrbitProjection_coordinate_smoothAt (p : L) :
    letI := A
    ContMDiffAt IK IF ∞ ((c p : Q → F) ∘ π₀) p := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  have he := actual_firstOrbitProjection_patch ψ w μ hm N hi hN p
  have hmem : p ∈ π₀ ⁻¹' (c p).source :=
    actual_firstOrbitCommonChart_contains ψ w μ hm N hi hN p
  have hp : p ∈ (s.R : Set L) := he.1 ▸ hmem
  let f : L → F := (c p : Q → F) ∘ π₀
  have hEq : f ∘ (Subtype.val : s.R → L) = nativeNormalizedOrbitReadout s.B s.R s.product (Euc p) :=
    funext he.2
  have hR : ContMDiff IK IF ∞ (f ∘ (Subtype.val : s.R → L)) := by
    rw [hEq]
    exact native_normalizedOrbitReadout_smooth s.B s.R s.product (Euc p)
  exact contMDiffAt_subtype_iff.mp (hR (⟨p,hp⟩ : s.R))

/-- The first-stage quotient map on the exact original carrier is
C∞, rather than only a continuous or open map. -/
theorem actual_firstOrbitProjection_smooth :
    letI := A
    letI := AQ
    ContMDiff IK IF ∞ π₀ := by
  letI := A
  letI := AQ
  intro p
  have hc := actual_firstOrbitCommonChart_mem_maximalAtlas ψ w μ hm N hi hN p
  have hs := actual_firstOrbitCommonChart_contains ψ w μ hm N hi hN p
  have hcoord := actual_firstOrbitProjection_coordinate_smoothAt ψ w μ hm N hi hN p
  have hInverse := contMDiffAt_symm_of_mem_maximalAtlas hc ((c p).map_source hs)
  have hh := hInverse.comp p hcoord
  apply hh.congr_of_eventuallyEq
  have hcontinuous := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).continuous
  filter_upwards [((c p).open_source.preimage hcontinuous).mem_nhds hs] with z hz
  exact ((c p).left_inv hz).symm

#print axioms actual_firstOrbitProjection_patch
#print axioms actual_firstOrbitCommonChart_mem_maximalAtlas
#print axioms actual_firstOrbitProjection_coordinate_smoothAt
#print axioms actual_firstOrbitProjection_smooth
end CannasHarness.Smooth.Ch24ActualFirstOrbitProjectionSmooth

