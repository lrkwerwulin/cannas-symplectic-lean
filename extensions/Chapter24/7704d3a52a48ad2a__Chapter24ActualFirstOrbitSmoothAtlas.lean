import CannasHarness.Chapter24ActualOrbitCommonRecharted
import CannasHarness.Chapter23ActualOrbitSmoothAtlas

/-! Cannas §24.3 b010: install the common-model smooth atlas on the
unchanged restricted first-level orbit quotient. Projection,
separation/countability, and the reduced form are not asserted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitSmoothAtlas

open Ch23ActualOrbit Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow
open Ch24ActualOrbitPatchCoordinates Ch24ActualFirstLevelOrbitChart Ch24ActualFirstLevelOrbitSmoothOverlap
open Ch24ActualOrbitCommonModel Ch24ActualOrbitCommonRecharted Ch30ActualSliceLevelAtlas

/-- Data retained from the exact already verified saturated chart
rather than a new or abstract coordinate patch. -/
structure NativeOrbitAtlasPatch {C K H M V : Type}
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group H] [TopologicalSpace H] [ChartedSpace C H]
    [TopologicalSpace M] [ChartedSpace K M] [ chartProduct : ChartedSpace (C × V) (H × V)]
    (α : SmoothAction C H K M) where
  B : Opens V
  R : Opens M
  product : Diffeomorph 𝓘(ℝ,C × V) 𝓘(ℝ,K) (nativeSaturatedProductDomain (H := H) B) R ∞
  patch : NativeOrbitPatchChart α B R product.toHomeomorph
  saturated : ∀ n : H, α.action n '' (R : Set M) = R

/-- Common Euclidean coordinates from the actual first-level tangent
model and the true N identity tangent model. -/
abbrev NativeFirstOrbitModel (C E : Type)
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  NativeOrbitCommonCoordinates C (ActualStandardLevelCoordinates E (C →L[ℝ] ℝ))

theorem native_firstOrbitModel_finrank_ambient (C E : Type)
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ C] :
    Module.finrank ℝ (NativeFirstOrbitModel C E) =
      Module.finrank ℝ E - (Module.finrank ℝ C + Module.finrank ℝ C) := by
  have hd : Module.finrank ℝ (C →L[ℝ] ℝ) = Module.finrank ℝ C :=
    (show Module.Dual ℝ C ≃ₗ[ℝ] (C →L[ℝ] ℝ) from LinearMap.toContinuousLinearMap).finrank_eq.symm.trans
      Subspace.dual_finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ
    (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (C →L[ℝ] ℝ)))) -
      Module.finrank ℝ C))) = _
  rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,hd]
  omega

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

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "F" => NativeFirstOrbitModel C E

theorem actual_firstLevel_complement_finrank (p : L) :
    Module.finrank ℝ (actualSliceComplement (S p)) = Module.finrank ℝ K - Module.finrank ℝ C :=
  native_orbitComplement_finrank (S p) (actual_firstLevel_generator_injective ψ w μ hm N hi p)

def actualFirstOrbitEuclideanEquiv (p : L) : actualSliceComplement (S p) ≃L[ℝ] F :=
  nativeOrbitComplementEuclideanEquiv (S p) (actual_firstLevel_generator_injective ψ w μ hm N hi p)

/-- Choose a precise previously verified native patch through the
class of p, retaining saturation and the original product map. -/
def actualFirstOrbitAtlasPatch (hN : IsClosed (N : Set G)) (p : L) :
    letI := A
    let V := actualSliceComplement (S p)
    letI := nativeActionSliceProductCharts C N V
    {s : NativeOrbitAtlasPatch (V := V) aN // π₀ p ∈ s.patch.chart.source} := by
  letI := A
  let V := actualSliceComplement (S p)
  letI := nativeActionSliceProductCharts C N V
  have h : Nonempty {s : NativeOrbitAtlasPatch (V := V) aN // π₀ p ∈ s.patch.chart.source} := by
    obtain ⟨B,R,d,c,_,hp,hSat,_⟩ := actual_firstLevel_orbitChart_at ψ w μ hm N hi hN p
    exact ⟨⟨⟨B,R,d,c,hSat⟩,hp⟩⟩
  exact Classical.choice h

variable (hN : IsClosed (N : Set G))

/-- Real charts on the SAME orbit carrier, now expressed in the
common model using the actual continuous linear chart reparametrizations. -/
def actualFirstOrbitCommonChart (p : L) : OpenPartialHomeomorph Q F := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (actualFirstOrbitAtlasPatch ψ w μ hm N hi hN p).val
  exact nativeOrbitRechart s.patch.chart (actualFirstOrbitEuclideanEquiv ψ w μ hm N hi p)

theorem actual_firstOrbitCommonChart_contains (p : L) :
    π₀ p ∈ (actualFirstOrbitCommonChart ψ w μ hm N hi hN p).source := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  exact (actualFirstOrbitAtlasPatch ψ w μ hm N hi hN p).property

theorem actual_firstOrbitCommonCharts_cover (y : Q) :
    ∃ p : L, y ∈ (actualFirstOrbitCommonChart ψ w μ hm N hi hN p).source := by
  obtain ⟨p,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
  exact ⟨p,actual_firstOrbitCommonChart_contains ψ w μ hm N hi hN p⟩

theorem actual_firstOrbitCommonChart_change_smooth (p₁ p₂ : L) :
    let c := actualFirstOrbitCommonChart ψ w μ hm N hi hN
    ContDiffOn ℝ ∞ ((c p₁).symm.trans (c p₂)) ((c p₁).symm.trans (c p₂)).source := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p₁))
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p₂))
  let s₁ := (actualFirstOrbitAtlasPatch ψ w μ hm N hi hN p₁).val
  let s₂ := (actualFirstOrbitAtlasPatch ψ w μ hm N hi hN p₂).val
  have h := (actual_firstLevel_orbitCharts_smoothOverlap ψ w μ hm N hi p₁ p₂
    s₁.B s₁.R s₂.B s₂.R s₁.product s₂.product s₁.patch s₂.patch s₁.saturated s₂.saturated).1
  exact nativeOrbitRechart_change_contDiffOn s₁.patch.chart s₂.patch.chart
    (actualFirstOrbitEuclideanEquiv ψ w μ hm N hi p₁)
    (actualFirstOrbitEuclideanEquiv ψ w μ hm N hi p₂) h

/-- The atlas is installed on the original orbit quotient topology,
not on a replacement type or a transported topology. -/
@[reducible]
def actualFirstOrbitChartedSpace : ChartedSpace F Q :=
  indexedChartedSpace (actualFirstOrbitCommonChart ψ w μ hm N hi hN)
    (actual_firstOrbitCommonCharts_cover ψ w μ hm N hi hN)

theorem actual_firstOrbitAtlas_eq :
    letI := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    atlas F Q = Set.range (actualFirstOrbitCommonChart ψ w μ hm N hi hN) := rfl

theorem actualFirstOrbitIsManifold :
    letI := actualFirstOrbitChartedSpace ψ w μ hm N hi hN
    IsManifold 𝓘(ℝ,F) ∞ Q :=
  indexedIsManifold (actualFirstOrbitCommonChart ψ w μ hm N hi hN)
    (actual_firstOrbitCommonCharts_cover ψ w μ hm N hi hN)
    (actual_firstOrbitCommonChart_change_smooth ψ w μ hm N hi hN)

#print axioms native_firstOrbitModel_finrank_ambient
#print axioms actual_firstLevel_complement_finrank
#print axioms actual_firstOrbitCommonChart_contains
#print axioms actual_firstOrbitCommonCharts_cover
#print axioms actual_firstOrbitCommonChart_change_smooth
#print axioms actualFirstOrbitIsManifold
end CannasHarness.Smooth.Ch24ActualFirstOrbitSmoothAtlas

