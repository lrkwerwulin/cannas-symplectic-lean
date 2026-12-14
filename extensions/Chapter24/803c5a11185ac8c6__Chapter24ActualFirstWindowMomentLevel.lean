import CannasHarness.Chapter24ActualFirstWindowLevelAtlas

/-! Cannas §24.3 b010: the actual first zero level restricted to the
exact previously established free/regular window. No quotient atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevel

open Ch24ActualOpenLevel Ch24ActualFirstRegular Ch24NativeMomentRestriction
open Ch24ActualCompactFreeRegular Ch24ActualNativeRegularLocus
open Ch24ActualResidualRegular Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

local notation "IE" => 𝓘(ℝ,E)
local notation "IDdual" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "ICdual" => 𝓘(ℝ,C →L[ℝ] ℝ)
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)

/-- The original free/regular window, unchanged, as the native open
manifold inside M. -/
def actualFirstWindowOpen : Opens M :=
  ⟨{x : M | Surjective (mfderiv IE IDdual μ x)} ∩ actualFreeLocus ψ,
    (native_regular_locus_isOpen μ hm.smooth).inter (actualCompactFreeLocus_isOpen ψ)⟩

local notation "W" => actualFirstWindowOpen ψ w μ hm

variable (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "μN" => restrictedMoment (C := C) N.subtype μ

abbrev NativeFirstWindowLevel : Type := ActualOpenLevel W μN 0
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "j" => actualOpenLevelInclusion W μN 0

omit [FiniteDimensional ℝ C] [FiniteDimensional ℝ D] [CompactSpace G] [T2Space M] in
include hi hm in
theorem actual_firstWindowMoment_smooth : ContMDiff IE ICdual ∞ μN :=
  (restrictedMoment_isMomentMap N.subtype ψ μ hi w hm).smooth

include hi in
theorem actual_firstWindowLevel_rank (p : L) :
    Surjective (mfderiv IE ICdual μN (j p)) :=
  actualFirstMoment_regular_of_full ψ w μ hm N hi p.val.val p.val.property.1

local notation "hS" => actual_firstWindowMoment_smooth ψ w μ hm N hi
local notation "hR" => actual_firstWindowLevel_rank ψ w μ hm N hi

/-- Inherited actual-level topology with a single original codimension
model. The atlas is constructed from the literal restricted moment,
not supplied as a hypothesis. -/
@[reducible]
def actualFirstWindowLevelAtlas : ChartedSpace K L :=
  actualOpenLevelCanonicalAtlas W μN hS 0 hR

local notation "A" => actualFirstWindowLevelAtlas (C := C) ψ w μ hm N hi

theorem actual_firstWindowLevel_local_split (p : L) :
    letI := A
    ∃ a : PartialDiffeomorph IE 𝓘(ℝ,(C →L[ℝ] ℝ) × K) W ((C →L[ℝ] ℝ) × K) ∞,
      p.val ∈ a.source ∧ (∀ x ∈ a.source, (a x).1 = μN x.val) ∧
      (chartAt K p).source = (Subtype.val : L → W) ⁻¹' a.source ∧
      (chartAt K p).target = (fun v ↦ (0,v)) ⁻¹' a.target ∧
      (∀ q ∈ (chartAt K p).source, chartAt K p q = (a q.val).2) ∧
      ∀ v ∈ (chartAt K p).target, j ((chartAt K p).symm v) = (a.symm (0,v)).val :=
  actual_openLevel_chart_spec W μN hS 0 hR p

theorem actual_firstWindowLevel_geometry :
    letI := A
    IsManifold IK ∞ L ∧ IsEmbedding j ∧ ContMDiff IK IE ∞ j ∧
      range j = (W : Set M) ∩ μN ⁻¹' {0} ∧
      ∀ p : L, let J : K →L[ℝ] E := mfderiv IK IE j p
        Injective J ∧ J.toLinearMap.range =
          (mfderiv IE ICdual μN (j p) : E →L[ℝ] (C →L[ℝ] ℝ)).toLinearMap.ker :=
  ⟨actual_openLevel_isManifold W μN hS 0 hR,
    actual_openLevel_inclusion_embedding W μN 0,
    actual_openLevel_inclusion_smooth W μN hS 0 hR,
    actual_openLevel_inclusion_range W μN 0,
    actual_openLevel_inclusion_tangent W μN hS 0 hR⟩

omit [FiniteDimensional ℝ C] [LieGroup 𝓘(ℝ,C) ∞ N] in
/-- Every original zero point is in this geometric level, with no
claim about points of the first level outside the previous window. -/
theorem originalZero_subset_actualFirstWindowLevel
    (hf : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    μ ⁻¹' {0} ⊆ range j := by
  intro x hx
  have hW : x ∈ (W : Set M) :=
    ⟨actualMomentDerivative_surjective_of_free ψ w μ hm x (hf x hx),hf x hx⟩
  have hN : μN x = 0 := by
    change (μ x).comp (restrictionIdentityDerivative (C := C) (D := D) N.subtype) = 0
    rw [show μ x = 0 from hx,ContinuousLinearMap.zero_comp]
  exact ⟨⟨⟨x,hW⟩,hN⟩,rfl⟩

#print axioms actual_firstWindowLevel_local_split
#print axioms actual_firstWindowLevel_geometry
#print axioms originalZero_subset_actualFirstWindowLevel
end CannasHarness.Smooth.Ch24ActualFirstLevel
