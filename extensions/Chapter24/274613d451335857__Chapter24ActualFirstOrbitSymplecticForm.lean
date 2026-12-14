import CannasHarness.Chapter24ActualFirstReducedTwoFormSmoothClosed
import CannasHarness.Chapter24ActualFirstReducedTwoFormNondegenerate

/-! Package the same first quotient form with its already verified
smooth, closed and nondegenerate parts. The exact original pullback
identifies even the resulting SymplecticForm object uniquely. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitSymplecticForm

open Ch24ActualFirstReducedTwoFormNondegenerate Ch24ActualFirstReducedTwoFormSmoothClosed
open Ch24NativeMomentRestriction Ch24ActualOpenLevel

open Ch24ActualFirstOrbitProjectionSmooth Ch24ActualFirstOrbitBasicComparisons
open Ch24ActualFirstReducedTwoForm Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualOrbitProjectionCoordinates Ch30ActualSliceLevelAtlas

private theorem native_symplecticForm_ext {V X : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    (v w : SymplecticForm V X) (h : v.form = w.form) : v = w := by
  cases v with
  | mk v hv =>
    cases w with
    | mk w hw =>
      change v = w at h
      subst w
      rfl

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

local notation "AM" => actualFirstOrbitIsManifold ψ w μ hm N hi hN
local notation "ω₁" => actualFirstReducedTwoForm ψ w μ hm N hi hN
local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "μN" => restrictedMoment (C := C) N.subtype μ
local notation "j" => actualOpenLevelInclusion W μN 0

/-- The actual reduced form on the original first quotient, not
a newly chosen tensor or a form on a transported carrier. -/
def actualFirstOrbitSymplecticForm (hψ : ψ.IsSymplectic w) :
    letI := AQ
    letI := AM
    SymplecticForm F Q := by
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  have hSC := actual_firstReducedTwoForm_smooth_closed ψ w μ hm N hi hN hψ
  have hND := actual_firstReducedTwoForm_nondegenerate ψ w μ hm N hi hN hψ
  exact ⟨ω₁,hSC.1,hSC.2,hND⟩

local notation "red" => actualFirstOrbitSymplecticForm ψ w μ hm N hi hN

theorem actual_firstOrbitSymplecticForm_sameTensor (hψ : ψ.IsSymplectic w) :
    letI := AQ
    letI := AM
    (red hψ).form = ω₁ := rfl

/-- The full literal pullback equation with the original inclusion
into the original ambient symplectic manifold. -/
theorem actual_firstOrbitSymplecticForm_pullback (hψ : ψ.IsSymplectic w) :
    letI := A
    letI := AQ
    letI := AM
    Form.pullback π₀ (red hψ).form = Form.pullback (E := K) j w.form :=
  actual_firstReducedTwoForm_pullback ψ w μ hm N hi hN hψ

/-- The genuine phase-space form itself is uniquely determined by
pullback along the original first projection. -/
theorem actual_firstOrbitSymplecticForm_existsUnique (hψ : ψ.IsSymplectic w) :
    letI := A
    letI := AQ
    letI := AM
    ∃! η : SymplecticForm F Q, Form.pullback π₀ η.form = Form.pullback (E := K) j w.form := by
  letI := A
  letI := AQ
  letI : IsManifold IF ∞ Q := AM
  have hp := actual_firstOrbitSymplecticForm_pullback ψ w μ hm N hi hN hψ
  refine ⟨red hψ,hp,?_⟩
  intro η hη
  have he : η.form = (red hψ).form :=
    (actual_firstOrbit_pullback_twoForms_injective ψ w μ hm N hi hN) (hη.trans hp.symm)
  exact native_symplecticForm_ext η (red hψ) he

#print axioms actual_firstOrbitSymplecticForm_sameTensor
#print axioms actual_firstOrbitSymplecticForm_pullback
#print axioms actual_firstOrbitSymplecticForm_existsUnique
end CannasHarness.Smooth.Ch24ActualFirstOrbitSymplecticForm
