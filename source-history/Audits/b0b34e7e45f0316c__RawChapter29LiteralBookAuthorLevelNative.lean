import CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Complex
open scoped ContDiff Manifold
namespace RawChapter29LiteralBookAuthorLevelNative
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection

local notation "IZ" => 𝓘(ℝ,ℝ × ℂ)
local notation "IW" => 𝓘(ℝ,C2)
local notation "IS" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace (ℝ × ℂ) BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IS ∞ BookRoundSphere := bookRoundSphere_real_isManifold

theorem north_original_actual_readout (w : BookAuthorIntervalLevel) (k : Bool) :
    bookLevelActualChart false k w =
      (bookPhaseClockChart k (bookUnitize (w.val 0)),w.val 1 / w.val 0) := rfl

theorem south_original_actual_readout (w : BookAuthorIntervalLevel) (k : Bool) :
    bookLevelActualChart true k w =
      (bookPhaseClockChart k (bookUnitize (w.val 1)),w.val 0 / w.val 1) := rfl

theorem north_true_inverse (u : BookUnitPhase) (z : ℂ) :
    (bookLevelPhaseRatioChart false).symm (u,z) =
      bookLevelPhaseRatioParameter false (u,z) ∧
    ((bookLevelPhaseRatioChart false).symm (u,z)).val 0 =
      u.val * (bookSphereAuthorSectionRadius z : ℂ) ∧
    ((bookLevelPhaseRatioChart false).symm (u,z)).val 1 =
      u.val * (bookSphereAuthorSectionRadius z : ℂ) * z :=
  ⟨rfl,bookLevelPhaseRatioParameter_base false (u,z),bookLevelPhaseRatioParameter_other false (u,z)⟩

theorem south_true_inverse (u : BookUnitPhase) (z : ℂ) :
    (bookLevelPhaseRatioChart true).symm (u,z) =
      bookLevelPhaseRatioParameter true (u,z) ∧
    ((bookLevelPhaseRatioChart true).symm (u,z)).val 1 =
      u.val * (bookSphereAuthorSectionRadius z : ℂ) ∧
    ((bookLevelPhaseRatioChart true).symm (u,z)).val 0 =
      u.val * (bookSphereAuthorSectionRadius z : ℂ) * z :=
  ⟨rfl,bookLevelPhaseRatioParameter_base true (u,z),bookLevelPhaseRatioParameter_other true (u,z)⟩

theorem actual_cross_transition (k l : Bool) :
    ContDiffOn ℝ ∞ ((bookLevelActualChart false k).symm.trans (bookLevelActualChart true l))
      ((bookLevelActualChart false k).symm.trans (bookLevelActualChart true l)).source :=
  bookLevelActualChart_transition false k true l

theorem original_level_real_three_atlas :
    IsManifold IZ ∞ BookAuthorIntervalLevel :=
  bookAuthorLevel_isManifold

theorem original_subtype_value_smooth :
    ContMDiff IZ IW ∞ (Subtype.val : BookAuthorIntervalLevel → C2) :=
  bookAuthorLevel_inclusion_contMDiff

theorem literal_tangent_image (w : BookAuthorIntervalLevel) :
    (mfderiv IZ IW (Subtype.val : BookAuthorIntervalLevel → C2) w).toLinearMap.range =
      (fderiv ℝ (fun v : C2 => (1 - Real.pi * normSq (v 0)) +
        (1 - Real.pi * normSq (v 1))) w.val).toLinearMap.ker :=
  bookLevelInclusionJet_range w

theorem literal_quotient_intrinsic_smooth_rank :
    ContMDiff IZ IS ∞ (bookAuthorDiagonalSphereHomeomorph ∘ bookAuthorOrbitProjection) ∧
    ∀ w : BookAuthorIntervalLevel,
      Surjective (mfderiv IZ IS
        (bookAuthorDiagonalSphereHomeomorph ∘ bookAuthorOrbitProjection) w) :=
  ⟨bookAuthorNativeProjection_contMDiff,bookAuthorNativeProjection_mfderiv_surjective⟩

theorem literal_quotient_intrinsic_full_pullback (w : BookAuthorIntervalLevel)
    (u v : TangentSpace IZ w) :
    bookSphereNativeAuthorArea (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w))
      ![mfderiv IZ IS (bookAuthorDiagonalSphereHomeomorph ∘ bookAuthorOrbitProjection) w u,
        mfderiv IZ IS (bookAuthorDiagonalSphereHomeomorph ∘ bookAuthorOrbitProjection) w v] =
      bookAuthorAmbientArea
        (mfderiv IZ IW (Subtype.val : BookAuthorIntervalLevel → C2) w u)
        (mfderiv IZ IW (Subtype.val : BookAuthorIntervalLevel → C2) w v) :=
  bookAuthorNativeProjection_pullback w u v

theorem literal_quotient_intrinsic_period_kernel (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    mfderiv IZ IS (bookAuthorDiagonalSphereHomeomorph ∘ bookAuthorOrbitProjection) w v = 0 ↔
      ∃ t : ℝ, mfderiv IZ IW (Subtype.val : BookAuthorIntervalLevel → C2) w v =
        t • ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) • w.val) :=
  bookAuthorNativeProjection_kernel_iff w v

#print axioms north_original_actual_readout
#print axioms south_original_actual_readout
#print axioms north_true_inverse
#print axioms south_true_inverse
#print axioms actual_cross_transition
#print axioms original_level_real_three_atlas
#print axioms original_subtype_value_smooth
#print axioms literal_tangent_image
#print axioms literal_quotient_intrinsic_smooth_rank
#print axioms literal_quotient_intrinsic_full_pullback
#print axioms literal_quotient_intrinsic_period_kernel
end RawChapter29LiteralBookAuthorLevelNative
