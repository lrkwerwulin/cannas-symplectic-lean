import CannasHarness.Chapter29LiteralBookAuthorLevelTangent
import CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section

open Set Function Filter Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookAuthorSphereAmbientProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionJet
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent

local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)
local notation "IS" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IS ∞ BookRoundSphere := bookRoundSphere_real_isManifold

abbrev bookAuthorNativeProjection : BookAuthorIntervalLevel → BookRoundSphere :=
  bookAuthorDiagonalSphereHomeomorph ∘ bookAuthorOrbitProjection

private theorem native_projection_eq_ambient_comp :
    bookAuthorNativeProjection =
      bookAuthorSphereAmbientProjection ∘ (Subtype.val : BookAuthorIntervalLevel → C2) :=
  funext fun w => (bookAuthorSphereAmbientProjection_on_original w).symm

theorem bookAuthorNativeProjection_contMDiff :
    ContMDiff IZ IS ∞ bookAuthorNativeProjection := by
  rw [native_projection_eq_ambient_comp]
  intro w
  exact (bookAuthorSphereAmbientProjection_contMDiffAt w.val (bookOriginalLevel_nonzero w)).comp w
    bookAuthorLevel_inclusion_contMDiff.contMDiffAt

/-- The actual intrinsic manifold differential, not the earlier ambient
restriction alone. The two are intertwined by the actual inclusion jet. -/
theorem bookAuthorNativeProjection_mfderiv (w : BookAuthorIntervalLevel) :
    mfderiv IZ IS bookAuthorNativeProjection w =
      (bookAuthorSphereRestrictedJet w).comp (bookAuthorLevelTangentToKernel w).toContinuousLinearMap := by
  have hm : HasMFDerivAt IW IS bookAuthorSphereAmbientProjection w.val (bookProjectionAmbientJet w.val) :=
    ((bookAuthorSphereAmbientProjection_contMDiffAt w.val (bookOriginalLevel_nonzero w)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h := (hm.comp w (bookLevelInclusion_hasMFDerivAt w)).mfderiv
  rw [← native_projection_eq_ambient_comp] at h
  rw [h]
  apply ContinuousLinearMap.ext
  intro v
  change bookProjectionAmbientJet w.val (bookLevelInclusionJet w v) =
    (bookAuthorSphereRestrictedJet w (bookAuthorLevelTangentToKernel w v) : ℂ)
  rw [bookAuthorSphereRestrictedJet_eval,bookAuthorLevelTangentToKernel_val]

theorem bookAuthorNativeProjection_mfderiv_surjective (w : BookAuthorIntervalLevel) :
    Surjective (mfderiv IZ IS bookAuthorNativeProjection w) := by
  rw [bookAuthorNativeProjection_mfderiv]
  exact (bookAuthorSphereRestrictedJet_surjective w).comp (bookAuthorLevelTangentToKernel w).surjective

theorem bookAuthorNativeProjection_kernel_iff (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    mfderiv IZ IS bookAuthorNativeProjection w v = 0 ↔
      ∃ t : ℝ, bookLevelInclusionJet w v = t • bookAuthorPeriodVertical w.val := by
  rw [bookAuthorNativeProjection_mfderiv]
  change bookAuthorSphereRestrictedJet w (bookAuthorLevelTangentToKernel w v) = 0 ↔ _
  rw [← bookAuthorLevelTangentToKernel_val w v]
  exact bookAuthorSphereRestrictedJet_kernel_iff_period_vertical w (bookAuthorLevelTangentToKernel w v)

/-- The full native pairing on the genuine smooth original zero level,
with the exact same round-area form and the literal ambient standard form. -/
theorem bookAuthorNativeProjection_pullback (w : BookAuthorIntervalLevel) (u v : TangentSpace IZ w) :
    bookSphereNativeAuthorArea (bookAuthorNativeProjection w)
      ![mfderiv IZ IS bookAuthorNativeProjection w u,mfderiv IZ IS bookAuthorNativeProjection w v] =
    bookAuthorAmbientArea (bookLevelInclusionJet w u) (bookLevelInclusionJet w v) := by
  rw [bookAuthorNativeProjection_mfderiv]
  exact bookAuthorSphereRestrictedJet_pullback w
    (bookAuthorLevelTangentToKernel w u) (bookAuthorLevelTangentToKernel w v)

#print axioms bookAuthorNativeProjection_contMDiff
#print axioms bookAuthorNativeProjection_mfderiv
#print axioms bookAuthorNativeProjection_mfderiv_surjective
#print axioms bookAuthorNativeProjection_kernel_iff
#print axioms bookAuthorNativeProjection_pullback
end CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
