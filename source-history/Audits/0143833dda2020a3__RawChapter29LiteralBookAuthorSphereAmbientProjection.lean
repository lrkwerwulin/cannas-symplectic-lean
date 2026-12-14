import CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookAuthorSphereAmbientProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionJet
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock

local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "IW" => 𝓘(ℝ,C2)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace

theorem raw_actual_w_punctured_projection :
    ContMDiffOn IW I₂ ∞ bookAuthorSphereAmbientProjection {w : C2 | w ≠ 0} :=
  bookAuthorSphereAmbientProjection_contMDiffOn

theorem raw_actual_w_overlap_same_sphere (w : C2) (h0 : w 0 ≠ 0) (h1 : w 1 ≠ 0) :
    (bookSphereTwoCharts false).symm (w 1 / w 0) =
      (bookSphereTwoCharts true).symm (w 0 / w 1) :=
  (bookAuthorSphereAmbientProjection_in_window false w h0).symm.trans
    (bookAuthorSphereAmbientProjection_in_window true w h1)

theorem raw_actual_w_proj_is_H (w : BookAuthorIntervalLevel) :
    bookAuthorSphereAmbientProjection w.val =
      bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w) :=
  bookAuthorSphereAmbientProjection_on_original w

theorem raw_original_tangent_kernel_onto (w : BookAuthorIntervalLevel) :
    Surjective (bookAuthorSphereRestrictedJet w :
      BookAuthorDiagonalKernel w.val →
        TangentSpace I₂ (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w))) :=
  bookAuthorSphereRestrictedJet_surjective w

theorem raw_full_actual_w_native_pullback (w : BookAuthorIntervalLevel)
    (u v : BookAuthorDiagonalKernel w.val) :
    bookSphereNativeAuthorArea (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w))
      ![bookAuthorSphereRestrictedJet w u,bookAuthorSphereRestrictedJet w v] =
      bookAuthorAmbientArea u.val v.val :=
  bookAuthorSphereRestrictedJet_pullback w u v

theorem raw_actual_projection_vertical (w : BookAuthorIntervalLevel) (v : BookAuthorDiagonalKernel w.val) :
    bookAuthorSphereRestrictedJet w v = 0 ↔ ∃ a : ℝ,
      v.val = a • ((((2*Real.pi : ℝ) : ℂ)*Complex.I) • w.val) :=
  bookAuthorSphereRestrictedJet_kernel_iff_period_vertical w v

theorem raw_actual_restriction_radical (w : BookAuthorIntervalLevel) (v : BookAuthorDiagonalKernel w.val) :
    (∀ u : BookAuthorDiagonalKernel w.val, bookAuthorAmbientArea v.val u.val = 0) ↔
      ∃ a : ℝ, v.val = a • bookAuthorPeriodVertical w.val :=
  bookAuthorRealKernel_area_radical_iff_period_vertical w v

theorem raw_original_orbit_clock_keeps_quotient (w : BookAuthorIntervalLevel) (t : ℝ) :
    bookAuthorOrbitProjection (bookAuthorDiagonalPeriodOrbit w t) = bookAuthorOrbitProjection w :=
  bookAuthorDiagonalPeriodOrbit_actual_fibre w t

theorem raw_literal_ambient_orbit_jet (w : BookAuthorIntervalLevel) :
    HasFDerivAt (fun t : ℝ => (bookAuthorDiagonalPeriodOrbit w t).val)
      (ContinuousLinearMap.toSpanSingleton ℝ ((((2*Real.pi : ℝ) : ℂ)*Complex.I) • w.val))
      0 :=
  bookAuthorDiagonalPeriodOrbit_hasFDerivAt w

#print axioms raw_actual_w_punctured_projection
#print axioms raw_actual_w_overlap_same_sphere
#print axioms raw_actual_w_proj_is_H
#print axioms raw_original_tangent_kernel_onto
#print axioms raw_full_actual_w_native_pullback
#print axioms raw_actual_projection_vertical
#print axioms raw_actual_restriction_radical
#print axioms raw_original_orbit_clock_keeps_quotient
#print axioms raw_literal_ambient_orbit_jet

