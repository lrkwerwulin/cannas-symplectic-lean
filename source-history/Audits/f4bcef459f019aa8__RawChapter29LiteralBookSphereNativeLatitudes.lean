import CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSphereNativeLatitude
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace

theorem raw_phase_alias_period (t s : ℝ) :
    (bookSpherePeriodPhase t).val = (bookSpherePeriodPhase s).val ↔
      ∃ m : ℤ, t = s + m :=
  phaseClock_eq_iff_int t s

theorem raw_literal_native_atlas :
    IsManifold I₁ ∞ BookUnitPhase :=
  bookNativeUnitPhase_isManifold

theorem raw_latitude_native_equivalence (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    letI := bookPhysicalLatitudeChartedSpace hh
    Nonempty (BookUnitPhase ≃ₘ⟮I₁,I₁⟯ {p : BookRoundSphere // bookSphereHeight p = h}) :=
  ⟨bookPhysicalLatitudeDiffeomorph hh⟩

theorem raw_latitude_native_inclusion (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    letI := bookPhysicalLatitudeChartedSpace hh
    ContMDiff I₁ I₂ ∞ (Subtype.val : {p : BookRoundSphere // bookSphereHeight p = h} → BookRoundSphere) :=
  bookPhysicalLatitude_nativeInclusion_contMDiff hh

theorem raw_latitude_equator_literal_chart (u : BookUnitPhase) :
    bookNorthSphereChart (bookPhysicalLatitudeHomeomorph (h := (0 : ℝ)) (by norm_num [Set.mem_Ioo]) u).val = u.val := by
  rw [bookPhysicalLatitude_north]
  simp [bookLatitudeNorthRadius,bookPhysicalLatitudeRadius,bookLatitudeRadius,interiorToBookHeight]

theorem raw_literal_native_action :
    ContMDiff (ModelWithCorners.prod I₁ I₂) I₂ ∞
      (fun x : BookUnitPhase × BookRoundSphere => bookSphereUnitPhaseRotate x.1 x.2) :=
  bookSphereOriginalUnitPhase_joint_smooth

theorem raw_original_quotient_phase (u : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookAuthorResidualRotation u w)) =
      bookSphereUnitPhaseRotate u (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) :=
  bookSphereUnitPhaseRotate_original u w

theorem raw_free_phases_and_only_singular_poles (u v : BookUnitPhase) (p : BookRoundSphere) :
    (bookSphereHeight p ∈ Ioo (-1 : ℝ) 1 →
       (bookSphereUnitPhaseRotate u p = bookSphereUnitPhaseRotate v p ↔ u=v)) ∧
    ((¬ Surjective (mfderiv I₂ I₁ bookSphereHeight p)) ↔
       p = bookNorthSpherePole ∨ p = bookSouthSpherePole) :=
  ⟨bookSphereUnitPhaseRotate_free_of_interior u v p,bookPhysicalHeight_critical_iff_poles p⟩

theorem raw_actual_latitude_is_one_orbit (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    bookSphereHeight ⁻¹' ({h} : Set ℝ) =
      range (fun t : ℝ => bookSphereRealRotation t
        (bookPhysicalLatitudeHomeomorph hh bookLatitudeBasePhase).val) :=
  bookPhysicalLatitude_eq_clockOrbit h hh

#print axioms raw_phase_alias_period
#print axioms raw_literal_native_atlas
#print axioms raw_latitude_native_equivalence
#print axioms raw_latitude_native_inclusion
#print axioms raw_latitude_equator_literal_chart
#print axioms raw_literal_native_action
#print axioms raw_original_quotient_phase
#print axioms raw_free_phases_and_only_singular_poles
#print axioms raw_actual_latitude_is_one_orbit

