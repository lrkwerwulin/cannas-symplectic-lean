import CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Complex
open scoped Manifold ContDiff
namespace RawChapter29LiteralBookSphereHamilton
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
open CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets
open CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace

theorem raw_actual_original_residual_clock (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorDiagonalSphereHomeomorph
      (bookAuthorOrbitProjection (bookAuthorResidualRotation (bookSpherePeriodPhase t) w)) =
      bookSphereRealRotation t (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) ∧
    bookSphereRealRotation (t+1) (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) =
      bookSphereRealRotation t (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) :=
  ⟨bookSphereRealRotation_original_w t w,
    bookSphereRealRotation_periodic (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) t⟩

theorem raw_actual_clock_joint_native_smooth :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
      (fun q : ℝ × BookRoundSphere => bookSphereRealRotation q.1 q.2) :=
  bookSphereRealRotation_joint_smooth

theorem raw_native_generator_north (p : BookRoundSphere) (hp : p ∈ bookNorthSphereChart.source) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) bookNorthSphereChart p (bookSpherePeriodGenerator p) =
      (2 * (Real.pi : ℂ) * Complex.I) * bookNorthSphereChart p :=
  bookSphereNativeGenerator_in_chart false p hp

theorem raw_native_generator_south (p : BookRoundSphere) (hp : p ∈ bookSouthSphereChart.source) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) bookSouthSphereChart p (bookSpherePeriodGenerator p) =
      -(2 * (Real.pi : ℂ) * Complex.I) * bookSouthSphereChart p :=
  bookSphereNativeGenerator_in_chart true p hp

theorem raw_actual_physical_generator (p : BookRoundSphere) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,BookCartesian3) bookSphereCartesian p (bookSpherePeriodGenerator p) =
      ![-(2*Real.pi) * p.val 1,(2*Real.pi) * p.val 0,0] :=
  bookSphereNativeGenerator_cartesian p

theorem raw_actual_moment_readout (w : BookAuthorIntervalLevel) :
    bookSphereHeight (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) =
      1 - Real.pi * Complex.normSq (w.val 1) :=
  bookSphereHeight_literal_residual_moment w

theorem raw_actual_plus_height_hamilton (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : TangentSpace 𝓘(ℝ,ℂ) p) :
    bookSphereNativeAuthorArea p ![bookSpherePeriodGenerator p,v] =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) bookSphereHeight p v :=
  bookSphereNativeHeight_hamiltonian p v

theorem raw_actual_both_poles_critical :
    bookSpherePeriodGenerator bookNorthSpherePole = 0 ∧ bookSpherePeriodGenerator bookSouthSpherePole = 0 ∧
    (∀ v : TangentSpace 𝓘(ℝ,ℂ) bookNorthSpherePole,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) bookSphereHeight bookNorthSpherePole v = 0) ∧
    (∀ v : TangentSpace 𝓘(ℝ,ℂ) bookSouthSpherePole,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) bookSphereHeight bookSouthSpherePole v = 0) :=
  ⟨bookSphereBothPoles_fixed_and_critical.2.1.1,bookSphereBothPoles_fixed_and_critical.2.1.2,
    bookSphereBothPoles_fixed_and_critical.2.2.1,bookSphereBothPoles_fixed_and_critical.2.2.2⟩

#print axioms raw_actual_original_residual_clock
#print axioms raw_actual_clock_joint_native_smooth
#print axioms raw_native_generator_north
#print axioms raw_native_generator_south
#print axioms raw_actual_physical_generator
#print axioms raw_actual_moment_readout
#print axioms raw_actual_plus_height_hamilton
#print axioms raw_actual_both_poles_critical
end RawChapter29LiteralBookSphereHamilton
