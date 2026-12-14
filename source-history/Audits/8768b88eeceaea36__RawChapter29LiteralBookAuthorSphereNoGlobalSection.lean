import CannasHarness.Chapter29LiteralBookAuthorSphereNoGlobalSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Topology
open scoped unitInterval
namespace CannasHarness.RawChapter29LiteralBookAuthorSphereNoGlobalSection
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookSphereEquatorNoContinuousAngle
open CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh
open CannasHarness.Chapter29LiteralBookPhysicalPhaseDiskLift
open CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk
open CannasHarness.Chapter29LiteralBookAuthorSphereNoGlobalSection

theorem rawUniformRadialMesh
    (f : Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1) (hf : Continuous f) :
    ∃ n : ℕ, ∀ k < n+1, ∀ x : Metric.closedBall (0 : ℂ) 1,
      dist (f (bookClosedComplexDiskRadial (x,bookPhaseDiskMesh n (k+1)))).val
        (f (bookClosedComplexDiskRadial (x,bookPhaseDiskMesh n k))).val < 1 :=
  bookPhaseDisk_exists_uniform_mesh f hf

theorem rawPrescribedDiskCenterLift
    (f : Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1) (hf : Continuous f)
    (t : ℝ) (ht : bookSpherePeriodPhase t = f bookClosedComplexDiskCenter) :
    ∃ l : Metric.closedBall (0 : ℂ) 1 → ℝ, Continuous l ∧ l bookClosedComplexDiskCenter = t ∧
      ∀ z, bookSpherePeriodPhase (l z) = f z :=
  bookPhysicalPhaseDisk_exists_continuous_realLift f hf t ht

theorem rawNorthHemisphereInverse (z : ℂ) :
    (bookSphereTwoCharts false).symm z ∈ bookPhysicalHemisphereSet false ↔ z ∈ Metric.closedBall (0 : ℂ) 1 :=
  bookPhysicalHemisphere_inverse_mem_iff false z

theorem rawSouthHemisphereInverse (z : ℂ) :
    (bookSphereTwoCharts true).symm z ∈ bookPhysicalHemisphereSet true ↔ z ∈ Metric.closedBall (0 : ℂ) 1 :=
  bookPhysicalHemisphere_inverse_mem_iff true z

theorem rawPhysicalHemispherePhase (b : Bool)
    (f : BookPhysicalHemisphere b → Metric.sphere (0 : ℂ) 1) (hf : Continuous f) :
    ∃ l : BookPhysicalHemisphere b → ℝ, Continuous l ∧ ∀ p, bookSpherePeriodPhase (l p) = f p :=
  bookPhysicalHemisphere_has_continuous_realLift b f hf

theorem rawPhysicalSectionClutchingAngle
    (sec : BookRoundSphere → BookAuthorIntervalLevel) (hc : Continuous sec)
    (hp : ∀ p, bookAuthorNativeProjection (sec p) = p) (b : Bool) :
    ∃ l : BookPhysicalLatitude 0 → ℝ, Continuous l ∧ ∀ p,
      bookSpherePeriodPhase (l p) = bookAuthorSphereClutchingCoefficient b (bookAuthorPhysicalEquatorIncl p) :=
  bookAuthorSection_gives_equatorRealAngle sec hc hp b

theorem rawNoGlobalSectionOfActualProjection (sec : BookRoundSphere → BookAuthorIntervalLevel)
    (hc : Continuous sec) (hp : ∀ p, bookAuthorNativeProjection (sec p) = p) : False :=
  bookAuthorNativeProjection_no_continuous_section ⟨sec,hc,hp⟩

theorem rawNoTopologicalProductOverPhysicalBase
    (e : Metric.sphere (0 : ℂ) 1 × BookRoundSphere ≃ₜ BookAuthorIntervalLevel)
    (hp : ∀ u p, bookAuthorNativeProjection (e (u,p)) = p) : False :=
  bookAuthorNativeProjection_no_product_homeomorph ⟨e,fun q => hp q.1 q.2⟩

#print axioms rawUniformRadialMesh
#print axioms rawPrescribedDiskCenterLift
#print axioms rawNorthHemisphereInverse
#print axioms rawSouthHemisphereInverse
#print axioms rawPhysicalHemispherePhase
#print axioms rawPhysicalSectionClutchingAngle
#print axioms rawNoGlobalSectionOfActualProjection
#print axioms rawNoTopologicalProductOverPhysicalBase
end CannasHarness.RawChapter29LiteralBookAuthorSphereNoGlobalSection
