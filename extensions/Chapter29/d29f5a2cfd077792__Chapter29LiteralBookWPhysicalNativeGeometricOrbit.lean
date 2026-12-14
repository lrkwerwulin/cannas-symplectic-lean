import CannasHarness.Chapter29LiteralBookWPhysicalNativeFibreAtlas
import CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
import CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookWPhysicalNativeGeometricOrbit
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
open CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer
open CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
open CannasHarness.Chapter29LiteralBookGeometricFacePhase
open CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
open CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
open CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout
open CannasHarness.Chapter29LiteralBookWPhysicalNativeFibreAtlas

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "Y" => BookWPhysicalMomentFibre normal bound rows

variable (hβ : Surjective (bookWPhysicalRealNormal normal rows))
  (x : BookWPhysicalOrbitQuotient normal bound rows)
local notation "q" => (μ hβ x)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "Fq" => Y hβ q
local notation "Gq" => literalBookGeometricOrbitQuotient normal bound rows q
local notation "ψ" => bookWPhysicalFibrePhaseHomeo normal bound rows hβ x
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q

/-- Before choosing a mark, the actual fibre is the same quotient
of physical complex phases by the signed active monomial. -/
def bookWPhysicalFibreGeometricOrbitHomeo : Gq ≃ₜ Fq :=
  (literalBookGeometricOrbitQuotientHomeo normal bound rows q).trans (ψ)

theorem bookWPhysicalFibreGeometricOrbitHomeo_on_phase (u : K → BookUnitPhase) :
    (bookWPhysicalFibreGeometricOrbitHomeo normal bound rows hβ x
      (literalBookGeometricOrbitClass normal bound rows q u)).val =
      res hβ ((bookGeometricUnitProductHomeo K).symm u) x := rfl

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, bookWPhysicalQuotientMoment normal bound rows hβ x
      (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, bookWPhysicalQuotientMoment normal bound rows hβ x
      (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

include hβ x B idx hi hr ha hc

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "E" => (J → ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "G" => (J → BookUnitPhase)
local notation "AW" => bookWPhysicalFibreChartedSpace normal bound rows hβ x B idx hi hr ha hc
local notation "AG" => bookGeometricProductChartedSpace (J := J)
local notation "AQ" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hi hr ha hc
local notation "Cw" => bookWPhysicalFibreCubeChart normal bound rows hβ x B idx hi hr ha hc
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hi hr ha hc
local notation "P" => literalBookGeometricFacePhaseHomeo normal bound rows q B idx hi hr ha hc
local notation "p" => literalBookNativeCoordinatePeriod normal bound rows q B idx hi hr ha hc

/-- Genuine marked native comparison on the actual inherited
moment fibre, using its physical cube atlas rather than an auxiliary
chart on the surrounding symplectic quotient. -/
def bookWPhysicalFibreGeometricDiffeomorph :
    letI := AW
    letI := AG
    Fq ≃ₘ⟮IE,IE⟯ G := by
  letI := AW
  letI := AG
  letI := AQ
  exact (bookWPhysicalFibrePhaseDiffeomorph normal bound rows hβ x B idx hi hr ha hc).symm.trans
    (literalBookGeometricFacePhaseDiffeomorph normal bound rows q B idx hi hr ha hc)

local notation "F" => bookWPhysicalFibreGeometricDiffeomorph normal bound rows hβ x B idx hi hr ha hc

theorem bookWPhysicalFibreGeometricDiffeomorph_value (y : Fq) :
    F y = P ((ψ).symm y) := rfl

theorem bookWPhysicalFibreGeometricDiffeomorph_inverse_period (v : E) :
    letI := AW
    letI := AG
    (F).symm (bookGeometricProductClock v) = (ψ) (p v) := by
  letI := AW
  letI := AG
  change (ψ) ((P).symm (bookGeometricProductClock v)) = _
  rw [literalBookGeometricFacePhase_inverse_coordinatePeriod]

/-- A real physical phase produces the actual inverse chart value,
on that chart's true open target and at its true original label. -/
theorem bookWPhysicalFibreCubeChart_inverse_on_physical_clock (a : Qr)
    (u : K → ℝ) (v : E) (hu : EH ((W).mkQ u) = v) (hv : v ∈ (Cw a).target) :
    ((Cw a).symm v).val = res hβ (literalBookStockPeriod K u) x := by
  have hv' : v ∈ (literalBookAdditiveCubeChart normal bound rows q B idx hi hr ha hc a).target := by
    rwa [bookWPhysicalFibreCubeChart_target] at hv
  rw [bookWPhysicalFibreCubeChart_inverse,
    ← literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q B idx hi hr ha hc a hv',
    ← hu,literalBookNativeCoordinatePeriod_on_original,literalBookRealFacePeriodization_mkQ]
  change ((ψ) (QuotientAddGroup.mk' H (literalBookStockPeriod K u))).val = _
  rw [bookWPhysicalFibrePhaseHomeo_apply]
  rfl

/-- Actual inverse native geometric phase coordinates evaluated at
an arbitrary period-one physical clock, not at a formal angle. -/
theorem bookWPhysicalFibreGeometricDiffeomorph_inverse_on_physical_clock (u : K → ℝ) :
    letI := AW
    letI := AG
    ((F).symm (bookGeometricProductClock (EH ((W).mkQ u)))).val =
      res hβ (literalBookStockPeriod K u) x := by
  letI := AW
  letI := AG
  rw [bookWPhysicalFibreGeometricDiffeomorph_inverse_period,literalBookNativeCoordinatePeriod_on_original,
    literalBookRealFacePeriodization_mkQ]
  change ((ψ) (QuotientAddGroup.mk' H (literalBookStockPeriod K u))).val = _
  rw [bookWPhysicalFibrePhaseHomeo_apply]
  rfl

#print axioms bookWPhysicalFibreGeometricOrbitHomeo_on_phase
#print axioms bookWPhysicalFibreGeometricDiffeomorph_value
#print axioms bookWPhysicalFibreGeometricDiffeomorph_inverse_period
#print axioms bookWPhysicalFibreCubeChart_inverse_on_physical_clock
#print axioms bookWPhysicalFibreGeometricDiffeomorph_inverse_on_physical_clock
end CannasHarness.Chapter29LiteralBookWPhysicalNativeGeometricOrbit
