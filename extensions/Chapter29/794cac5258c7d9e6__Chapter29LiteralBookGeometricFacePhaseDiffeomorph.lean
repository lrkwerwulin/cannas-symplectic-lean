import CannasHarness.Chapter29LiteralBookGeometricFacePhase
import CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
import CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
open CannasHarness.Chapter29LiteralBookGeometricFacePhase
open CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "c" => literalBookAdditiveNativeCenter normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "E" => (J → ℝ)
local notation "G" => (J → BookUnitPhase)
local notation "IE" => 𝓘(ℝ,E)
local notation "π" => literalBookNativeCoordinatePeriod normal bound rows q B idx hIdx hRow hActive hCover
local notation "Chart" => literalBookAdditiveCubeChart normal bound rows q B idx hIdx hRow hActive hCover
local notation "AQ" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hIdx hRow hActive hCover
local notation "AG" => bookGeometricProductChartedSpace (J := J)
local notation "P" => literalBookGeometricFacePhaseHomeo normal bound rows q B idx hIdx hRow hActive hCover
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookGeometricFacePhase_coordinatePeriod (v : E) :
    P (π v) = bookGeometricProductClock v := by
  funext j
  rw [literalBookNativeCoordinatePeriod_apply,literalBookGeometricFacePhase_period,(EH).apply_symm_apply]
  rfl

theorem literalBookGeometricFacePhase_inverse_coordinatePeriod (v : E) :
    (P).symm (bookGeometricProductClock v) = π v := by
  rw [← literalBookGeometricFacePhase_coordinatePeriod normal bound rows q B idx hIdx hRow hActive hCover,
    (P).symm_apply_apply]

theorem literalBookGeometricFacePhase_forward_contMDiff :
    letI := AQ
    letI := AG
    ContMDiff IE IE ∞ (P : Qt → G) := by
  letI := AQ
  letI := AG
  intro x
  let a := c x
  have hx : x ∈ (Chart a).source :=
    literalBookAdditiveNativeCenter_mem normal bound rows q B idx hIdx hRow hActive hCover x
  have hE := literalBookAdditiveCubeChart_contMDiffOn normal bound rows q B idx hIdx hRow hActive hCover a
  have H : ContMDiffOn IE IE ∞ (P : Qt → G) (Chart a).source := by
    apply ((bookGeometricProductClock_contMDiff (J := J)).comp_contMDiffOn hE).congr
    intro y hy
    rw [show (bookGeometricProductClock ∘ Chart a) y = bookGeometricProductClock (Chart a y) from rfl,
      ← literalBookGeometricFacePhase_coordinatePeriod normal bound rows q B idx hIdx hRow hActive hCover,
      literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q B idx hIdx hRow hActive hCover a
        ((Chart a).map_source hy),(Chart a).left_inv hy]
  exact (H x hx).contMDiffAt ((Chart a).open_source.mem_nhds hx)

theorem literalBookGeometricFacePhase_inverse_contMDiff :
    letI := AQ
    letI := AG
    ContMDiff IE IE ∞ ((P).symm : G → Qt) := by
  letI := AQ
  letI := AG
  intro u
  let b := bookGeometricProductChartKind u
  let S := (bookGeometricProductChart b).source
  have hu : u ∈ S := bookGeometricProductChartKind_mem u
  have h : ContMDiffOn IE IE ∞
      (fun y : G => bookGeometricProductChart b y + fun j => phaseChartShift (b j)) S := by
    have he : ContDiff ℝ ∞ (fun v : E => v + fun j => phaseChartShift (b j)) :=
      contDiff_id.add contDiff_const
    change ContMDiffOn IE IE ∞
      ((fun v : E => v + fun j => phaseChartShift (b j)) ∘ bookGeometricProductChart b) S
    exact he.contMDiff.comp_contMDiffOn (bookGeometricProductChart_contMDiffOn b)
  have hπ := literalBookNativeCoordinatePeriod_contMDiff normal bound rows q B idx hIdx hRow hActive hCover
  have H : ContMDiffOn IE IE ∞ ((P).symm : G → Qt) S := by
    apply (hπ.comp_contMDiffOn h).congr
    intro y hy
    change (P).symm y = π (bookGeometricProductChart b y + fun j => phaseChartShift (b j))
    rw [← literalBookGeometricFacePhase_inverse_coordinatePeriod normal bound rows q B idx
      hIdx hRow hActive hCover,bookGeometricProductClock_chart_rep b hy]
  exact (H u hu).contMDiffAt ((bookGeometricProductChart b).open_source.mem_nhds hu)

/-- The actual geometric-phase homeomorphism becomes a native
diffeomorphism, retaining the previously built additive quotient
atlas and using precisely the physical product phase charts. -/
def literalBookGeometricFacePhaseDiffeomorph :
    letI := AQ
    letI := AG
    Qt ≃ₘ⟮IE,IE⟯ G := by
  letI := AQ
  letI := AG
  exact {
    toEquiv := (P).toEquiv
    contMDiff_toFun := literalBookGeometricFacePhase_forward_contMDiff normal bound rows q B idx hIdx hRow hActive hCover
    contMDiff_invFun := literalBookGeometricFacePhase_inverse_contMDiff normal bound rows q B idx hIdx hRow hActive hCover }

theorem literalBookGeometricFacePhaseDiffeomorph_value (x : Qt) :
    literalBookGeometricFacePhaseDiffeomorph normal bound rows q B idx hIdx hRow hActive hCover x = P x := rfl

#print axioms literalBookGeometricFacePhase_coordinatePeriod
#print axioms literalBookGeometricFacePhase_inverse_coordinatePeriod
#print axioms literalBookGeometricFacePhase_forward_contMDiff
#print axioms literalBookGeometricFacePhase_inverse_contMDiff
#print axioms literalBookGeometricFacePhaseDiffeomorph
#print axioms literalBookGeometricFacePhaseDiffeomorph_value
end CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph
