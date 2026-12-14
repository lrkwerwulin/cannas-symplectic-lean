import CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookRealQuotientComplement
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookGeometricFacePhase
open CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
open CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph

theorem rawActualPhysicalHalfPeriod :
    (literalBookAddCircleGeometricHomeo ((1/2 : ℝ) : BookAddCircle)).val = -1 := by
  rw [literalBookAddCircleGeometricHomeo_real]
  exact phaseClock_half

theorem rawActualPhysicalPeriodKernel (a b : ℝ) :
    (literalBookAddCircleGeometricHomeo (a : BookAddCircle)).val =
    (literalBookAddCircleGeometricHomeo (b : BookAddCircle)).val ↔
      ∃ z : ℤ, a = b + (z : ℝ) := by
  rw [literalBookAddCircleGeometricHomeo_real,literalBookAddCircleGeometricHomeo_real]
  exact phaseClock_eq_iff_int a b

variable {K F U J : Type} [Fintype K] [Fintype U] [Fintype J]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ) (B : Module.Basis (U ⊕ J) ℤ (K → ℤ)) (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "R" => literalBookRealComplementReadout normal bound rows q B idx hIdx hRow hActive hCover
local notation "A" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hIdx hRow hActive hCover
local notation "G" => bookGeometricProductChartedSpace (J := J)
local notation "E" => (J → ℝ)
local notation "I" => 𝓘(ℝ,E)
local notation "Q" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "M" => (J → BookUnitPhase)
local notation "e" => literalBookGeometricFacePhaseDiffeomorph normal bound rows q B idx hIdx hRow hActive hCover

theorem rawActualPhaseDiffeomorph_clock (x : K → ℝ) (j : J) :
    (e (literalBookAmbientToFacePhase normal bound rows q x) j).val =
      Complex.exp (((R x j : ℝ) : ℂ) * bookSpherePeriodRate) :=
  congrArg Subtype.val (literalBookGeometricFacePhase_original normal bound rows q B idx hIdx hRow hActive hCover x j)

theorem rawActualPhaseDiffeomorph_inverse (v : E) :
    letI := A
    letI := G
    (e).symm (fun j => bookSpherePeriodPhase (v j)) =
      literalBookNativeCoordinatePeriod normal bound rows q B idx hIdx hRow hActive hCover v := by
  letI := A
  letI := G
  exact literalBookGeometricFacePhase_inverse_coordinatePeriod normal bound rows q B idx hIdx hRow hActive hCover v

theorem rawActualAddGivesMultiplication (x y : Q) (j : J) :
    (e (x+y) j).val = (e x j).val * (e y j).val :=
  literalBookGeometricFacePhase_add_val normal bound rows q B idx hIdx hRow hActive hCover x y j

theorem rawActualGeometricProductAtlas :
    letI := G
    IsManifold I ∞ M := bookGeometricProduct_isManifold (J := J)

theorem rawActualSmoothGeometricQuotientComparison :
    letI := A
    letI := G
    ContMDiff I I ∞ (e : Q → M) ∧ ContMDiff I I ∞ ((e).symm : M → Q) := by
  letI := A
  letI := G
  exact ⟨(e).contMDiff,(e).symm.contMDiff⟩

theorem rawActualProductPhaseChart_at (u v : M) (j : J) :
    letI := bookNativeUnitPhaseChartedSpace
    letI := G
    chartAt E u v j = chartAt ℝ (u j) (v j) :=
  bookGeometricProductChartAt_component u v j

#print axioms rawActualPhysicalHalfPeriod
#print axioms rawActualPhysicalPeriodKernel
#print axioms rawActualPhaseDiffeomorph_clock
#print axioms rawActualPhaseDiffeomorph_inverse
#print axioms rawActualAddGivesMultiplication
#print axioms rawActualGeometricProductAtlas
#print axioms rawActualSmoothGeometricQuotientComparison
#print axioms rawActualProductPhaseChart_at
