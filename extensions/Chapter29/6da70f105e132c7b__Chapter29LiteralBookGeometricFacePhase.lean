import CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
import CannasHarness.Chapter29LiteralBookAdditiveComplementTopology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Topology
open scoped ComplexConjugate
namespace CannasHarness.Chapter29LiteralBookGeometricFacePhase
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookRealQuotientComplement
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveComplementTopology

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "T" => literalBookFaceComplementPhaseTopologyEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "R" => literalBookRealComplementReadout normal bound rows q B idx hIdx hRow hActive hCover

/-- Exact homeomorphism of the original additive face quotient with
the true geometric unit-phase product, in the given complement slots. -/
def literalBookGeometricFacePhaseHomeo : Qt ≃ₜ (J → BookUnitPhase) :=
  (T).toHomeomorph.trans (Homeomorph.piCongrRight fun _ : J => literalBookAddCircleGeometricHomeo)

local notation "P" => literalBookGeometricFacePhaseHomeo normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookGeometricFacePhase_period (x : Qr) (j : J) :
    P (ρ x) j = bookSpherePeriodPhase (EH x j) := by
  change literalBookAddCircleGeometricHomeo (T (ρ x) j) = _
  rw [literalBookFaceComplementPhaseTopologyEquiv_period]
  exact literalBookAddCircleGeometricHomeo_real (EH x j)

theorem literalBookGeometricFacePhase_original (x : K → ℝ) (j : J) :
    P (literalBookAmbientToFacePhase normal bound rows q x) j =
      bookSpherePeriodPhase (R x j) := by
  change literalBookAddCircleGeometricHomeo (T (literalBookAmbientToFacePhase normal bound rows q x) j) = _
  rw [literalBookFaceComplementPhaseTopologyEquiv_original]
  exact literalBookAddCircleGeometricHomeo_real (R x j)

theorem literalBookGeometricFacePhase_inverse_real (v : J → ℝ) :
    (P).symm (fun j => bookSpherePeriodPhase (v j)) = ρ ((EH).symm v) := by
  apply (P).injective
  rw [(P).apply_symm_apply]
  funext j
  rw [literalBookGeometricFacePhase_period,(EH).apply_symm_apply]

theorem literalBookGeometricFacePhase_add_val (x y : Qt) (j : J) :
    (P (x+y) j).val = (P x j).val * (P y j).val := by
  change (literalBookAddCircleGeometricHomeo (T (x+y) j)).val =
    (literalBookAddCircleGeometricHomeo (T x j)).val * (literalBookAddCircleGeometricHomeo (T y j)).val
  rw [map_add,Pi.add_apply]
  exact literalBookAddCircleGeometricHomeo_add_val _ _

theorem literalBookGeometricFacePhase_neg_val (x : Qt) (j : J) :
    (P (-x) j).val = conj (P x j).val := by
  change (literalBookAddCircleGeometricHomeo (T (-x) j)).val =
    conj (literalBookAddCircleGeometricHomeo (T x j)).val
  rw [map_neg,Pi.neg_apply]
  exact literalBookAddCircleGeometricHomeo_neg_val _

#print axioms literalBookGeometricFacePhaseHomeo
#print axioms literalBookGeometricFacePhase_period
#print axioms literalBookGeometricFacePhase_original
#print axioms literalBookGeometricFacePhase_inverse_real
#print axioms literalBookGeometricFacePhase_add_val
#print axioms literalBookGeometricFacePhase_neg_val
end CannasHarness.Chapter29LiteralBookGeometricFacePhase
