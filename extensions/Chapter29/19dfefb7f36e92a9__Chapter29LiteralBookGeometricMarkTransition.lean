import CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
import CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph
import CannasHarness.Chapter29LiteralBookNativeMarkChange

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Topology
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookGeometricMarkTransition
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookGeometricClockMonomial
open CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer
open CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
open CannasHarness.Chapter29LiteralBookGeometricFacePhase
open CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
open CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
open CannasHarness.Chapter29LiteralBookPeriodMarkAffineOverlap
open CannasHarness.Chapter29LiteralBookNativeMarkChange

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "Qᴳ" => literalBookGeometricOrbitQuotient normal bound rows q
local notation "QH" => literalBookGeometricOrbitQuotientHomeo normal bound rows q
local notation "p" => literalBookGeometricFaceProjection normal bound rows q
local notation "M" => literalBookGeometricStabilizerMap normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "P₁" => literalBookGeometricFacePhaseHomeo normal bound rows q B idx hi hr ha hc

def literalBookGeometricOrbitMarkHomeo : Qᴳ ≃ₜ (J → BookUnitPhase) :=
  (QH).trans P₁

theorem literalBookGeometricOrbitMarkHomeo_mk (u : K → BookUnitPhase) :
    literalBookGeometricOrbitMarkHomeo normal bound rows q B idx hi hr ha hc (literalBookGeometricOrbitClass normal bound rows q u) =
      P₁ (p u) := rfl

/-- Every valid mark has the same ambient multiplication fibres.
Only the coordinates on their common quotient change. -/
theorem literalBookGeometricMarkedPhase_fibres (u v : K → BookUnitPhase) :
    P₁ (p u) = P₁ (p v) ↔
      ∃ a : A → BookUnitPhase, ∀ k : K, (v k).val = (M a k).val * (u k).val := by
  constructor
  · intro h
    exact (literalBookGeometricFaceProjection_eq_iff normal bound rows q u v).mp ((P₁).injective h)
  · intro h
    exact congrArg (fun x => P₁ x) ((literalBookGeometricFaceProjection_eq_iff normal bound rows q u v).mpr h)

variable {U' J' : Type} [Fintype U'] [Fintype J']
variable (D : Module.Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hi' : ∀ i, idx' i ∈ rows)
  (hr' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (ha' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hc' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "P₂" => literalBookGeometricFacePhaseHomeo normal bound rows q D idx' hi' hr' ha' hc'
local notation "T" => literalBookRealMarkTransition normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'
local notation "π₁" => literalBookNativeCoordinatePeriod normal bound rows q B idx hi hr ha hc

/-- Actual change of the two physical phase-coordinates of the
identical face quotient. No external identification of the
two active label orders is needed. -/
def literalBookGeometricMarkTransitionHomeo : (J → BookUnitPhase) ≃ₜ (J' → BookUnitPhase) :=
  (P₁).symm.trans P₂

local notation "C" => literalBookGeometricMarkTransitionHomeo normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'

theorem literalBookGeometricMarkTransition_on_orbit (x : Qᴳ) :
    C (literalBookGeometricOrbitMarkHomeo normal bound rows q B idx hi hr ha hc x) =
      literalBookGeometricOrbitMarkHomeo normal bound rows q D idx' hi' hr' ha' hc' x := by
  change P₂ ((P₁).symm (P₁ (QH x))) = P₂ (QH x)
  rw [(P₁).symm_apply_apply]

theorem literalBookGeometricMarkTransition_clock (v : J → ℝ) :
    C (bookGeometricProductClock v) = bookGeometricProductClock (T v) := by
  change P₂ ((P₁).symm (bookGeometricProductClock v)) = _
  rw [literalBookGeometricFacePhase_inverse_coordinatePeriod,
    ← literalBookNativePeriod_changeMark normal bound rows q B idx hi hr ha hc
      D idx' hi' hr' ha' hc' v,literalBookGeometricFacePhase_coordinatePeriod]

/-- The transition really is the signed integer monomial in the
actual two complement markings, at every phase, including both
clock cuts. This uses the readout of the same integral quotient. -/
theorem literalBookGeometricMarkTransition_monomial (u : J → BookUnitPhase) (j' : J') :
    (C u j').val = ∏ j : J, (u j).val ^ (D.repr (B (Sum.inr j)) (Sum.inr j')) := by
  obtain ⟨v,hv⟩ := bookGeometricPhaseFamily_real_lifts u
  rw [← funext hv]
  change (C (bookGeometricProductClock v) j').val = _
  rw [literalBookGeometricMarkTransition_clock]
  change P (T v j') = ∏ j : J, (P (v j)) ^ (D.repr (B (Sum.inr j)) (Sum.inr j'))
  rw [literalBookRealMarkTransition_matrix]
  exact bookGeometricClock_monomial v (fun j => D.repr (B (Sum.inr j)) (Sum.inr j'))

theorem literalBookGeometricMarkTransition_inverse_monomial (u : J' → BookUnitPhase) (j : J) :
    ((C).symm u j).val = ∏ j' : J', (u j').val ^ (B.repr (D (Sum.inr j')) (Sum.inr j)) :=
  literalBookGeometricMarkTransition_monomial normal bound rows q D idx' hi' hr' ha' hc'
    B idx hi hr ha hc u j

#print axioms literalBookGeometricOrbitMarkHomeo_mk
#print axioms literalBookGeometricMarkedPhase_fibres
#print axioms literalBookGeometricMarkTransition_on_orbit
#print axioms literalBookGeometricMarkTransition_clock
#print axioms literalBookGeometricMarkTransition_monomial
#print axioms literalBookGeometricMarkTransition_inverse_monomial
end CannasHarness.Chapter29LiteralBookGeometricMarkTransition
