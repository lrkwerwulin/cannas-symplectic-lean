import CannasHarness.Chapter29LiteralBookGeometricMarkTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookGeometricNativeMarkTransition
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeMarkChange
open CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
open CannasHarness.Chapter29LiteralBookGeometricFacePhaseDiffeomorph
open CannasHarness.Chapter29LiteralBookGeometricMarkTransition

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

variable {U' J' : Type} [Fintype U'] [Fintype J']
variable (D : Module.Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hi' : ∀ i, idx' i ∈ rows)
  (hr' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (ha' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hc' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "I₁" => 𝓘(ℝ,J → ℝ)
local notation "I₂" => 𝓘(ℝ,J' → ℝ)
local notation "AG₁" => bookGeometricProductChartedSpace (J := J)
local notation "AG₂" => bookGeometricProductChartedSpace (J := J')
local notation "AQ₁" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hi hr ha hc
local notation "AQ₂" => literalBookAdditiveNativeChartedSpace normal bound rows q D idx' hi' hr' ha' hc'
local notation "φ₁" => literalBookGeometricFacePhaseDiffeomorph normal bound rows q B idx hi hr ha hc
local notation "φ₂" => literalBookGeometricFacePhaseDiffeomorph normal bound rows q D idx' hi' hr' ha' hc'
local notation "φ" => literalBookNativeMarkDiffeomorph normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'
local notation "C" => literalBookGeometricMarkTransitionHomeo normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'

/-- Smooth comparison in the true product of the prior physical
phase atlases; the intermediate map is the identity of the original
additive quotient carrying the two verified native marks. -/
def literalBookGeometricNativeMarkDiffeomorph :
    letI := AG₁
    letI := AG₂
    (J → BookUnitPhase) ≃ₘ⟮I₁,I₂⟯ (J' → BookUnitPhase) := by
  letI := AG₁
  letI := AG₂
  letI := AQ₁
  letI := AQ₂
  exact (φ₁).symm.trans ((φ).trans φ₂)

local notation "e" => literalBookGeometricNativeMarkDiffeomorph normal bound rows q B idx hi hr ha hc
  D idx' hi' hr' ha' hc'

theorem literalBookGeometricNativeMarkDiffeomorph_value (u : J → BookUnitPhase) :
    e u = C u := rfl

theorem literalBookGeometricNativeMarkDiffeomorph_inverse_value (u : J' → BookUnitPhase) :
    letI := AG₁
    letI := AG₂
    (e).symm u = (C).symm u := rfl

theorem literalBookGeometricNativeMarkDiffeomorph_monomial (u : J → BookUnitPhase) (j' : J') :
    (e u j').val = ∏ j : J, (u j).val ^ (D.repr (B (Sum.inr j)) (Sum.inr j')) :=
  literalBookGeometricMarkTransition_monomial normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' u j'

theorem literalBookGeometricNativeMarkDiffeomorph_inverse_monomial (u : J' → BookUnitPhase) (j : J) :
    letI := AG₁
    letI := AG₂
    ((e).symm u j).val = ∏ j' : J', (u j').val ^ (B.repr (D (Sum.inr j')) (Sum.inr j)) :=
  literalBookGeometricMarkTransition_inverse_monomial normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' u j

#print axioms literalBookGeometricNativeMarkDiffeomorph
#print axioms literalBookGeometricNativeMarkDiffeomorph_value
#print axioms literalBookGeometricNativeMarkDiffeomorph_inverse_value
#print axioms literalBookGeometricNativeMarkDiffeomorph_monomial
#print axioms literalBookGeometricNativeMarkDiffeomorph_inverse_monomial
end CannasHarness.Chapter29LiteralBookGeometricNativeMarkTransition
