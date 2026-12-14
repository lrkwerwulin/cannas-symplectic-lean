import CannasHarness.Chapter29LiteralBookGeometricNativeMarkTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section

open Set Function Topology
open scoped BigOperators ContDiff Manifold
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookGeometricClockMonomial
open CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer
open CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
open CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
open CannasHarness.Chapter29LiteralBookGeometricMarkTransition
open CannasHarness.Chapter29LiteralBookGeometricNativeMarkTransition

theorem rawActualClockSignedInverse (t : ℝ) :
    P (-t) = (P t)⁻¹ := by
  simpa using bookGeometricClock_mul_int t (-1)

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F) (q : (K → ℝ) → ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "Qᴳ" => literalBookGeometricOrbitQuotient normal bound rows q
local notation "c" => literalBookGeometricOrbitClass normal bound rows q
local notation "H" => literalBookGeometricOrbitQuotientHomeo normal bound rows q
local notation "M" => literalBookGeometricStabilizerMap normal bound rows q

theorem rawActualGeometricOrbitMonomial (u v : K → BookUnitPhase) :
    letI : Fintype A := Fintype.ofFinite A
    c u = c v ↔
      ∃ a : A → BookUnitPhase, ∀ k : K,
        (v k).val = (∏ j : A, (a j).val ^ (normal j.val.val k)) * (u k).val := by
  letI : Fintype A := Fintype.ofFinite A
  simpa only [literalBookGeometricStabilizerMap_monomial] using
    literalBookGeometricOrbitQuotient_eq_iff normal bound rows q u v

theorem rawActualGeometricOrbitProjection (x : K → ℝ) :
    H (c (fun k => bookSpherePeriodPhase (x k))) =
      literalBookAmbientToFacePhase normal bound rows q x := by
  rw [literalBookGeometricOrbitQuotientHomeo_mk,literalBookGeometricFaceProjection_real]

theorem rawActualGeometricStabilizerImage :
    IsCompact (range M) :=
  literalBookGeometricStabilizerImage_compact normal bound rows q

variable {U J U' J' : Type} [Fintype U] [Fintype J] [Fintype U'] [Fintype J']
variable [Fintype K]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ)) (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)
variable (D : Module.Basis (U' ⊕ J') ℤ (K → ℤ)) (idx' : U' → F)
  (hi' : ∀ i, idx' i ∈ rows)
  (hr' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (ha' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hc' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "e" => literalBookGeometricNativeMarkDiffeomorph normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'
local notation "C₁" => literalBookGeometricOrbitMarkHomeo normal bound rows q B idx hi hr ha hc
local notation "C₂" => literalBookGeometricOrbitMarkHomeo normal bound rows q D idx' hi' hr' ha' hc'
local notation "G₁" => bookGeometricProductChartedSpace (J := J)
local notation "G₂" => bookGeometricProductChartedSpace (J := J')
local notation "I₁" => 𝓘(ℝ,J → ℝ)
local notation "I₂" => 𝓘(ℝ,J' → ℝ)

theorem rawSamePhysicalOrbitChangeMark (x : Qᴳ) :
    e (C₁ x) = C₂ x :=
  literalBookGeometricMarkTransition_on_orbit normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' x

theorem rawActualNativeTransitionMonomial (u : J → BookUnitPhase) (j' : J') :
    (e u j').val = ∏ j : J, (u j).val ^ (D.repr (B (Sum.inr j)) (Sum.inr j')) :=
  literalBookGeometricNativeMarkDiffeomorph_monomial normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' u j'

theorem rawActualNativeInverseMonomial (u : J' → BookUnitPhase) (j : J) :
    letI := G₁
    letI := G₂
    ((e).symm u j).val = ∏ j' : J', (u j').val ^ (B.repr (D (Sum.inr j')) (Sum.inr j)) :=
  literalBookGeometricNativeMarkDiffeomorph_inverse_monomial normal bound rows q
    B idx hi hr ha hc D idx' hi' hr' ha' hc' u j

theorem rawActualNativeTwoMarkSmooth :
    letI := G₁
    letI := G₂
    ContMDiff I₁ I₂ ∞ (e : (J → BookUnitPhase) → (J' → BookUnitPhase)) ∧
    ContMDiff I₂ I₁ ∞ ((e).symm : (J' → BookUnitPhase) → (J → BookUnitPhase)) := by
  letI := G₁
  letI := G₂
  exact ⟨(e).contMDiff,(e).symm.contMDiff⟩

#print axioms rawActualClockSignedInverse
#print axioms rawActualGeometricOrbitMonomial
#print axioms rawActualGeometricOrbitProjection
#print axioms rawActualGeometricStabilizerImage
#print axioms rawSamePhysicalOrbitChangeMark
#print axioms rawActualNativeTransitionMonomial
#print axioms rawActualNativeInverseMonomial
#print axioms rawActualNativeTwoMarkSmooth
