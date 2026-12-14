import CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
import CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Topology
namespace CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualBookPrimitiveOpenConePeriod
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive

variable {n : ℕ} {M : Type*}
local notation "Z" => (Fin n → ℤ)
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "ιℤ" => actualBookIntegralLieEmbedding n

/-- Evaluation of the same physical vector moment in the given
period-one lattice direction. There is no extra scale factor. -/
def actualBookScalarMomentAlong (μ : M → V) (z : Z) (q : M) : ℝ := μ q (ιℤ z)

private theorem strictVertexLieDirections_positive_smul (Q : Set V) (v : V)
    (s : ℝ) (hs : 0 < s) (X : D) (hX : X ∈ actualStrictVertexLieDirections Q v) :
    s • X ∈ actualStrictVertexLieDirections Q v := by
  intro q hq hne
  simpa only [map_smul,smul_eq_mul] using mul_lt_mul_of_pos_left (hX q hq hne) hs

theorem actualBookStrictDirection_literal_minimum_fiber (μ : M → V) (p : M) (z : Z)
    (hz : ιℤ z ∈ actualStrictVertexLieDirections (range μ) (μ p)) :
    IsMinOn (actualBookScalarMomentAlong μ z) univ p ∧
      (actualBookScalarMomentAlong μ z ⁻¹' {actualBookScalarMomentAlong μ z p}) =
        μ ⁻¹' {μ p} ∧
      {q | ∀ x : M, actualBookScalarMomentAlong μ z q ≤ actualBookScalarMomentAlong μ z x} =
        μ ⁻¹' {μ p} := by
  have hMin : ∀ q : M, actualBookScalarMomentAlong μ z p ≤ actualBookScalarMomentAlong μ z q := by
    intro q
    by_cases h : μ q = μ p
    · change μ p (ιℤ z) ≤ μ q (ιℤ z)
      rw [h]
    · exact (hz (μ q) (mem_range_self q) h).le
  have hFib : (actualBookScalarMomentAlong μ z ⁻¹' {actualBookScalarMomentAlong μ z p}) =
      μ ⁻¹' {μ p} := by
    ext q
    change actualBookScalarMomentAlong μ z q = actualBookScalarMomentAlong μ z p ↔ μ q = μ p
    refine ⟨fun h ↦ ?_,fun h ↦ congrArg (fun a : V ↦ a (ιℤ z)) h⟩
    by_contra hne
    exact (hz (μ q) (mem_range_self q) hne).ne h.symm
  refine ⟨fun q _ ↦ hMin q,hFib,?_⟩
  ext q
  change (∀ x : M, actualBookScalarMomentAlong μ z q ≤ actualBookScalarMomentAlong μ z x) ↔
    q ∈ μ ⁻¹' {μ p}
  rw [← hFib]
  change (∀ x : M, actualBookScalarMomentAlong μ z q ≤ actualBookScalarMomentAlong μ z x) ↔
    actualBookScalarMomentAlong μ z q = actualBookScalarMomentAlong μ z p
  exact ⟨fun h ↦ le_antisymm (h p) (hMin q),fun h x ↦ h.le.trans (hMin x)⟩

/-- An attained true vertex of the actual finite native moment range
admits a closed, primitive, original period-one exposing circle. Its
scalar moment minimum fibre is literally the vector-moment fibre,
whether or not that fibre is connected. -/
theorem actualBookFiniteVertex_primitive_exposing_circle_same_minimum_fiber
    (hn : 0 < n) (μ : M → V) (p : M)
    (hp : μ p ∈ originalRangeExtremePoints (range μ))
    (A : Set V) (hA : A.Finite) (hP : range μ = convexHull ℝ A) :
    ∃ z c : Z, ιℤ z ∈ actualStrictVertexLieDirections (range μ) (μ p) ∧ c ⬝ᵥ z = 1 ∧
      z ≠ 0 ∧ (∀ (m : ℤ) (u : Z), m • u = z → IsUnit m) ∧
      IsClosedEmbedding (actualBookUnitCircleAlong z) ∧
      (∀ t : ℝ, actualBookUnitTimeParameter n (t • ιℤ z) = 1 ↔ ∃ k : ℤ, (k : ℝ) = t) ∧
      IsMinOn (actualBookScalarMomentAlong μ z) univ p ∧
      (actualBookScalarMomentAlong μ z ⁻¹' {actualBookScalarMomentAlong μ z p}) = μ ⁻¹' {μ p} ∧
      {q | ∀ x : M, actualBookScalarMomentAlong μ z q ≤ actualBookScalarMomentAlong μ z x} =
        μ ⁻¹' {μ p} := by
  obtain ⟨ho,hne⟩ := actualFiniteVertexStrictLieDirections_open_nonempty (range μ) (μ p) hp A hA hP
  obtain ⟨z,c,hz,hc,h0,hprim,hperiod⟩ :=
    actualBookPrimitiveDirection_in_open_positive_cone hn _ ho hne
      (strictVertexLieDirections_positive_smul (range μ) (μ p))
  obtain ⟨hMin,hFib,hAll⟩ := actualBookStrictDirection_literal_minimum_fiber μ p z hz
  exact ⟨z,c,hz,hc,h0,hprim,actualBookUnitCircleAlong_isClosedEmbedding z c hc,
    hperiod,hMin,hFib,hAll⟩

#print axioms actualBookStrictDirection_literal_minimum_fiber
#print axioms actualBookFiniteVertex_primitive_exposing_circle_same_minimum_fiber
end CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
