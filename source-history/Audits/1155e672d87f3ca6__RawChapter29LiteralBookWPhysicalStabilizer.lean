import CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.RawChapter29LiteralBookWPhysicalStabilizer
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres

variable {K I : Type} (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "B" => bookWPhysicalHalfspace normal bound rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "A" => literalBookMarkActiveLabel normal bound rows
local notation "G" => bookGeometricUnitProductHomeo

theorem raw_original_full_signed_monomial (a : D → BookUnitPhase) (k : K) :
    (G K (b ((G D).symm a)) k).val = ∏ i : D, (a i).val ^ (normal i.val k) :=
  bookWPhysicalPhaseNormal_geometric normal rows a k

variable [Fintype K]

theorem raw_original_span_from_compact_body (hP : IsCompact B) (hP₀ : (B).Nonempty) :
    Surjective β :=
  bookWPhysicalRealNormal_surjective_of_compact normal bound rows hP hP₀

theorem raw_original_author_radius_readout (hβ : Surjective β) (w : Z) (i : D) :
    μ hβ (πw w) (fun k => (normal i.val k : ℝ)) =
      bound i.val - Real.pi * Complex.normSq (w.val i) :=
  bookWPhysicalQuotientMoment_project_row normal bound rows hβ w i

omit [Fintype K] in
theorem raw_original_lift_independent_projection (hβ : Surjective β) (a : S) (w : Z) :
    res hβ (b a) (πw w) = πw (R a w) :=
  bookWPhysicalResidualRotation_project normal bound rows hβ a w

theorem raw_actual_geometric_stabilizer_from_book_P
    (hP : IsCompact B) (hP₀ : (B).Nonempty) (x : Q) (g : K → BookUnitPhase) :
    let hβ := bookWPhysicalRealNormal_surjective_of_compact normal bound rows hP hP₀
    letI : Fintype (A (μ hβ x)) := Fintype.ofFinite (A (μ hβ x))
    res hβ ((G K).symm g) x = x ↔
      ∃ a : A (μ hβ x) → BookUnitPhase, ∀ k : K, (g k).val =
        ∏ i : A (μ hβ x), (a i).val ^ (normal i.val.val k) :=
  bookWPhysicalResidualGeometricFix_monomial normal bound rows
    (bookWPhysicalRealNormal_surjective_of_compact normal bound rows hP hP₀) x g

theorem raw_full_stabilizer_is_actual_active_image (hβ : Surjective β) (x : Q) :
    bookWPhysicalResidualStabilizer normal bound rows hβ x =
      (literalBookActiveAddPhase normal bound rows (μ hβ x)).range :=
  bookWPhysicalResidualStabilizer_eq_active normal bound rows hβ x

theorem raw_original_attained_fiber_one_actual_residual_orbit (hβ : Surjective β) (x : Q) :
    (μ hβ) ⁻¹' ({μ hβ x} : Set ((K → ℝ) →L[ℝ] ℝ)) =
      range (fun t : T => res hβ t x) :=
  bookWPhysicalMoment_fiber_residual_orbit normal bound rows hβ x

theorem raw_original_attained_fiber_path_connected (hβ : Surjective β) (x : Q) :
    IsPathConnected ((μ hβ) ⁻¹' ({μ hβ x} : Set ((K → ℝ) →L[ℝ] ℝ))) :=
  bookWPhysicalMoment_fiber_isPathConnected normal bound rows hβ x

#print axioms raw_original_full_signed_monomial
#print axioms raw_original_span_from_compact_body
#print axioms raw_original_author_radius_readout
#print axioms raw_original_lift_independent_projection
#print axioms raw_actual_geometric_stabilizer_from_book_P
#print axioms raw_full_stabilizer_is_actual_active_image
#print axioms raw_original_attained_fiber_one_actual_residual_orbit
#print axioms raw_original_attained_fiber_path_connected
end CannasHarness.RawChapter29LiteralBookWPhysicalStabilizer
