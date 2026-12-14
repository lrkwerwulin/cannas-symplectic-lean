import CannasHarness.Chapter29LiteralBookWPhysicalActiveProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2350000
noncomputable section

open Set Function Topology
namespace CannasHarness.RawChapter29LiteralBookWPhysicalSupportStratum
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalJointPhase
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalMovingPhaseReadout
open CannasHarness.Chapter29LiteralBookWPhysicalActiveProduct

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "σ" => bookWPhysicalPositiveLevel normal bound rows
local notation "Yₐ" => BookWPhysicalActiveStratum normal bound rows
local notation "Pₐ" => BookWPhysicalActiveRegion normal bound rows
local notation "Zₐ" => BookWPhysicalActiveRepresentatives normal bound rows
local notation "Hₐ" => bookWPhysicalRegionPhaseGroup normal rows
local notation "T" => (K → BookAddCircle)
local notation "Φ" => bookWPhysicalActiveProductHomeo normal bound rows
local notation "pₐ" => bookWPhysicalActiveStratumMoment normal bound rows
local notation "πₐ" => bookWPhysicalActiveProject normal bound rows
local notation "k" => bookWPhysicalMovingPhase normal bound rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "m" => (fun A : Set D => QuotientAddGroup.mk' (Hₐ A))

theorem raw_actual_joint_residual_phase (hβ : Surjective β) :
    Continuous (fun t : T × Q => res hβ t.1 t.2) :=
  bookWPhysicalResidual_joint_continuous normal bound rows hβ

theorem raw_actual_moving_positive_moment (hβ : Surjective β) (q : P) :
    μ hβ (πw (σ q)) = q.val :=
  bookWPhysicalPositiveLevel_moment normal bound rows hβ q

theorem raw_actual_constant_support_stabilizer (hβ : Surjective β) (A : Set D) (x : Yₐ hβ A) :
    bookWPhysicalResidualStabilizer normal bound rows hβ x.val = Hₐ A :=
  bookWPhysicalActivePoint_stabilizer normal bound rows hβ A x

theorem raw_exact_stratum_projection_open (hβ : Surjective β) (A : Set D) :
    IsOpenQuotientMap (πₐ hβ A) :=
  bookWPhysicalActiveProject_isOpenQuotientMap normal bound rows hβ A

theorem raw_actual_moving_unit_coordinate (hβ : Surjective β) (A : Set D) (w : Zₐ hβ A)
    (i : D) (hi : i ∉ A) :
    (literalBookAddCircleGeometricHomeo (k hβ A w i)).val =
      w.val.val i / (‖w.val.val i‖ : ℂ) :=
  bookWPhysicalMovingPhase_inactive normal bound rows hβ A w i hi

theorem raw_actual_support_product_canonical_readout (hβ : Surjective β) (A : Set D) (w : Zₐ hβ A) :
    (Φ hβ A).symm (πₐ hβ A w) = (pₐ hβ A (πₐ hβ A w),(m A) (b (k hβ A w))) :=
  bookWPhysicalActiveProductHomeo_inverse_project normal bound rows hβ A w

theorem raw_actual_support_product_orbit (hβ : Surjective β) (A : Set D) (q : Pₐ A) (t : T) :
    (Φ hβ A (q,(m A) t)).val = res hβ t (πw (σ q.val)) :=
  bookWPhysicalActiveProductHomeo_apply normal bound rows hβ A q t

theorem raw_actual_distinct_moments_same_phase (hβ : Surjective β) (A : Set D)
    (q q' : Pₐ A) (hq : q ≠ q') (t : T ⧸ Hₐ A) : Φ hβ A (q,t) ≠ Φ hβ A (q',t) := by
  intro h
  have he := congrArg (pₐ hβ A) h
  exact hq ((bookWPhysicalActiveProductHomeo_moment normal bound rows hβ A (q,t)).symm.trans
    (he.trans (bookWPhysicalActiveProductHomeo_moment normal bound rows hβ A (q',t))))

theorem raw_actual_compact_body_whole_support_product (hP : IsCompact P) (hn : (P).Nonempty) (A : Set D) :
    let hβ := bookWPhysicalRealNormal_surjective_of_compact normal bound rows hP hn
    Nonempty ((Pₐ A × (T ⧸ Hₐ A)) ≃ₜ Yₐ hβ A) :=
  ⟨Φ (bookWPhysicalRealNormal_surjective_of_compact normal bound rows hP hn) A⟩

#print axioms raw_actual_joint_residual_phase
#print axioms raw_actual_moving_positive_moment
#print axioms raw_actual_constant_support_stabilizer
#print axioms raw_exact_stratum_projection_open
#print axioms raw_actual_moving_unit_coordinate
#print axioms raw_actual_support_product_canonical_readout
#print axioms raw_actual_support_product_orbit
#print axioms raw_actual_distinct_moments_same_phase
#print axioms raw_actual_compact_body_whole_support_product
end CannasHarness.RawChapter29LiteralBookWPhysicalSupportStratum
