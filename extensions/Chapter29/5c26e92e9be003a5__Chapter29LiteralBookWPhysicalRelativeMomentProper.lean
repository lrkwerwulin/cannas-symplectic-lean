import CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
import CannasHarness.Chapter29LiteralBookWPhysicalSegmentHausdorff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentProper
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalJointPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentHausdorff
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "σ" => bookWPhysicalPositiveLevel normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "s" => bookWPhysicalTranslatedMomentSection normal bound rows

def bookWPhysicalRelativePhaseMap (hβ : Surjective β) (z : P × T) : Q := s hβ z.2 z.1

local notation "f" => bookWPhysicalRelativePhaseMap normal bound rows

theorem bookWPhysicalRelativePhaseMap_continuous (hβ : Surjective β) : Continuous (f hβ) := by
  have hp : Continuous (fun q : P => πw (σ q)) :=
    (bookWPhysicalProject_continuous normal bound rows).comp
      (bookWPhysicalPositiveLevel_continuous normal bound rows)
  exact (bookWPhysicalResidual_joint_continuous normal bound rows hβ).comp
    (continuous_snd.prodMk (hp.comp continuous_fst))

theorem bookWPhysicalRelativePhaseMap_surjective (hβ : Surjective β) : Surjective (f hβ) := by
  intro x
  obtain ⟨a,ha⟩ := bookWPhysicalTranslatedMomentSection_through normal bound rows hβ x
  exact ⟨(p hβ x,a),ha⟩

theorem bookWPhysicalRelativePhaseMap_moment (hβ : Surjective β) (z : P × T) : p hβ (f hβ z) = z.1 :=
  bookWPhysicalTranslatedMomentSection_rightInverse normal bound rows hβ z.2 z.1

/-- The original moment is proper with compact phase fibres
even if the actual half-space body is unbounded. -/
theorem bookWPhysicalRelativeMoment_isProperMap (hβ : Surjective β) : IsProperMap (p hβ) := by
  letI : CompactSpace BookAddCircle := bookWPhysicalPhase_compact
  have hcomp : p hβ ∘ f hβ = (Prod.fst : P × T → P) :=
    funext (bookWPhysicalRelativePhaseMap_moment normal bound rows hβ)
  exact isProperMap_of_comp_of_surj
    (bookWPhysicalRelativePhaseMap_continuous normal bound rows hβ)
    (bookWPhysicalRelativeMoment_continuous normal bound rows hβ)
    (hcomp.symm ▸ isProperMap_fst_of_compactSpace)
    (bookWPhysicalRelativePhaseMap_surjective normal bound rows hβ)

/-- The actual moving positive-phase map is closed and proper
itself; no compactness of the base or discrete mark is needed. -/
theorem bookWPhysicalRelativePhaseMap_isProperMap (hβ : Surjective β) : IsProperMap (f hβ) := by
  letI : CompactSpace BookAddCircle := bookWPhysicalPhase_compact
  letI := bookWPhysicalQuotient_t2 normal bound rows
  have hcomp : p hβ ∘ f hβ = (Prod.fst : P × T → P) :=
    funext (bookWPhysicalRelativePhaseMap_moment normal bound rows hβ)
  exact isProperMap_of_comp_of_t2
    (bookWPhysicalRelativePhaseMap_continuous normal bound rows hβ)
    (bookWPhysicalRelativeMoment_continuous normal bound rows hβ)
    (hcomp.symm ▸ isProperMap_fst_of_compactSpace)

theorem bookWPhysicalRelativeMoment_isCompact_preimage (hβ : Surjective β) (C : Set P)
    (hC : IsCompact C) : IsCompact (p hβ ⁻¹' C) :=
  (bookWPhysicalRelativeMoment_isProperMap normal bound rows hβ).isCompact_preimage hC

theorem bookWPhysicalRelativeMoment_image_closure (hβ : Surjective β) (U : Set Q) :
    closure (p hβ '' U) = p hβ '' closure U :=
  (bookWPhysicalRelativeMoment_isProperMap normal bound rows hβ).isClosedMap.closure_image_eq_of_continuous
    (bookWPhysicalRelativeMoment_continuous normal bound rows hβ) U

#print axioms bookWPhysicalRelativePhaseMap_continuous
#print axioms bookWPhysicalRelativePhaseMap_surjective
#print axioms bookWPhysicalRelativePhaseMap_moment
#print axioms bookWPhysicalRelativeMoment_isProperMap
#print axioms bookWPhysicalRelativePhaseMap_isProperMap
#print axioms bookWPhysicalRelativeMoment_isCompact_preimage
#print axioms bookWPhysicalRelativeMoment_image_closure
end CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentProper
