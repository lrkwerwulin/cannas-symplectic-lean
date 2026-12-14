import CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
import CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalJointPhase
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows

/-- Joint continuity of the actual full phase and original w point,
including arbitrary moving zero coordinates. -/
theorem bookWPhysicalLevelRotation_joint_continuous :
    Continuous (fun z : S × Z => R z.1 z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : S × Z => bookWPhysicalRotation rows z.1 z.2.val)
  apply continuous_pi
  intro i
  exact ((continuous_subtype_val.comp literalBookAddCircleGeometricHomeo.continuous).comp
    ((continuous_apply i).comp continuous_fst)).mul
      (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd)

variable [Fintype K]

/-- Joint continuity on the same original residual quotient. The
proof uses true open quotient maps, not a continuity assumption on
a chosen set-theoretic phase lift. -/
theorem bookWPhysicalResidual_joint_continuous (hβ : Surjective β) :
    Continuous (fun z : T × Q => res hβ z.1 z.2) := by
  let s := bookWPhysicalNormalRightInverse normal rows hβ
  have hp := (literalBookStockPeriod_isOpenQuotientMap K).prodMap
    (bookWPhysicalProject_isOpenQuotientMap normal bound rows)
  apply hp.isQuotientMap.continuous_iff.mpr
  have hh (u : K → ℝ) : b (literalBookStockPeriod D (s u)) = literalBookStockPeriod K u := by
    rw [bookWPhysicalPhaseNormal_period,bookWPhysicalNormalRightInverse_apply]
  have he : (fun z : (K → ℝ) × Z => res hβ (literalBookStockPeriod K z.1) (πw z.2)) =
      fun z => πw (R (literalBookStockPeriod D (s z.1)) z.2) := by
    funext z
    rw [← hh,bookWPhysicalResidualRotation_project]
  change Continuous (fun z : (K → ℝ) × Z => res hβ (literalBookStockPeriod K z.1) (πw z.2))
  rw [he]
  have hi : Continuous (fun z : (K → ℝ) × Z => (literalBookStockPeriod D (s z.1),z.2)) :=
    (((literalBookStockPeriod_isOpenQuotientMap D).continuous.comp
      s.toContinuousLinearMap.continuous).comp continuous_fst).prodMk continuous_snd
  exact (bookWPhysicalProject_continuous normal bound rows).comp
    ((bookWPhysicalLevelRotation_joint_continuous normal bound rows).comp hi)

#print axioms bookWPhysicalLevelRotation_joint_continuous
#print axioms bookWPhysicalResidual_joint_continuous
end CannasHarness.Chapter29LiteralBookWPhysicalJointPhase
