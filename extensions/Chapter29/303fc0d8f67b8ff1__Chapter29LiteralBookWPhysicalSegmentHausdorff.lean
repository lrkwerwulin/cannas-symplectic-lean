import CannasHarness.Chapter29LiteralBookWPhysicalJointPhase
import CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalSegmentHausdorff
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout
open CannasHarness.Chapter29LiteralBookWPhysicalJointPhase

theorem bookWPhysicalPhase_compact : CompactSpace BookAddCircle := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  infer_instance

theorem bookWPhysicalPhase_t2 : T2Space BookAddCircle :=
  literalBookAddCircleGeometricHomeo.isEmbedding.t2Space

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "N" => (b).ker
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows

/-- Compactness of the literal normal kernel; no smooth structure
or regularity of the original level is required. -/
theorem bookWPhysicalNormalPhaseKernel_compact : CompactSpace N := by
  letI := bookWPhysicalPhase_compact
  letI := bookWPhysicalPhase_t2
  have hc : IsClosed ((N : AddSubgroup S) : Set S) :=
    isClosed_singleton.preimage (bookWPhysicalPhaseNormal_continuous normal rows)
  exact isCompact_iff_compactSpace.mp hc.isCompact

/-- Actual orbit equality is closed for the original inherited
quotient, because its literal normal kernel is compact. -/
theorem bookWPhysicalOrbitEquality_isClosed :
    IsClosed {z : Z × Z | πw z.1 = πw z.2} := by
  letI := bookWPhysicalNormalPhaseKernel_compact normal rows
  let C : Set (N × (Z × Z)) := {z | R z.1.val z.2.2 = z.2.1}
  have hC : IsClosed C := by
    apply isClosed_eq
    · exact (bookWPhysicalLevelRotation_joint_continuous normal bound rows).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    · exact continuous_fst.comp continuous_snd
  have he : {z : Z × Z | πw z.1 = πw z.2} = Prod.snd '' C := by
    ext z
    constructor
    · intro h
      obtain ⟨a,ha,hz⟩ := (bookWPhysicalProject_eq_iff normal bound rows z.1 z.2).mp h
      exact ⟨(⟨a,ha⟩,z),hz,rfl⟩
    · rintro ⟨⟨a,u⟩,hu,rfl⟩
      exact (bookWPhysicalProject_eq_iff normal bound rows u.1 u.2).mpr ⟨a.val,a.property,hu⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace C hC

theorem bookWPhysicalQuotient_t2 : T2Space Q :=
  (t2Space_iff_of_isOpenQuotientMap (bookWPhysicalProject_isOpenQuotientMap normal bound rows)).mpr
    (bookWPhysicalOrbitEquality_isClosed normal bound rows)

#print axioms bookWPhysicalPhase_compact
#print axioms bookWPhysicalPhase_t2
#print axioms bookWPhysicalNormalPhaseKernel_compact
#print axioms bookWPhysicalOrbitEquality_isClosed
#print axioms bookWPhysicalQuotient_t2
end CannasHarness.Chapter29LiteralBookWPhysicalSegmentHausdorff
