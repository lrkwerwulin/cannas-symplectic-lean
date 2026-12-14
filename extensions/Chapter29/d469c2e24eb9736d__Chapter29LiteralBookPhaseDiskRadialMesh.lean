import CannasHarness.Chapter29LiteralBookSpherePhaseClock
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology
open scoped unitInterval
namespace CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh
open CannasHarness.Chapter29LiteralBookCylinderSphere

abbrev BookClosedComplexDisk : Type := Metric.closedBall (0 : ℂ) 1

def bookClosedComplexDiskCenter : BookClosedComplexDisk :=
  ⟨0, by simp [Metric.mem_closedBall]⟩

/-- Contraction of the literal compact disk by real time in [0,1]. -/
def bookClosedComplexDiskRadial (q : BookClosedComplexDisk × I) : BookClosedComplexDisk :=
  ⟨q.2.val • q.1.val, by
    have hx : ‖q.1.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using q.1.property
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg q.2.property.1]
    calc q.2.val * ‖q.1.val‖ ≤ q.2.val * 1 := mul_le_mul_of_nonneg_left hx q.2.property.1
      _ ≤ 1 := by simpa only [mul_one] using q.2.property.2⟩

theorem bookClosedComplexDiskRadial_continuous : Continuous bookClosedComplexDiskRadial := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)

theorem bookClosedComplexDiskRadial_zero (x : BookClosedComplexDisk) :
    bookClosedComplexDiskRadial (x,0) = bookClosedComplexDiskCenter := by
  apply Subtype.ext
  exact zero_smul ℝ x.val

theorem bookClosedComplexDiskRadial_one (x : BookClosedComplexDisk) :
    bookClosedComplexDiskRadial (x,1) = x := by
  apply Subtype.ext
  exact one_smul ℝ x.val

def bookPhaseDiskMesh (n k : ℕ) : I :=
  ⟨(↑(min k (n+1)) : ℝ) / ((n : ℝ)+1), by
    refine ⟨div_nonneg (by positivity) (by positivity),?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    rw [one_mul, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    exact_mod_cast Nat.min_le_right k (n+1)⟩

theorem bookPhaseDiskMesh_val {n k : ℕ} (hk : k ≤ n+1) :
    (bookPhaseDiskMesh n k).val = (k : ℝ) / ((n : ℝ)+1) := by
  change (↑(min k (n+1)) : ℝ) / ((n : ℝ)+1) = _
  rw [min_eq_left hk]

theorem bookPhaseDiskMesh_zero (n : ℕ) : bookPhaseDiskMesh n 0 = 0 := by
  apply Subtype.ext
  change (bookPhaseDiskMesh n 0).val = (0 : ℝ)
  rw [bookPhaseDiskMesh_val (Nat.zero_le (n+1)),Nat.cast_zero,zero_div]

theorem bookPhaseDiskMesh_last (n : ℕ) : bookPhaseDiskMesh n (n+1) = 1 := by
  apply Subtype.ext
  rw [bookPhaseDiskMesh_val le_rfl, Nat.cast_add, Nat.cast_one]
  exact div_self (by positivity)

theorem bookPhaseDiskMesh_adjacent_distance {n k : ℕ} (hk : k < n+1) :
    dist (bookPhaseDiskMesh n (k+1)) (bookPhaseDiskMesh n k) = 1 / ((n : ℝ)+1) := by
  change dist (bookPhaseDiskMesh n (k+1)).val (bookPhaseDiskMesh n k).val = _
  rw [Real.dist_eq,bookPhaseDiskMesh_val (Nat.succ_le_of_lt hk),bookPhaseDiskMesh_val (Nat.le_of_lt hk),
    Nat.cast_succ,← sub_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]

/-- There is one time subdivision, independent of the disk point, so
all consecutive forward/backward physical phase values are close. -/
theorem bookPhaseDisk_exists_uniform_mesh (f : BookClosedComplexDisk → BookUnitPhase) (hf : Continuous f) :
    ∃ n : ℕ, ∀ (k : ℕ), k < n+1 → ∀ x : BookClosedComplexDisk,
      dist (f (bookClosedComplexDiskRadial (x,bookPhaseDiskMesh n (k+1)))).val
        (f (bookClosedComplexDiskRadial (x,bookPhaseDiskMesh n k))).val < 1 := by
  letI : CompactSpace BookClosedComplexDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let F : BookClosedComplexDisk × I → ℂ := fun q => (f (bookClosedComplexDiskRadial q)).val
  have hF : Continuous F :=
    continuous_subtype_val.comp (hf.comp bookClosedComplexDiskRadial_continuous)
  have hUf : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuous_iff.mp hUf 1 (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n,?_⟩
  intro k hk x
  apply hsmall (a := (x, bookPhaseDiskMesh n (k+1))) (b := (x, bookPhaseDiskMesh n k))
  rw [dist_prod_same_left, bookPhaseDiskMesh_adjacent_distance hk]
  exact hn

#print axioms bookClosedComplexDiskRadial_continuous
#print axioms bookClosedComplexDiskRadial_zero
#print axioms bookClosedComplexDiskRadial_one
#print axioms bookPhaseDiskMesh_adjacent_distance
#print axioms bookPhaseDisk_exists_uniform_mesh
end CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh
