import CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function Topology
open scoped unitInterval BigOperators
namespace CannasHarness.Chapter29LiteralBookPhysicalPhaseDiskLift
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh

private theorem phase_ne_zero (u : BookUnitPhase) : u.val ≠ 0 := by
  intro h
  simpa [h] using bookPhase_norm u

/-- This is the actual ratio of the two complex unit phases. -/
def bookPhaseDiskRelative (u v : BookUnitPhase) : BookUnitPhase :=
  bookPhasePoint (u.val / v.val) (by rw [norm_div,bookPhase_norm,bookPhase_norm,div_one])

theorem bookPhaseDiskRelative_val (u v : BookUnitPhase) :
    (bookPhaseDiskRelative u v).val = u.val / v.val := rfl

theorem bookPhaseDiskRelative_ne_cut (u v : BookUnitPhase) (h : dist u.val v.val < 1) :
    (bookPhaseDiskRelative u v).val ≠ -1 := by
  rw [bookPhaseDiskRelative_val]
  intro he
  have huv : u.val = -v.val := by
    have hh := (div_eq_iff (phase_ne_zero v)).mp he
    simpa using hh
  rw [dist_eq_norm,huv,show -v.val - v.val = (-(2 : ℂ))*v.val by ring,
    norm_mul,norm_neg,bookPhase_norm,mul_one] at h
  rw [Complex.norm_two] at h
  norm_num at h

theorem bookPhaseDiskRelative_continuous {X : Type*} [TopologicalSpace X]
    (u v : X → BookUnitPhase) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => bookPhaseDiskRelative (u x) (v x)) := by
  have hc : Continuous (fun x => (u x).val / (v x).val) :=
    (continuous_subtype_val.comp hu).div (continuous_subtype_val.comp hv) (fun x => phase_ne_zero (v x))
  exact hc.subtype_mk _

def bookPhaseDiskSample (f : BookClosedComplexDisk → BookUnitPhase) (n k : ℕ)
    (x : BookClosedComplexDisk) : BookUnitPhase :=
  f (bookClosedComplexDiskRadial (x, bookPhaseDiskMesh n k))

theorem bookPhaseDiskSample_continuous (f : BookClosedComplexDisk → BookUnitPhase) (hf : Continuous f)
    (n k : ℕ) : Continuous (bookPhaseDiskSample f n k) :=
  hf.comp (bookClosedComplexDiskRadial_continuous.comp (continuous_id.prodMk continuous_const))

def bookPhaseDiskIncrement (f : BookClosedComplexDisk → BookUnitPhase) (n k : ℕ)
    (x : BookClosedComplexDisk) : ℝ :=
  phaseClockReadout (bookPhaseDiskRelative (bookPhaseDiskSample f n (k+1) x) (bookPhaseDiskSample f n k x))

theorem bookPhaseDiskIncrement_continuous (f : BookClosedComplexDisk → BookUnitPhase) (hf : Continuous f)
    {n k : ℕ} (hstep : ∀ x : BookClosedComplexDisk,
      dist (bookPhaseDiskSample f n (k+1) x).val (bookPhaseDiskSample f n k x).val < 1) :
    Continuous (bookPhaseDiskIncrement f n k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let g := fun y : BookClosedComplexDisk =>
    bookPhaseDiskRelative (bookPhaseDiskSample f n (k+1) y) (bookPhaseDiskSample f n k y)
  have hg : Continuous g := bookPhaseDiskRelative_continuous _ _
    (bookPhaseDiskSample_continuous f hf n (k+1)) (bookPhaseDiskSample_continuous f hf n k)
  change ContinuousAt (phaseClockReadout ∘ g) x
  exact (phaseClockReadout_continuousAt (g x) (bookPhaseDiskRelative_ne_cut _ _ (hstep x))).comp hg.continuousAt

def bookPhaseDiskMeshLift (f : BookClosedComplexDisk → BookUnitPhase) (n m : ℕ) (t₀ : ℝ)
    (x : BookClosedComplexDisk) : ℝ :=
  t₀ + ∑ k ∈ Finset.range m, bookPhaseDiskIncrement f n k x

theorem bookPhaseDiskMeshLift_projects (f : BookClosedComplexDisk → BookUnitPhase) (n m : ℕ) (t₀ : ℝ)
    (ht₀ : bookSpherePeriodPhase t₀ = f bookClosedComplexDiskCenter) (x : BookClosedComplexDisk) :
    bookSpherePeriodPhase (bookPhaseDiskMeshLift f n m t₀ x) = bookPhaseDiskSample f n m x := by
  apply Subtype.ext
  change P (bookPhaseDiskMeshLift f n m t₀ x) = (bookPhaseDiskSample f n m x).val
  induction m with
  | zero =>
    rw [bookPhaseDiskMeshLift, Finset.sum_range_zero,add_zero,bookPhaseDiskSample,
      bookPhaseDiskMesh_zero,bookClosedComplexDiskRadial_zero]
    exact congrArg Subtype.val ht₀
  | succ m hm =>
    have hsum : bookPhaseDiskMeshLift f n (m+1) t₀ x =
      bookPhaseDiskMeshLift f n m t₀ x + bookPhaseDiskIncrement f n m x := by
      simp only [bookPhaseDiskMeshLift,Finset.sum_range_succ,add_assoc]
    rw [hsum,phaseClock_add,hm,bookPhaseDiskIncrement,phaseClockReadout_exact,bookPhaseDiskRelative_val]
    rw [mul_comm,div_mul_cancel₀ _ (phase_ne_zero (bookPhaseDiskSample f n m x))]

/-- A continuous map of the actual closed disk into the physical unit
phase has a continuous real period-one lift, with any prescribed
initial branch over the disk center, independent of any winding construction. -/
theorem bookPhysicalPhaseDisk_exists_continuous_realLift (f : BookClosedComplexDisk → BookUnitPhase)
    (hf : Continuous f) (t₀ : ℝ) (ht₀ : bookSpherePeriodPhase t₀ = f bookClosedComplexDiskCenter) :
    ∃ l : BookClosedComplexDisk → ℝ, Continuous l ∧ l bookClosedComplexDiskCenter = t₀ ∧
      ∀ x, bookSpherePeriodPhase (l x) = f x := by
  obtain ⟨n, hn⟩ := bookPhaseDisk_exists_uniform_mesh f hf
  refine ⟨bookPhaseDiskMeshLift f n (n+1) t₀, ?_, ?_, ?_⟩
  · apply continuous_const.add
    exact continuous_finsetSum (Finset.range (n+1))
      (fun k hk => bookPhaseDiskIncrement_continuous f hf (hn k (Finset.mem_range.mp hk)))
  · have hs (k : ℕ) :
        bookPhaseDiskSample f n k bookClosedComplexDiskCenter = f bookClosedComplexDiskCenter := by
      apply congrArg f
      apply Subtype.ext
      change (bookPhaseDiskMesh n k).val • (0 : ℂ) = 0
      exact smul_zero _
    have hrel : bookPhaseDiskRelative (f bookClosedComplexDiskCenter) (f bookClosedComplexDiskCenter) =
        bookSpherePeriodPhase 0 := by
      apply Subtype.ext
      rw [bookPhaseDiskRelative_val,div_self (phase_ne_zero _)]
      exact (bookSpherePoleCharacter_zero false).symm
    have hread : phaseClockReadout (bookSpherePeriodPhase 0) = 0 :=
      phaseClockReadout_inverse 0 (by constructor <;> norm_num)
    simp only [bookPhaseDiskMeshLift,bookPhaseDiskIncrement,hs,hrel,hread,Finset.sum_const_zero,add_zero]
  · intro x
    rw [bookPhaseDiskMeshLift_projects f n (n+1) t₀ ht₀ x,bookPhaseDiskSample,bookPhaseDiskMesh_last,
      bookClosedComplexDiskRadial_one]

theorem bookPhysicalPhaseDisk_has_continuous_realLift (f : BookClosedComplexDisk → BookUnitPhase)
    (hf : Continuous f) :
    ∃ l : BookClosedComplexDisk → ℝ, Continuous l ∧ ∀ x, bookSpherePeriodPhase (l x) = f x := by
  obtain ⟨t₀,ht₀⟩ := phaseClock_surjective (f bookClosedComplexDiskCenter)
  obtain ⟨l,hl,_,he⟩ := bookPhysicalPhaseDisk_exists_continuous_realLift f hf t₀ ht₀
  exact ⟨l,hl,he⟩

#print axioms bookPhaseDiskRelative_val
#print axioms bookPhaseDiskRelative_ne_cut
#print axioms bookPhaseDiskRelative_continuous
#print axioms bookPhaseDiskIncrement_continuous
#print axioms bookPhaseDiskMeshLift_projects
#print axioms bookPhysicalPhaseDisk_exists_continuous_realLift
#print axioms bookPhysicalPhaseDisk_has_continuous_realLift
end CannasHarness.Chapter29LiteralBookPhysicalPhaseDiskLift
