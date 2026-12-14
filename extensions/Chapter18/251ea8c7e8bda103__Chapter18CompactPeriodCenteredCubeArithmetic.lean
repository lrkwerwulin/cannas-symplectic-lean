import CannasHarness.Chapter18ActualDiscretePeriodIntegralLift
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Centered half-unit representatives of arbitrary real coordinates.
An actual additive subgroup containing a full frame's integer
generators has no extra periods as soon as its normalized central
cube contains no nonzero period representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
noncomputable section
open Set Function Topology Filter
open scoped BigOperators
namespace CannasHarness.Smooth.Ch18NativePeriodLattice

variable {k : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def standardPeriodCoordinateVector (i : Fin k) : RealPeriodBlock k := Pi.single i 1

def periodFrameCLM (a : Fin k → V) : RealPeriodBlock k →L[ℝ] V :=
  ∑ i : Fin k, (ContinuousLinearMap.proj (R := ℝ) i : RealPeriodBlock k →L[ℝ] ℝ).smulRight (a i)

theorem periodFrameCLM_apply (a : Fin k → V) (x : RealPeriodBlock k) :
    periodFrameCLM a x = ∑ i : Fin k, x i • a i := by
  simp [periodFrameCLM]

theorem sum_standardCoordinateVectors (x : RealPeriodBlock k) :
    ∑ i : Fin k, x i • standardPeriodCoordinateVector i = x := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,standardPeriodCoordinateVector]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi h
    simp only [Pi.single_eq_of_ne (Ne.symm h),mul_zero]
  · simp

theorem periodFrameCLM_of_linear (L : RealPeriodBlock k →ₗ[ℝ] V) (x : RealPeriodBlock k) :
    periodFrameCLM (fun i => L (standardPeriodCoordinateVector i)) x = L x := by
  rw [periodFrameCLM_apply]
  calc
    (∑ i, x i • L (standardPeriodCoordinateVector i)) =
        L (∑ i, x i • standardPeriodCoordinateVector i) := by simp [map_sum,map_smul]
    _ = L x := congrArg L (sum_standardCoordinateVectors x)

theorem periodFrameCLM_continuousOn {B : Type} [TopologicalSpace B]
    (a : B → Fin k → V) {S : Set B} (ha : ∀ i, ContinuousOn (fun b => a b i) S) :
    ContinuousOn (fun b => periodFrameCLM (a b)) S := by
  unfold periodFrameCLM
  apply continuousOn_finsetSum _
  intro i _
  let L := ContinuousLinearMap.smulRightL ℝ (RealPeriodBlock k) V
    (ContinuousLinearMap.proj (R := ℝ) i)
  exact L.continuous.comp_continuousOn (ha i)

theorem periodFrameCLM_integer_mem (Γ : AddSubgroup V) (a : Fin k → V) (ha : ∀ i, a i∈Γ)
    (z : IntPeriodBlock k) : periodFrameCLM a (castBlock z) ∈ Γ := by
  rw [periodFrameCLM_apply]
  simp only [castBlock,Int.cast_smul_eq_zsmul ℝ]
  exact Γ.sum_mem (fun i _ => Γ.zsmul_mem (ha i) (z i))

def centeredPeriodCube (k : ℕ) : Set (RealPeriodBlock k) :=
  Metric.closedBall 0 (1/2)

theorem centeredPeriodCube_compact (k : ℕ) : IsCompact (centeredPeriodCube k) :=
  isCompact_closedBall _ _

def centeredPeriodRound (x : RealPeriodBlock k) : IntPeriodBlock k :=
  fun i => ⌊x i + 1/2⌋

theorem centeredPeriod_residue_mem (x : RealPeriodBlock k) :
    x - castBlock (centeredPeriodRound x) ∈ centeredPeriodCube k := by
  change dist (x-castBlock (centeredPeriodRound x)) 0 ≤ (1:ℝ)/2
  rw [dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  change |x i - (⌊x i+1/2⌋:ℤ)| ≤ (1:ℝ)/2
  have hLo := Int.floor_le (x i + 1/2)
  have hHi := Int.lt_floor_add_one (x i + 1/2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem castBlock_mem_centeredPeriodCube_eq_zero (z : IntPeriodBlock k)
    (h : castBlock z ∈ centeredPeriodCube k) : castBlock z = 0 := by
  change dist (castBlock z) 0 ≤ (1:ℝ)/2 at h
  rw [dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)] at h
  funext i
  have hi := abs_le.mp (show |(z i:ℝ)| ≤ (1:ℝ)/2 from h i)
  have hlo : (-1:ℤ) < z i := by
    have ht : (-1:ℝ) < (z i:ℝ) := (show (-1:ℝ) < -(1/2) by norm_num).trans_le hi.1
    exact_mod_cast ht
  have hhi : z i < (1:ℤ) := by
    have ht : (z i:ℝ) < (1:ℝ) := hi.2.trans_lt (by norm_num)
    exact_mod_cast ht
  have hz : z i = 0 := by omega
  change (z i:ℝ) = 0
  rw [hz,Int.cast_zero]

theorem periodFrameCLM_exact_of_centered_cube (Γ : AddSubgroup V) (a : Fin k → V)
    (ha : ∀ i, a i ∈ Γ) (hs : Surjective (periodFrameCLM a))
    (hCube : ∀ x ∈ centeredPeriodCube k, periodFrameCLM a x ∈ Γ → x=0) (v : V) :
    v∈Γ ↔ ∃ z : IntPeriodBlock k, v = periodFrameCLM a (castBlock z) := by
  constructor
  · intro hv
    obtain ⟨x,rfl⟩ := hs v
    let z := centeredPeriodRound x
    have hR := centeredPeriod_residue_mem x
    have hm : periodFrameCLM a (x-castBlock z) ∈ Γ := by
      rw [map_sub]
      exact Γ.sub_mem hv (periodFrameCLM_integer_mem Γ a ha z)
    have hEq : x-castBlock z=0 := hCube _ hR hm
    exact ⟨z,congrArg (periodFrameCLM a) (sub_eq_zero.mp hEq)⟩
  · rintro ⟨z,rfl⟩
    exact periodFrameCLM_integer_mem Γ a ha z

#print axioms periodFrameCLM_of_linear
#print axioms periodFrameCLM_continuousOn
#print axioms periodFrameCLM_integer_mem
#print axioms centeredPeriodCube_compact
#print axioms centeredPeriod_residue_mem
#print axioms castBlock_mem_centeredPeriodCube_eq_zero
#print axioms periodFrameCLM_exact_of_centered_cube
end CannasHarness.Smooth.Ch18NativePeriodLattice
