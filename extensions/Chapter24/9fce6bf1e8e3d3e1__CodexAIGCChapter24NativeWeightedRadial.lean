import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-! Cannas §24.5, frozen original p159:b002: weighted projective
spaces in general finite dimension. Actual positive weighted radial
normalization of a nonzero complex vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace CannasHarness.Smooth.Ch24WeightedProjective

variable {ι : Type*} (k : ι → ℕ)

/-- The actual diagonal action with the original integer weights. -/
def weightedScale (a : ℂ) (z : ι → ℂ) : ι → ℂ := fun i ↦ a ^ (k i) * z i

theorem weightedScale_one (z : ι → ℂ) : weightedScale k 1 z = z := by
  funext i
  simp [weightedScale]

theorem weightedScale_mul (a b : ℂ) (z : ι → ℂ) :
    weightedScale k (a * b) z = weightedScale k a (weightedScale k b z) := by
  funext i
  simp only [weightedScale,mul_pow,mul_assoc]

theorem weightedScale_ne_zero {a : ℂ} (ha : a ≠ 0) {z : ι → ℂ} (hz : z ≠ 0) :
    weightedScale k a z ≠ 0 := by
  intro h
  have he : weightedScale k a⁻¹ (weightedScale k a z) = z := by
    rw [← weightedScale_mul,inv_mul_cancel₀ ha,weightedScale_one]
  apply hz
  rw [← he,h]
  funext i
  exact mul_zero _

theorem weightedScale_continuous :
    Continuous (fun az : ℂ × (ι → ℂ) ↦ weightedScale k az.1 az.2) :=
  continuous_pi fun i ↦ (continuous_fst.pow (k i)).mul
    ((continuous_apply i).comp continuous_snd)

variable [Fintype ι]

/-- Twice the negative of the actual weighted quadratic moment
function in the textbook sign convention. -/
def weightedEnergy (z : ι → ℂ) : ℝ := ∑ i, (k i : ℝ) * ‖z i‖ ^ 2

/-- The actual negative quadratic moment function. -/
def weightedMoment (z : ι → ℂ) : ℝ := -(weightedEnergy k z) / 2

theorem weightedEnergy_continuous : Continuous (weightedEnergy k) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (((continuous_apply i).norm).pow 2)

theorem weightedEnergy_zerovec : weightedEnergy k 0 = 0 := by
  simp [weightedEnergy]

theorem weightedEnergy_phase (a : ℂ) (ha : ‖a‖ = 1) (z : ι → ℂ) :
    weightedEnergy k (weightedScale k a z) = weightedEnergy k z := by
  simp [weightedEnergy,weightedScale,norm_pow,ha]

/-- Scalar dependence is given by the positive weighted norm of each
coordinate; norm, not an algebraic choice of a complex root, occurs. -/
theorem weightedEnergy_scale (a : ℂ) (z : ι → ℂ) :
    weightedEnergy k (weightedScale k a z) =
      ∑ i, ((k i : ℝ) * ‖z i‖ ^ 2) * ‖a‖ ^ (2 * k i) := by
  unfold weightedEnergy
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightedScale,norm_mul,norm_pow,mul_pow, ← pow_mul]
  rw [Nat.mul_comm (k i) 2]
  ring

theorem weightedEnergy_realScale {t : ℝ} (ht : 0 ≤ t) (z : ι → ℂ) :
    weightedEnergy k (weightedScale k (t : ℂ) z) =
      ∑ i, ((k i : ℝ) * ‖z i‖ ^ 2) * t ^ (2 * k i) := by
  rw [weightedEnergy_scale,Complex.norm_real,Real.norm_of_nonneg ht]

variable (hk : ∀ i, 0 < k i)
include hk

theorem weightedEnergy_zeroScale (z : ι → ℂ) :
    weightedEnergy k (weightedScale k 0 z) = 0 := by
  rw [show weightedScale k 0 z = 0 by
    funext i
    simp [weightedScale, zero_pow (hk i).ne']]
  exact weightedEnergy_zerovec k

/-- A nonzero vector has a strictly positive coefficient in the
weighted radial polynomial. -/
theorem exists_weightedEnergy_posCoeff {z : ι → ℂ} (hz : z ≠ 0) :
    ∃ j, 0 < (k j : ℝ) * ‖z j‖ ^ 2 := by
  classical
  have h : ∃ j, z j ≠ 0 := by
    by_contra! hn
    exact hz (funext hn)
  obtain ⟨j,hj⟩ := h
  exact ⟨j,mul_pos (Nat.cast_pos.mpr (hk j)) (pow_pos (norm_pos_iff.mpr hj) _)⟩

theorem weightedEnergy_pos {z : ι → ℂ} (hz : z ≠ 0) :
    0 < weightedEnergy k z := by
  classical
  obtain ⟨j,hj⟩ := exists_weightedEnergy_posCoeff k hk hz
  exact hj.trans_le (Finset.single_le_sum
    (f := fun i ↦ (k i : ℝ) * ‖z i‖ ^ 2)
    (fun i _ ↦ by positivity) (Finset.mem_univ j))

/-- The true radial energy is strictly increasing on nonnegative
radii for every nonzero weighted homogeneous vector. -/
theorem weightedEnergy_strictMonoOn {z : ι → ℂ} (hz : z ≠ 0) :
    StrictMonoOn (fun t : ℝ ↦ weightedEnergy k (weightedScale k (t : ℂ) z)) (Ici 0) := by
  classical
  intro s hs t ht hst
  change weightedEnergy k (weightedScale k (s : ℂ) z) < weightedEnergy k (weightedScale k (t : ℂ) z)
  rw [weightedEnergy_realScale k hs,weightedEnergy_realScale k ht]
  obtain ⟨j,hj⟩ := exists_weightedEnergy_posCoeff k hk hz
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j,Finset.mem_univ j,?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst.le _) (by positivity)
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hst hs (Nat.mul_ne_zero (by decide : (2:ℕ) ≠ 0) (hk j).ne')) hj

/-- Exactly one positive real weighted rescaling hits a positive
energy level. The argument uses the continuous monotone polynomial
and is valid without a closed-form formula for the scalar. -/
theorem existsUnique_weightedRadius {z : ι → ℂ} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃! t : ℝ, 0 < t ∧ weightedEnergy k (weightedScale k (t : ℂ) z) = c := by
  classical
  let f := fun t : ℝ ↦ weightedEnergy k (weightedScale k (t : ℂ) z)
  have hf : Continuous f := (weightedEnergy_continuous k).comp
    ((weightedScale_continuous k).comp (Complex.continuous_ofReal.prodMk continuous_const))
  have hf0 : f 0 = 0 := by simpa [f] using weightedEnergy_zeroScale k hk z
  obtain ⟨j,hj⟩ := exists_weightedEnergy_posCoeff k hk hz
  let a := (k j : ℝ) * ‖z j‖ ^ 2
  let t := max 1 (c/a)
  have ht : 1 ≤ t := le_max_left _ _
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hpow : t ≤ t ^ (2*k j) :=
    le_self_pow₀ ht (by have := hk j; omega)
  have hct : c ≤ f t := by
    calc
      c ≤ a * t := by
        rw [mul_comm]
        exact (div_le_iff₀ hj).mp (le_max_right 1 (c/a))
      _ ≤ a * t^(2*k j) := mul_le_mul_of_nonneg_left hpow hj.le
      _ ≤ f t := by
        dsimp only [f]
        rw [weightedEnergy_realScale k ht₀]
        exact Finset.single_le_sum
          (f := fun i ↦ ((k i : ℝ) * ‖z i‖ ^ 2) * t ^ (2 * k i))
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have hm : c ∈ Icc (f 0) (f t) := ⟨hf0.symm ▸ hc.le,hct⟩
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht₀ hf.continuousOn hm
  have hr₀ : r ≠ 0 := by
    intro h
    rw [h,hf0] at he
    exact hc.ne' he.symm
  refine ⟨r,⟨lt_of_le_of_ne hr.1 hr₀.symm,he⟩,?_⟩
  intro s hs
  apply (weightedEnergy_strictMonoOn k hk hz).injOn hs.1.le hr.1
  exact hs.2.trans he.symm

end CannasHarness.Smooth.Ch24WeightedProjective
