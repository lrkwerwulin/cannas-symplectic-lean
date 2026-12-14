import CannasHarness.Chapter24WeightedSupportCircle
import Mathlib.Topology.Order.IntermediateValue

/-! Cannas §24.5, PDF p.159 b002. The actual arbitrary positive weights
admit a unique normalization of each nonzero vector by genuine
positive real dilation to each specified strictly negative level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace CannasHarness.Chapter24WeightedRadialNormalization
open Chapter24WeightedSupportCircle

variable {n : ℕ}

/-- The positive-real part of the literal weighted complex dilation. -/
def radialScale (w : Fin n → ℕ) (r : ℝ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ (↑r : ℂ) ^ w i * z i

theorem radialScale_mul (w : Fin n → ℕ) (r s : ℝ) (z : Fin n → ℂ) :
    radialScale w (r*s) z = radialScale w r (radialScale w s z) := by
  funext i
  simp [radialScale,Complex.ofReal_mul,mul_pow,mul_assoc]

theorem radialScale_one (w : Fin n → ℕ) (z : Fin n → ℂ) : radialScale w 1 z = z := by
  funext i
  simp [radialScale]

theorem radialScale_zero_vector (w : Fin n → ℕ) (r : ℝ) :
    radialScale w r 0 = 0 := by
  funext i
  simp [radialScale]

theorem radialScale_inverse_positive (w : Fin n → ℕ) {r : ℝ} (hr : 0 < r) (z : Fin n → ℂ) :
    radialScale w r⁻¹ (radialScale w r z) = z := by
  rw [← radialScale_mul,inv_mul_cancel₀ hr.ne',radialScale_one]

theorem radialScale_continuous (w : Fin n → ℕ) :
    Continuous (fun v : ℝ × (Fin n → ℂ) ↦ radialScale w v.1 v.2) := by
  apply continuous_pi
  intro i
  exact ((Complex.continuous_ofReal.comp continuous_fst).pow (w i)).mul
    ((continuous_apply i).comp continuous_snd)

private def coefficient (w : Fin n → ℕ) (z : Fin n → ℂ) (i : Fin n) : ℝ :=
  (w i : ℝ) * ‖z i‖ ^ 2

def radialEnergy (w : Fin n → ℕ) (z : Fin n → ℂ) (r : ℝ) : ℝ :=
  ∑ i, coefficient w z i * r ^ (w i * 2)

private theorem coefficient_nonneg (w : Fin n → ℕ) (z : Fin n → ℂ) (i : Fin n) :
    0 ≤ coefficient w z i :=
  mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem active_coefficient_exists (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (z : Fin n → ℂ) (hz : z ≠ 0) :
    ∃ i : Fin n, 0 < coefficient w z i := by
  obtain ⟨i,hi⟩ : ∃ i : Fin n, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  exact ⟨i,mul_pos (Nat.cast_pos.mpr (hw i)) (pow_pos (norm_pos_iff.mpr hi) _)⟩

/-- The sign and the normalization constant are literal: the returned
negative moment is minus one half of the radial energy. -/
theorem signed_moment_radial (w : Fin n → ℕ) (z : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    momentValue w (radialScale w r z) = -(1/2 : ℝ) * radialEnergy w z r := by
  apply congrArg (fun t : ℝ ↦ -(1/2 : ℝ) * t)
  apply Finset.sum_congr rfl
  intro i _
  change (w i : ℝ) * ‖(↑r : ℂ) ^ w i * z i‖ ^ 2 =
    coefficient w z i * r ^ (w i * 2)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,mul_pow,pow_mul,coefficient]
  ring

private theorem radialEnergy_zero (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (z : Fin n → ℂ) :
    radialEnergy w z 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [zero_pow (Nat.mul_ne_zero (hw i).ne' two_ne_zero),mul_zero]

theorem radialEnergy_continuous (w : Fin n → ℕ) (z : Fin n → ℂ) :
    Continuous (radialEnergy w z) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_id.pow (w i * 2))

theorem radialEnergy_strictMonoOn (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (z : Fin n → ℂ) (hz : z ≠ 0) :
    StrictMonoOn (radialEnergy w z) (Ici (0 : ℝ)) := by
  intro r hr s _ hrs
  obtain ⟨i,hi⟩ := active_coefficient_exists w hw z hz
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs.le _) (coefficient_nonneg w z j)
  · exact ⟨i,Finset.mem_univ i,
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrs hr (Nat.mul_ne_zero (hw i).ne' two_ne_zero)) hi⟩

private theorem radialEnergy_unbounded_at_positive (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (z : Fin n → ℂ) (hz : z ≠ 0) (b : ℝ) : ∃ R ≥ 0, b ≤ radialEnergy w z R := by
  obtain ⟨i,hi⟩ := active_coefficient_exists w hw z hz
  have ht : Tendsto (fun r : ℝ ↦ coefficient w z i * r ^ (w i * 2)) atTop atTop :=
    (tendsto_pow_atTop (Nat.mul_ne_zero (hw i).ne' two_ne_zero)).const_mul_atTop hi
  obtain ⟨R,hR,hB⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_atTop.1 ht) b)).exists
  refine ⟨R,hR,hB.trans ?_⟩
  change coefficient w z i * R ^ (w i * 2) ≤ ∑ j, coefficient w z j * R ^ (w j * 2)
  exact Finset.single_le_sum
    (fun j _ ↦ (show 0 ≤ coefficient w z j * R ^ (w j * 2) from
      mul_nonneg (coefficient_nonneg w z j) (pow_nonneg hR _))) (Finset.mem_univ i)

/-- A genuine unique positive radius reaches the specified signed
negative level. The proof uses the actual finite weighted polynomial,
not a supplied inverse radius or a substitute norm. -/
theorem original_weighted_unique_positive_radius (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (z : Fin n → ℂ) (hz : z ≠ 0) {ξ : ℝ} (hξ : ξ < 0) :
    ∃! r : ℝ, 0 < r ∧ momentValue w (radialScale w r z) = ξ := by
  let b : ℝ := -2*ξ
  have hb : 0 < b := by dsimp [b]; linarith
  have hzero := radialEnergy_zero w hw z
  obtain ⟨R,hR,hrB⟩ := radialEnergy_unbounded_at_positive w hw z hz b
  have hm : b ∈ Icc (radialEnergy w z 0) (radialEnergy w z R) :=
    ⟨by rw [hzero]; exact hb.le,hrB⟩
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hR (radialEnergy_continuous w z).continuousOn hm
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (by intro h; rw [← h,hzero] at he; exact hb.ne' he.symm)
  refine ⟨r,⟨hrp,?_⟩,?_⟩
  · rw [signed_moment_radial w z hr.1,he]
    dsimp [b]
    ring
  · intro s hs
    have hsE : radialEnergy w z s = b := by
      rw [signed_moment_radial w z hs.1.le] at hs
      dsimp [b]
      linarith [hs.2]
    exact (radialEnergy_strictMonoOn w hw z hz).injOn
      (mem_Ici.mpr hs.1.le) (mem_Ici.mpr hr.1) (hsE.trans he.symm)

/-- The literal positive orbit has exactly one representative on
the original signed level. The carrier is still the original C^n. -/
theorem original_weighted_positive_orbit_unique_level_point (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (z : Fin n → ℂ) (hz : z ≠ 0) {ξ : ℝ} (hξ : ξ < 0) :
    ∃! u : Fin n → ℂ, momentValue w u = ξ ∧ ∃ r > 0, radialScale w r z = u := by
  obtain ⟨r,hr,hu⟩ := original_weighted_unique_positive_radius w hw z hz hξ
  refine ⟨radialScale w r z,⟨hr.2,r,hr.1,rfl⟩,?_⟩
  rintro u ⟨h, s,hs,rfl⟩
  rw [hu s ⟨hs,h⟩]

theorem original_weighted_positive_orbit_negative_moment (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (z : Fin n → ℂ) (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    momentValue w (radialScale w r z) < 0 := by
  have he := radialEnergy_strictMonoOn w hw z hz
    (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) (mem_Ici.mpr hr.le) hr
  rw [radialEnergy_zero w hw z] at he
  rw [signed_moment_radial w z hr.le]
  linarith

theorem signed_moment_zero_vector (w : Fin n → ℕ) : momentValue w 0 = 0 := by
  simp [momentValue]

theorem signed_moment_zero_dim (w : Fin 0 → ℕ) (z : Fin 0 → ℂ) : momentValue w z = 0 := by
  simp [momentValue]

#print axioms radialScale_continuous
#print axioms signed_moment_radial
#print axioms original_weighted_unique_positive_radius
#print axioms original_weighted_positive_orbit_unique_level_point
#print axioms original_weighted_positive_orbit_negative_moment
end CannasHarness.Chapter24WeightedRadialNormalization
