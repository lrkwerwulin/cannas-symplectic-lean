import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The literal physical disk map supplies its own real-differentiable
corotating multiplier. The product derivative uses real conjugation and
the actual normalized disk error, not a separately assumed extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped ComplexConjugate
namespace CannasHarness.Ch11ActualBishopDiskCorotation

abbrev ActualDiskJet := ℂ →L[ℝ] ℂ

/-- Real scaling of the given physical disk map relative to the identity
on the original unit disk. -/
def actualBishopNormalizedDiskError (rho : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (rho⁻¹ : ℝ) • G z - z

def actualBishopNormalizedDiskErrorJet (rho : ℝ) (L : ActualDiskJet) : ActualDiskJet :=
  (rho⁻¹ : ℝ) • L - ContinuousLinearMap.id ℝ ℂ

def actualBishopDiskCorotatingExtension (rho : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  1 + conj z * actualBishopNormalizedDiskError rho G z

/-- The two true product-rule terms as a single real continuous linear map. -/
def actualBishopDiskCorotatingJet (z e : ℂ) (D : ActualDiskJet) : ActualDiskJet :=
  conj z • D + e • (Complex.conjCLE : ActualDiskJet)

theorem actual_bishop_disk_corotating_center (rho : ℝ) (G : ℂ → ℂ) :
    actualBishopDiskCorotatingExtension rho G 0 = 1 := by
  simp [actualBishopDiskCorotatingExtension]

/-- Equality with the actual corotating boundary expression uses
precisely the Euclidean unit direction condition, not a disk-wide identity. -/
theorem actual_bishop_disk_corotating_exact_trace (rho : ℝ) (G : ℂ → ℂ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    actualBishopDiskCorotatingExtension rho G z =
      (rho : ℂ)⁻¹ * conj z * G z := by
  have hunit : conj z * z = 1 := by
    rw [Complex.conj_mul', hz]
    norm_num
  unfold actualBishopDiskCorotatingExtension actualBishopNormalizedDiskError
  rw [Complex.real_smul, Complex.ofReal_inv, mul_sub, hunit]
  ring

theorem actual_bishop_disk_normalized_error_eq_rel_smul {rho : ℝ} (hrho : rho ≠ 0)
    (G : ℂ → ℂ) (z : ℂ) :
    actualBishopNormalizedDiskError rho G z =
      (rho⁻¹ : ℝ) • (G z - rho • z) := by
  rw [actualBishopNormalizedDiskError, smul_sub, smul_smul, inv_mul_cancel₀ hrho, one_smul]

theorem actual_bishop_disk_normalized_error_jet_eq_rel_smul {rho : ℝ} (hrho : rho ≠ 0)
    (L : ActualDiskJet) :
    actualBishopNormalizedDiskErrorJet rho L =
      (rho⁻¹ : ℝ) • (L - rho • ContinuousLinearMap.id ℝ ℂ) := by
  rw [actualBishopNormalizedDiskErrorJet, smul_sub, smul_smul, inv_mul_cancel₀ hrho, one_smul]

theorem actual_bishop_disk_error_real_hasFDerivAt (rho : ℝ) {G : ℂ → ℂ}
    {z : ℂ} {L : ActualDiskJet} (hG : HasFDerivAt G L z) :
    HasFDerivAt (actualBishopNormalizedDiskError rho G)
      (actualBishopNormalizedDiskErrorJet rho L) z :=
  (hG.const_smul (rho⁻¹ : ℝ)).sub (hasFDerivAt_id z)

theorem actual_bishop_disk_corotating_jet_eval (z e : ℂ) (D : ActualDiskJet) (v : ℂ) :
    actualBishopDiskCorotatingJet z e D v = conj z * D v + conj v * e := by
  change conj z * D v + e * conj v = conj z * D v + conj v * e
  rw [mul_comm e]

theorem actual_bishop_disk_corotating_real_hasFDerivAt (rho : ℝ) {G : ℂ → ℂ}
    {z : ℂ} {L : ActualDiskJet} (hG : HasFDerivAt G L z) :
    HasFDerivAt (actualBishopDiskCorotatingExtension rho G)
      (actualBishopDiskCorotatingJet z (actualBishopNormalizedDiskError rho G z)
        (actualBishopNormalizedDiskErrorJet rho L)) z := by
  have hConj : HasFDerivAt (fun x : ℂ => conj x) (Complex.conjCLE : ActualDiskJet) z :=
    (Complex.conjCLE : ActualDiskJet).hasFDerivAt
  exact (hConj.mul (actual_bishop_disk_error_real_hasFDerivAt rho hG)).const_add 1

theorem actual_bishop_disk_corotating_real_fderiv_apply (rho : ℝ) {G : ℂ → ℂ}
    {z : ℂ} (hG : DifferentiableAt ℝ G z) (v : ℂ) :
    fderiv ℝ (actualBishopDiskCorotatingExtension rho G) z v =
      conj z * ((rho⁻¹ : ℝ) • (fderiv ℝ G z v) - v) +
        conj v * actualBishopNormalizedDiskError rho G z := by
  rw [(actual_bishop_disk_corotating_real_hasFDerivAt rho hG.hasFDerivAt).fderiv,
    actual_bishop_disk_corotating_jet_eval]
  rfl

/-- The precise bound remembers the original position norm in the
second product term, so it applies before restricting to the actual disk. -/
theorem actual_bishop_disk_corotating_real_jet_norm_le (z e : ℂ) (D : ActualDiskJet) :
    ‖actualBishopDiskCorotatingJet z e D‖ ≤ ‖z‖ * ‖D‖ + ‖e‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (mul_nonneg (norm_nonneg _)
    (norm_nonneg _)) (norm_nonneg _)) (fun v => ?_)
  rw [actual_bishop_disk_corotating_jet_eval]
  calc
    _ ≤ ‖conj z * D v‖ + ‖conj v * e‖ := norm_add_le _ _
    _ = ‖z‖ * ‖D v‖ + ‖e‖ * ‖v‖ := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_comm ‖v‖]
    _ ≤ (‖z‖ * ‖D‖ + ‖e‖) * ‖v‖ := by
      rw [add_mul, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg z)) le_rfl

theorem actual_bishop_disk_corotating_real_fderiv_norm_le_on_disk (rho : ℝ) {G : ℂ → ℂ}
    {z : ℂ} (hG : DifferentiableAt ℝ G z) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖fderiv ℝ (actualBishopDiskCorotatingExtension rho G) z‖ ≤
      ‖actualBishopNormalizedDiskError rho G z‖ +
        ‖actualBishopNormalizedDiskErrorJet rho (fderiv ℝ G z)‖ := by
  have h1 : ‖z‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  rw [(actual_bishop_disk_corotating_real_hasFDerivAt rho hG.hasFDerivAt).fderiv]
  refine (actual_bishop_disk_corotating_real_jet_norm_le _ _ _).trans ?_
  calc
    _ ≤ 1 * ‖actualBishopNormalizedDiskErrorJet rho (fderiv ℝ G z)‖ +
        ‖actualBishopNormalizedDiskError rho G z‖ :=
      add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) le_rfl
    _ = _ := by rw [one_mul, add_comm]

/-- The disk closeness is tested directly on a physical disk map and its
real operator derivative. It supplies the exact quarter-bound extension
data; it is not asserted for an arbitrary Bishop family. -/
theorem actual_bishop_physical_disk_C1_supplies_corotating_extension {rho : ℝ}
    (hrho : 0 < rho) (G : ℂ → ℂ)
    (hDiff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℝ G z)
    (hBudget : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖G z - rho • z‖ + ‖fderiv ℝ G z - rho • ContinuousLinearMap.id ℝ ℂ‖ ≤ rho / 4) :
    actualBishopDiskCorotatingExtension rho G 0 = 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 → actualBishopDiskCorotatingExtension rho G z =
      (rho : ℂ)⁻¹ * conj z * G z) ∧
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      DifferentiableAt ℝ (actualBishopDiskCorotatingExtension rho G) z ∧
        ‖fderiv ℝ (actualBishopDiskCorotatingExtension rho G) z‖ ≤ (1 : ℝ) / 4 := by
  refine ⟨actual_bishop_disk_corotating_center rho G,
    fun _ hz => actual_bishop_disk_corotating_exact_trace rho G hz,?_⟩
  intro z hz
  have h := hDiff z hz
  refine ⟨(actual_bishop_disk_corotating_real_hasFDerivAt rho h.hasFDerivAt).differentiableAt,
    (actual_bishop_disk_corotating_real_fderiv_norm_le_on_disk rho h hz).trans ?_⟩
  rw [actual_bishop_disk_normalized_error_eq_rel_smul hrho.ne',
    actual_bishop_disk_normalized_error_jet_eq_rel_smul hrho.ne', norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrho), ← mul_add]
  calc
    _ ≤ rho⁻¹ * (rho / 4) := mul_le_mul_of_nonneg_left (hBudget z hz) (inv_nonneg.mpr hrho.le)
    _ = _ := by field_simp [hrho.ne']

#print axioms actual_bishop_disk_corotating_center
#print axioms actual_bishop_disk_corotating_exact_trace
#print axioms actual_bishop_disk_normalized_error_jet_eq_rel_smul
#print axioms actual_bishop_disk_corotating_real_hasFDerivAt
#print axioms actual_bishop_disk_corotating_real_fderiv_apply
#print axioms actual_bishop_disk_corotating_real_jet_norm_le
#print axioms actual_bishop_disk_corotating_real_fderiv_norm_le_on_disk
#print axioms actual_bishop_physical_disk_C1_supplies_corotating_extension
end CannasHarness.Ch11ActualBishopDiskCorotation
