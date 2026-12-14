import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual unit direction of a given controlled early complex-coordinate
Bishop boundary. The radial graph is produced by unique fixed points on the
literal norm-one circle, with no assumed angular ordering or winding lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open Set Function
open scoped ComplexConjugate NNReal
namespace CannasHarness.Ch11ActualNearRoundBishop

abbrev ActualBoundaryUnit := ↥(Metric.sphere (0 : ℂ) 1)

theorem actual_boundary_unit_norm (u : ActualBoundaryUnit) : ‖(u : ℂ)‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp u.property

theorem actual_boundary_unit_mul_conj (u : ActualBoundaryUnit) :
    (u : ℂ) * conj (u : ℂ) = 1 := by
  rw [Complex.mul_conj', actual_boundary_unit_norm u]
  norm_num

theorem actual_boundary_unit_ne_zero (u : ActualBoundaryUnit) : (u : ℂ) ≠ 0 := by
  intro h
  have hh := actual_boundary_unit_norm u
  rw [h, norm_zero] at hh
  exact zero_ne_one hh

def actualBoundaryNormalize (z : ℂ) : ℂ := (‖z‖⁻¹ : ℝ) • z

theorem actual_boundary_normalize_norm {z : ℂ} (hz : z ≠ 0) :
    ‖actualBoundaryNormalize z‖ = 1 := by
  have hp := norm_pos_iff.mpr hz
  rw [actualBoundaryNormalize, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

theorem actual_boundary_normalize_returns (z : ℂ) :
    ‖z‖ • actualBoundaryNormalize z = z := by
  by_cases hz : z = 0
  · simp [hz, actualBoundaryNormalize]
  · rw [actualBoundaryNormalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

/-- No differentiability or chart is needed for this literal normalization estimate. -/
theorem actual_boundary_normalize_sub_le {a b : ℂ} {m : ℝ} (hm : 0 < m)
    (ha : m ≤ ‖a‖) (hb : m ≤ ‖b‖) :
    ‖actualBoundaryNormalize a - actualBoundaryNormalize b‖
      ≤ (2 / m) * ‖a - b‖ := by
  have hpa := hm.trans_le ha
  have hpb := hm.trans_le hb
  have hD : actualBoundaryNormalize a - actualBoundaryNormalize b =
      (‖a‖⁻¹ : ℝ) • (a-b) + ((‖a‖⁻¹ : ℝ) - ‖b‖⁻¹) • b := by
    simp only [actualBoundaryNormalize, smul_sub, sub_smul]
    abel
  have hcoef : ((‖a‖⁻¹ : ℝ) - ‖b‖⁻¹) * ‖b‖ = (‖b‖ - ‖a‖) * ‖a‖⁻¹ := by
    field_simp [hpa.ne', hpb.ne']
  have hsecond :
      |(‖a‖⁻¹ : ℝ) - ‖b‖⁻¹| * ‖b‖ ≤ ‖a‖⁻¹ * ‖a - b‖ := by
    calc
      _ = |((‖a‖⁻¹ : ℝ) - ‖b‖⁻¹) * ‖b‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg b)]
      _ = ‖a‖⁻¹ * |‖b‖ - ‖a‖| := by
        rw [hcoef, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpa.le), mul_comm]
      _ ≤ ‖a‖⁻¹ * ‖a-b‖ := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpa.le)
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le a b
  have hinv : ‖a‖⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hpa hm).2 ha
  calc
    _ ≤ ‖(‖a‖⁻¹ : ℝ) • (a-b)‖ + ‖((‖a‖⁻¹ : ℝ) - ‖b‖⁻¹) • b‖ := by
      rw [hD]; exact norm_add_le _ _
    _ ≤ ‖a‖⁻¹ * ‖a-b‖ + ‖a‖⁻¹ * ‖a-b‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpa.le)]
      exact add_le_add le_rfl hsecond
    _ ≤ (2 / m) * ‖a-b‖ := by
      rw [← add_mul, div_eq_mul_inv, two_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add hinv hinv) (norm_nonneg _)

def actualBishopCorotating (rho : ℝ) (g : ActualBoundaryUnit → ℂ)
    (u : ActualBoundaryUnit) : ℂ := (rho : ℂ)⁻¹ * conj (u : ℂ) * g u

theorem actual_bishop_corotating_returns {rho : ℝ} (hrho : 0 < rho)
    (g : ActualBoundaryUnit → ℂ) (u : ActualBoundaryUnit) :
    (rho : ℂ) * (u : ℂ) * actualBishopCorotating rho g u = g u := by
  have hc : (rho : ℂ) ≠ 0 := by exact_mod_cast hrho.ne'
  unfold actualBishopCorotating
  calc
    _ = ((rho : ℂ) * (rho : ℂ)⁻¹) * ((u : ℂ) * conj (u : ℂ)) * g u := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc, actual_boundary_unit_mul_conj u, one_mul, one_mul]

theorem actual_bishop_corotating_norm_bounds {rho : ℝ}
    (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (u : ActualBoundaryUnit) :
    (3:ℝ)/4 ≤ ‖actualBishopCorotating rho g u‖ ∧
      ‖actualBishopCorotating rho g u‖ ≤ (5:ℝ)/4 := by
  have ht := (abs_norm_sub_norm_le (actualBishopCorotating rho g u) (1 : ℂ)).trans (hclose u)
  rw [norm_one] at ht
  have hh := abs_le.mp ht
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem actual_bishop_early_trace_shell {rho : ℝ} (hrho : 0 < rho)
    (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (u : ActualBoundaryUnit) :
    (3:ℝ)*rho/4 ≤ ‖g u‖ ∧ ‖g u‖ ≤ (5:ℝ)*rho/4 := by
  have he : ‖g u‖ = rho * ‖actualBishopCorotating rho g u‖ := by
    rw [← actual_bishop_corotating_returns hrho g u]
    conv_lhs => rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrho,
      actual_boundary_unit_norm u, mul_one]
  obtain ⟨hl,hu⟩ := actual_bishop_corotating_norm_bounds g hclose u
  rw [he]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl hrho.le]
  · linarith [mul_le_mul_of_nonneg_left hu hrho.le]

theorem actual_bishop_phase_correction_lipschitz {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g)) :
    LipschitzWith (2/3 : ℝ≥0) (actualBoundaryNormalize ∘ actualBishopCorotating rho g) := by
  refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
  have hu := (actual_bishop_corotating_norm_bounds g hclose u).1
  have hv := (actual_bishop_corotating_norm_bounds g hclose v).1
  have hh := actual_boundary_normalize_sub_le (by norm_num : (0:ℝ)<3/4) hu hv
  have hc := hlip.dist_le_mul u v
  rw [dist_eq_norm] at hc
  rw [dist_eq_norm]
  change ‖actualBoundaryNormalize (actualBishopCorotating rho g u) -
    actualBoundaryNormalize (actualBishopCorotating rho g v)‖
      ≤ ((2/3 : ℝ≥0) : ℝ) * dist u v
  norm_num at *
  linarith

def actualBishopPhaseUnit {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (u : ActualBoundaryUnit) : ActualBoundaryUnit := by
  have hpos := (show (0:ℝ)<3/4 by norm_num).trans_le
      (actual_bishop_corotating_norm_bounds g hclose u).1
  exact ⟨actualBoundaryNormalize (actualBishopCorotating rho g u),
    mem_sphere_zero_iff_norm.mpr (actual_boundary_normalize_norm (norm_pos_iff.mp hpos))⟩

def actualBishopNearRoundDirection {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (u : ActualBoundaryUnit) : ActualBoundaryUnit :=
  ⟨(u : ℂ) * (actualBishopPhaseUnit g hclose u : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul, actual_boundary_unit_norm u, actual_boundary_unit_norm, mul_one])⟩

def actualBishopDirectionCorrection {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (v u : ActualBoundaryUnit) : ActualBoundaryUnit :=
  ⟨(v : ℂ) * conj (actualBishopPhaseUnit g hclose u : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul, Complex.norm_conj, actual_boundary_unit_norm v, actual_boundary_unit_norm, mul_one])⟩

theorem actual_bishop_direction_correction_lipschitz {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g))
    (v : ActualBoundaryUnit) :
    LipschitzWith (2/3 : ℝ≥0) (actualBishopDirectionCorrection g hclose v) := by
  refine LipschitzWith.of_dist_le_mul (fun u w => ?_)
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(v : ℂ) * conj (actualBishopPhaseUnit g hclose u : ℂ) -
      (v : ℂ) * conj (actualBishopPhaseUnit g hclose w : ℂ)‖ ≤ _
  rw [← mul_sub, norm_mul, actual_boundary_unit_norm v, one_mul, ← map_sub, Complex.norm_conj]
  simpa only [dist_eq_norm, Function.comp_apply, actualBishopPhaseUnit] using
    (actual_bishop_phase_correction_lipschitz g hclose hlip).dist_le_mul u w

theorem actual_bishop_direction_correction_fixed_iff {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (v u : ActualBoundaryUnit) :
    actualBishopDirectionCorrection g hclose v u = u ↔
      actualBishopNearRoundDirection g hclose u = v := by
  let c := actualBishopPhaseUnit g hclose u
  have hunit := actual_boundary_unit_mul_conj c
  constructor
  · intro h
    have hh := congrArg (fun x : ActualBoundaryUnit => (x : ℂ)) h
    change (v : ℂ) * conj (c : ℂ) = (u : ℂ) at hh
    apply Subtype.ext
    change (u : ℂ) * (c : ℂ) = (v : ℂ)
    rw [← hh, mul_assoc, mul_comm (conj (c : ℂ)), hunit, mul_one]
  · intro h
    have hh := congrArg (fun x : ActualBoundaryUnit => (x : ℂ)) h
    change (u : ℂ) * (c : ℂ) = (v : ℂ) at hh
    apply Subtype.ext
    change (v : ℂ) * conj (c : ℂ) = (u : ℂ)
    rw [← hh, mul_assoc, hunit, mul_one]

private theorem actual_circle_existsUnique_contractor_fixed
    (F : ActualBoundaryUnit → ActualBoundaryUnit)
    (hF : LipschitzWith (2/3 : ℝ≥0) F) : ∃! u, F u = u := by
  letI : CompactSpace ActualBoundaryUnit :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  have hn : (univ : Set ActualBoundaryUnit).Nonempty :=
    ⟨⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩, Set.mem_univ _⟩
  have hc : Continuous (fun u => dist (F u) u) := hF.continuous.dist continuous_id
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn hn hc.continuousOn
  have hmin : dist (F u) u ≤ dist (F (F u)) (F u) := hu (Set.mem_univ (F u))
  have hcon := hF.dist_le_mul (F u) u
  have h0 : dist (F u) u = 0 := by
    norm_num at hcon
    linarith [hmin, dist_nonneg (x := F u) (y := u)]
  have he := dist_eq_zero.mp h0
  refine ⟨u,he,fun v hv => ?_⟩
  have hi := hF.dist_le_mul v u
  rw [hv, he] at hi
  norm_num at hi
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := v) (y := u)])

theorem actual_bishop_direction_bijective {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g)) :
    Bijective (actualBishopNearRoundDirection g hclose) := by
  have h := fun v =>
    actual_circle_existsUnique_contractor_fixed (actualBishopDirectionCorrection g hclose v)
      (actual_bishop_direction_correction_lipschitz g hclose hlip v)
  constructor
  · intro a b hab
    obtain ⟨u,_,hu⟩ := h (actualBishopNearRoundDirection g hclose b)
    have ha := (actual_bishop_direction_correction_fixed_iff g hclose _ a).2 hab
    have hb := (actual_bishop_direction_correction_fixed_iff g hclose _ b).2 rfl
    exact (hu a ha).trans (hu b hb).symm
  · intro v
    obtain ⟨u,hu,_⟩ := h v
    exact ⟨u,(actual_bishop_direction_correction_fixed_iff g hclose v u).1 hu⟩

theorem actual_bishop_direction_continuous {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g)) :
    Continuous (actualBishopNearRoundDirection g hclose) := by
  exact (continuous_subtype_val.mul
    (actual_bishop_phase_correction_lipschitz g hclose hlip).continuous).subtype_mk _

def actualBishopDirectionHomeomorph {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g)) :
    ActualBoundaryUnit ≃ₜ ActualBoundaryUnit :=
  letI : CompactSpace ActualBoundaryUnit :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  (Equiv.ofBijective (actualBishopNearRoundDirection g hclose)
      (actual_bishop_direction_bijective g hclose hlip)).toHomeomorphOfContinuousClosed
    (actual_bishop_direction_continuous g hclose hlip)
    (actual_bishop_direction_continuous g hclose hlip).isClosedMap

theorem actual_bishop_direction_homeomorph_apply {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g))
    (u : ActualBoundaryUnit) :
    actualBishopDirectionHomeomorph g hclose hlip u = actualBishopNearRoundDirection g hclose u :=
  rfl

theorem actual_bishop_direction_scaled_returns {rho : ℝ} (hrho : 0 < rho)
    (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (u : ActualBoundaryUnit) :
    ‖g u‖ • (actualBishopNearRoundDirection g hclose u : ℂ) = g u := by
  let c := actualBishopCorotating rho g u
  have hnorm : ‖g u‖ = rho * ‖c‖ := by
    calc
      ‖g u‖ = ‖(rho : ℂ) * (u : ℂ) * c‖ :=
        congrArg (fun z : ℂ => ‖z‖) (actual_bishop_corotating_returns hrho g u).symm
      _ = _ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrho,
          actual_boundary_unit_norm u, mul_one]
  have hstep := actual_boundary_normalize_returns c
  change ‖g u‖ • ((u : ℂ) * actualBoundaryNormalize c) = g u
  rw [hnorm, Complex.real_smul, Complex.ofReal_mul]
  rw [Complex.real_smul] at hstep
  calc
    _ = ((rho : ℂ) * (u : ℂ)) * ((‖c‖ : ℂ) * actualBoundaryNormalize c) := by ring
    _ = _ := by rw [hstep, actual_bishop_corotating_returns hrho g u]

theorem actual_bishop_direction_inverse_lipschitz {rho : ℝ} (g : ActualBoundaryUnit → ℂ)
    (hclose : ∀ u, ‖actualBishopCorotating rho g u - 1‖ ≤ (1:ℝ)/4)
    (hlip : LipschitzWith (1/4 : ℝ≥0) (actualBishopCorotating rho g)) :
    LipschitzWith (3:ℝ≥0) (actualBishopDirectionHomeomorph g hclose hlip).symm := by
  refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
  let e := actualBishopDirectionHomeomorph g hclose hlip
  let x := e.symm a
  let y := e.symm b
  have hxa : actualBishopNearRoundDirection g hclose x = a := e.apply_symm_apply a
  have hyb : actualBishopNearRoundDirection g hclose y = b := e.apply_symm_apply b
  have hx := (actual_bishop_direction_correction_fixed_iff g hclose a x).2 hxa
  have hy := (actual_bishop_direction_correction_fixed_iff g hclose b y).2 hyb
  have hpar : dist (actualBishopDirectionCorrection g hclose a y)
      (actualBishopDirectionCorrection g hclose b y) = dist a b := by
    simp only [Subtype.dist_eq, dist_eq_norm]
    change ‖(a : ℂ) * conj (actualBishopPhaseUnit g hclose y : ℂ) -
      (b : ℂ) * conj (actualBishopPhaseUnit g hclose y : ℂ)‖ = ‖(a : ℂ)-(b : ℂ)‖
    rw [← sub_mul, norm_mul, Complex.norm_conj, actual_boundary_unit_norm, mul_one]
  have he := dist_triangle (actualBishopDirectionCorrection g hclose a x)
    (actualBishopDirectionCorrection g hclose a y) (actualBishopDirectionCorrection g hclose b y)
  rw [hpar, hx, hy] at he
  have hcon := (actual_bishop_direction_correction_lipschitz g hclose hlip a).dist_le_mul x y
  rw [hx] at hcon
  change dist x y ≤ ((3:ℝ≥0) : ℝ) * dist a b
  norm_num at hcon ⊢
  linarith

#print axioms actual_boundary_normalize_sub_le
#print axioms actual_bishop_early_trace_shell
#print axioms actual_bishop_phase_correction_lipschitz
#print axioms actual_bishop_direction_correction_fixed_iff
#print axioms actual_bishop_direction_bijective
#print axioms actual_bishop_direction_homeomorph_apply
#print axioms actual_bishop_direction_scaled_returns
#print axioms actual_bishop_direction_inverse_lipschitz
end CannasHarness.Ch11ActualNearRoundBishop
