import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Literal signed quadratic height on a real complex disk and an actual
continuous radial section, including its singular central endpoint.
No original action or global fiber property is assumed here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric
namespace CannasHarness.Chapter28SignedRadialHeight

def poleHeight (i : Fin 2) (c : ℝ) (z : ℂ) : ℝ :=
  if i = 0 then c-Real.pi*‖z‖^2 else c+Real.pi*‖z‖^2

def poleHeights (i : Fin 2) (c r : ℝ) : Set ℝ :=
  if i = 0 then Ioc (c-Real.pi*r^2) c else Ico c (c+Real.pi*r^2)

def poleSquare (i : Fin 2) (c t : ℝ) : ℝ :=
  if i = 0 then (c-t)/Real.pi else (t-c)/Real.pi

def poleRoot (i : Fin 2) (c t : ℝ) : ℂ := (Real.sqrt (poleSquare i c t) : ℝ)

theorem poleHeights_ordConnected (i : Fin 2) (c r : ℝ) : (poleHeights i c r).OrdConnected := by
  fin_cases i
  · change (Ioc (c-Real.pi*r^2) c).OrdConnected
    infer_instance
  · change (Ico c (c+Real.pi*r^2)).OrdConnected
    infer_instance

theorem poleSquare_bounds (i : Fin 2) (c r t : ℝ) (ht : t ∈ poleHeights i c r) :
    0 ≤ poleSquare i c t ∧ poleSquare i c t < r^2 := by
  fin_cases i
  · change c-Real.pi*r^2 < t ∧ t ≤ c at ht
    change 0 ≤ (c-t)/Real.pi ∧ (c-t)/Real.pi < r^2
    constructor
    · exact div_nonneg (sub_nonneg.mpr ht.2) Real.pi_pos.le
    · rw [div_lt_iff₀ Real.pi_pos]
      nlinarith [ht.1]
  · change c ≤ t ∧ t < c+Real.pi*r^2 at ht
    change 0 ≤ (t-c)/Real.pi ∧ (t-c)/Real.pi < r^2
    constructor
    · exact div_nonneg (sub_nonneg.mpr ht.1) Real.pi_pos.le
    · rw [div_lt_iff₀ Real.pi_pos]
      nlinarith [ht.2]

theorem poleRoot_norm_sq (i : Fin 2) (c r t : ℝ) (ht : t ∈ poleHeights i c r) :
    ‖poleRoot i c t‖^2 = poleSquare i c t := by
  unfold poleRoot
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (poleSquare_bounds i c r t ht).1

theorem poleRoot_mem_ball (i : Fin 2) (c r : ℝ) (hr : 0 < r) (t : ℝ)
    (ht : t ∈ poleHeights i c r) : poleRoot i c t ∈ ball 0 r := by
  rw [mem_ball,dist_zero_right]
  have hs := poleRoot_norm_sq i c r t ht
  have hb := (poleSquare_bounds i c r t ht).2
  nlinarith [norm_nonneg (poleRoot i c t)]

theorem poleHeight_root (i : Fin 2) (c r t : ℝ) (ht : t ∈ poleHeights i c r) :
    poleHeight i c (poleRoot i c t) = t := by
  have hs := poleRoot_norm_sq i c r t ht
  fin_cases i
  · change ‖poleRoot 0 c t‖^2 = (c-t)/Real.pi at hs
    change c-Real.pi*‖poleRoot 0 c t‖^2 = t
    rw [hs]
    have hd := div_mul_cancel₀ (c-t) Real.pi_ne_zero
    change (c-t)/Real.pi*Real.pi = c-t at hd
    change c-Real.pi*((c-t)/Real.pi) = t
    nlinarith [hd]
  · change ‖poleRoot 1 c t‖^2 = (t-c)/Real.pi at hs
    change c+Real.pi*‖poleRoot 1 c t‖^2 = t
    rw [hs]
    have hd := div_mul_cancel₀ (t-c) Real.pi_ne_zero
    change (t-c)/Real.pi*Real.pi = t-c at hd
    change c+Real.pi*((t-c)/Real.pi) = t
    nlinarith [hd]

theorem poleHeight_mem (i : Fin 2) (c r : ℝ) (hr : 0 < r) (z : ℂ) (hz : z ∈ ball 0 r) :
    poleHeight i c z ∈ poleHeights i c r := by
  have hn : ‖z‖ < r := by simpa only [mem_ball,dist_zero_right] using hz
  have hsq : ‖z‖^2 < r^2 := (sq_lt_sq₀ (norm_nonneg z) hr.le).mpr hn
  have hnn : 0 ≤ ‖z‖^2 := sq_nonneg _
  fin_cases i
  · change c-Real.pi*r^2 < c-Real.pi*‖z‖^2 ∧ c-Real.pi*‖z‖^2 ≤ c
    constructor <;> nlinarith [Real.pi_pos]
  · change c ≤ c+Real.pi*‖z‖^2 ∧ c+Real.pi*‖z‖^2 < c+Real.pi*r^2
    constructor <;> nlinarith [Real.pi_pos]

theorem poleHeight_eq_norm_eq (i : Fin 2) (c : ℝ) (z w : ℂ)
    (h : poleHeight i c z = poleHeight i c w) : ‖z‖ = ‖w‖ := by
  have hprod : Real.pi*‖z‖^2 = Real.pi*‖w‖^2 := by
    fin_cases i
    · change c-Real.pi*‖z‖^2 = c-Real.pi*‖w‖^2 at h
      linarith
    · change c+Real.pi*‖z‖^2 = c+Real.pi*‖w‖^2 at h
      linarith
  have hs : ‖z‖^2 = ‖w‖^2 := mul_left_cancel₀ Real.pi_ne_zero hprod
  exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg w)).mp hs

theorem poleRoot_continuous (i : Fin 2) (c : ℝ) : Continuous (poleRoot i c) := by
  fin_cases i
  · change Continuous (fun t : ℝ ↦ ((Real.sqrt ((c-t)/Real.pi) : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp (((continuous_const.sub continuous_id).div_const Real.pi).sqrt)
  · change Continuous (fun t : ℝ ↦ ((Real.sqrt ((t-c)/Real.pi) : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp (((continuous_id.sub continuous_const).div_const Real.pi).sqrt)

end CannasHarness.Chapter28SignedRadialHeight
