import CannasHarness.Chapter29LiteralBookCylinderSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Function Topology Complex ComplexConjugate
namespace CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookCylinderSphere

abbrev C2 := Fin 2 → ℂ

/-- The author's signed ambient moment for the two literal outward
normals (-1,1) of the book interval [-1,1], in w coordinates. -/
def bookAuthorAmbientMoment (w : C2) : Fin 2 → ℝ :=
  ![1 - Real.pi * Complex.normSq (w 0), 1 - Real.pi * Complex.normSq (w 1)]

/-- The actual restricted zero level: restriction of the two ambient
components to the diagonal real direction is their sum. -/
abbrev BookAuthorIntervalLevel :=
  {w : C2 // bookAuthorAmbientMoment w 0 + bookAuthorAmbientMoment w 1 = 0}

theorem bookAuthorLevel_iff_energy (w : C2) :
    bookAuthorAmbientMoment w 0 + bookAuthorAmbientMoment w 1 = 0 ↔
      Real.pi * (Complex.normSq (w 0) + Complex.normSq (w 1)) = 2 := by
  change 1 - Real.pi * Complex.normSq (w 0) +
    (1 - Real.pi * Complex.normSq (w 1)) = 0 ↔ _
  constructor <;> intro h <;> linarith

theorem bookAuthorLevel_energy (w : BookAuthorIntervalLevel) :
    Real.pi * (Complex.normSq (w.val 0) + Complex.normSq (w.val 1)) = 2 :=
  (bookAuthorLevel_iff_energy w.val).mp w.property

/-- The exact induced physical moment from the first ambient
coefficient, with no subsequent rescaling of height. -/
def bookAuthorLevelHeight (w : BookAuthorIntervalLevel) : ℝ :=
  -1 + Real.pi * Complex.normSq (w.val 0)

theorem bookAuthorLevelMoment_factor (w : BookAuthorIntervalLevel) :
    bookAuthorAmbientMoment w.val = ![-bookAuthorLevelHeight w,bookAuthorLevelHeight w] := by
  funext i
  fin_cases i
  · change 1 - Real.pi * Complex.normSq (w.val 0) = -bookAuthorLevelHeight w
    unfold bookAuthorLevelHeight
    ring
  · change 1 - Real.pi * Complex.normSq (w.val 1) = bookAuthorLevelHeight w
    unfold bookAuthorLevelHeight
    linarith [bookAuthorLevel_energy w]

theorem bookAuthorLevelHeight_mem (w : BookAuthorIntervalLevel) :
    bookAuthorLevelHeight w ∈ Icc (-1 : ℝ) 1 := by
  have h₀ := mul_nonneg Real.pi_pos.le (Complex.normSq_nonneg (w.val 0))
  have h₁ := mul_nonneg Real.pi_pos.le (Complex.normSq_nonneg (w.val 1))
  change -1 ≤ -1 + Real.pi * Complex.normSq (w.val 0) ∧
    -1 + Real.pi * Complex.normSq (w.val 0) ≤ 1
  exact ⟨by linarith,by linarith [bookAuthorLevel_energy w]⟩

def bookAuthorLevelHorizontal (w : BookAuthorIntervalLevel) : ℂ :=
  (Real.pi : ℂ) * conj (w.val 0) * w.val 1

theorem bookAuthorLevelSphere_energy (w : BookAuthorIntervalLevel) :
    Complex.normSq (bookAuthorLevelHorizontal w) + bookAuthorLevelHeight w ^ 2 = 1 := by
  rw [bookAuthorLevelHorizontal,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_ofReal,Complex.normSq_conj]
  have h₀ : Real.pi * Complex.normSq (w.val 0) = 1 + bookAuthorLevelHeight w := by
    unfold bookAuthorLevelHeight
    ring
  have h₁ : Real.pi * Complex.normSq (w.val 1) = 1 - bookAuthorLevelHeight w := by
    unfold bookAuthorLevelHeight
    linarith [bookAuthorLevel_energy w]
  calc
    Real.pi * Real.pi * Complex.normSq (w.val 0) * Complex.normSq (w.val 1) +
        bookAuthorLevelHeight w ^ 2 =
      (Real.pi * Complex.normSq (w.val 0)) * (Real.pi * Complex.normSq (w.val 1)) +
        bookAuthorLevelHeight w ^ 2 := by ring
    _ = 1 := by rw [h₀,h₁]; ring

def bookAuthorLevelSphere (w : BookAuthorIntervalLevel) : BookRoundSphere :=
  bookSpherePoint (bookAuthorLevelHorizontal w) (bookAuthorLevelHeight w) (bookAuthorLevelSphere_energy w)

@[simp] theorem bookAuthorLevelSphere_height (w : BookAuthorIntervalLevel) :
    bookSphereHeight (bookAuthorLevelSphere w) = bookAuthorLevelHeight w := rfl

@[simp] theorem bookAuthorLevelSphere_horizontal (w : BookAuthorIntervalLevel) :
    bookSphereHorizontal (bookAuthorLevelSphere w) = bookAuthorLevelHorizontal w :=
  bookSpherePoint_horizontal _ _ _

theorem bookAuthorLevelSphere_continuous : Continuous bookAuthorLevelSphere := by
  have h₀ : Continuous (fun w : BookAuthorIntervalLevel => w.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have h₁ : Continuous (fun w : BookAuthorIntervalLevel => w.val 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  have hx : Continuous bookAuthorLevelHorizontal :=
    (continuous_const.mul (Complex.continuous_conj.comp h₀)).mul h₁
  have hy : Continuous bookAuthorLevelHeight :=
    continuous_const.add (continuous_const.mul (Complex.continuous_normSq.comp h₀))
  exact (bookSphereVector_continuous.comp (hx.prodMk hy)).subtype_mk _

private theorem norm_eq_of_normSq_eq {z v : ℂ} (h : Complex.normSq z = Complex.normSq v) : ‖z‖ = ‖v‖ := by
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,sq_eq_sq_iff_abs_eq_abs,
    abs_of_nonneg (norm_nonneg z),abs_of_nonneg (norm_nonneg v)] at h
  exact h

private theorem bookUnitPhase_align (z v : ℂ) (h : Complex.normSq z = Complex.normSq v) :
    ∃ u : BookUnitPhase, u.val * z = v := by
  have hnorm := norm_eq_of_normSq_eq h
  by_cases hz : z = 0
  · have hv : v = 0 := norm_eq_zero.mp (by simpa [hz] using hnorm.symm)
    exact ⟨bookPhasePoint 1 (by simp),by simp [hz,hv]⟩
  · have hn : ‖v/z‖ = 1 := by
      rw [norm_div,← hnorm,div_self (norm_ne_zero_iff.mpr hz)]
    exact ⟨bookPhasePoint (v/z) hn,div_mul_cancel₀ v hz⟩

private theorem bookPhase_mul_conj_eq_one (u : BookUnitPhase) : u.val * conj u.val = 1 := by
  rw [Complex.mul_conj,bookPhase_normSq,Complex.ofReal_one]

/-- The full diagonal relation on the author's literal w-level,
using the actual geometric unit complex multiplier. -/
def BookAuthorDiagonalRelated (w v : BookAuthorIntervalLevel) : Prop :=
  ∃ u : BookUnitPhase, ∀ i : Fin 2, u.val * w.val i = v.val i

theorem bookAuthorLevelSphere_equal_iff (w v : BookAuthorIntervalLevel) :
    bookAuthorLevelSphere w = bookAuthorLevelSphere v ↔ BookAuthorDiagonalRelated w v := by
  constructor
  · intro he
    have hHeight := congrArg bookSphereHeight he
    simp only [bookAuthorLevelSphere_height,bookAuthorLevelHeight] at hHeight
    have hn₀ : Complex.normSq (w.val 0) = Complex.normSq (v.val 0) :=
      mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hn₁ : Complex.normSq (w.val 1) = Complex.normSq (v.val 1) :=
      mul_left_cancel₀ Real.pi_ne_zero (by
        linarith [bookAuthorLevel_energy w,bookAuthorLevel_energy v,congrArg (Real.pi * ·) hn₀])
    have hH := congrArg bookSphereHorizontal he
    simp only [bookAuthorLevelSphere_horizontal,bookAuthorLevelHorizontal,mul_assoc] at hH
    have hC : conj (w.val 0) * w.val 1 = conj (v.val 0) * v.val 1 :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hH
    by_cases hz : w.val 0 = 0
    · obtain ⟨u,hu⟩ := bookUnitPhase_align (w.val 1) (v.val 1) hn₁
      have hv : v.val 0 = 0 := Complex.normSq_eq_zero.mp (by simpa [hz] using hn₀.symm)
      refine ⟨u,?_⟩
      intro i
      fin_cases i
      · simp [hz,hv]
      · exact hu
    · obtain ⟨u,hu⟩ := bookUnitPhase_align (w.val 0) (v.val 0) hn₀
      refine ⟨u,?_⟩
      intro i
      fin_cases i
      · exact hu
      · change u.val * w.val 1 = v.val 1
        apply mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hz)
        calc
          conj (w.val 0) * (u.val * w.val 1) = u.val * (conj (w.val 0) * w.val 1) := by ring
          _ = u.val * (conj (v.val 0) * v.val 1) := by rw [hC]
          _ = (u.val * conj u.val) * (conj (w.val 0) * v.val 1) := by
            rw [← hu,map_mul]
            ring
          _ = conj (w.val 0) * v.val 1 := by rw [bookPhase_mul_conj_eq_one,one_mul]
  · rintro ⟨u,hu⟩
    apply bookSpherePoint_eq_of_coordinates
    · simp only [bookAuthorLevelSphere_horizontal,bookAuthorLevelHorizontal]
      rw [← hu 0,← hu 1,map_mul]
      calc
        (Real.pi : ℂ) * conj (w.val 0) * w.val 1 =
          ((Real.pi : ℂ) * (conj u.val * u.val)) * (conj (w.val 0) * w.val 1) := by
            rw [mul_comm (conj u.val),bookPhase_mul_conj_eq_one,mul_one]
            ring
        _ = _ := by ring
    · simp only [bookAuthorLevelSphere_height,bookAuthorLevelHeight]
      rw [← hu 0,Complex.normSq_mul,bookPhase_normSq,one_mul]

#print axioms bookAuthorLevel_iff_energy
#print axioms bookAuthorLevelMoment_factor
#print axioms bookAuthorLevelHeight_mem
#print axioms bookAuthorLevelSphere_energy
#print axioms bookAuthorLevelSphere_continuous
#print axioms bookAuthorLevelSphere_equal_iff
end CannasHarness.Chapter29LiteralBookAuthorLevelSphere
