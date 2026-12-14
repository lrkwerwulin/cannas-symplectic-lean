import CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Topology Complex ComplexConjugate
open scoped ContDiff

namespace CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts

open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart

def bookSphereHalfTurn (p : BookRoundSphere) : BookRoundSphere :=
  bookSpherePoint (conj (bookSphereHorizontal p)) (-bookSphereHeight p) (by
    rw [Complex.normSq_conj,neg_sq]
    exact bookSphere_coordinates_energy p)

@[simp] theorem bookSphereHalfTurn_horizontal (p : BookRoundSphere) :
    bookSphereHorizontal (bookSphereHalfTurn p) = conj (bookSphereHorizontal p) :=
  bookSpherePoint_horizontal _ _ _

@[simp] theorem bookSphereHalfTurn_height (p : BookRoundSphere) :
    bookSphereHeight (bookSphereHalfTurn p) = -bookSphereHeight p := rfl

theorem bookSphereHalfTurn_involutive : Involutive bookSphereHalfTurn := by
  intro p
  apply bookSpherePoint_eq_of_coordinates
  · simp only [bookSphereHalfTurn_horizontal,Complex.conj_conj]
  · simp only [bookSphereHalfTurn_height,neg_neg]

theorem bookSphereHalfTurn_continuous : Continuous bookSphereHalfTurn := by
  exact (bookSphereVector_continuous.comp
    ((Complex.continuous_conj.comp bookSphereHorizontal_continuous).prodMk
      bookSphereHeight_continuous.neg)).subtype_mk _

def bookSphereHalfTurnHomeo : BookRoundSphere ≃ₜ BookRoundSphere where
  toFun := bookSphereHalfTurn
  invFun := bookSphereHalfTurn
  left_inv := bookSphereHalfTurn_involutive
  right_inv := bookSphereHalfTurn_involutive
  continuous_toFun := bookSphereHalfTurn_continuous
  continuous_invFun := bookSphereHalfTurn_continuous

/-- With conjugation on the opposite coordinate, the actual
transition is complex inversion rather than conjugate inversion. -/
def bookSouthSphereChart : OpenPartialHomeomorph BookRoundSphere ℂ :=
  bookSphereHalfTurnHomeo.transOpenPartialHomeomorph bookNorthSphereChart

theorem bookSouthSphereChart_source :
    bookSouthSphereChart.source = {p | bookSphereHeight p < 1} := by
  ext p
  change (-1 < bookSphereHeight (bookSphereHalfTurn p)) ↔ bookSphereHeight p < 1
  rw [bookSphereHalfTurn_height]
  constructor <;> intro h <;> linarith

theorem bookSouthSphereChart_target : bookSouthSphereChart.target = univ := rfl

theorem bookSouthSphereChart_apply (p : BookRoundSphere) :
    bookSouthSphereChart p = conj (bookSphereHorizontal p) / ((1 - bookSphereHeight p : ℝ) : ℂ) := by
  change bookNorthSphereChart (bookSphereHalfTurn p) = _
  rw [bookNorthSphereChart_apply,bookSphereHalfTurn_horizontal,bookSphereHalfTurn_height,sub_eq_add_neg]

theorem bookSouthSphereChart_symm_apply (w : ℂ) :
    bookSouthSphereChart.symm w = bookSphereHalfTurn (bookNorthSphereInverse w) := rfl

def bookNorthSpherePole : BookRoundSphere := bookSpherePoint 0 1 (by norm_num)
def bookSouthSpherePole : BookRoundSphere := bookSpherePoint 0 (-1) (by norm_num)

theorem bookSphere_height_eq_northPole (p : BookRoundSphere) :
    bookSphereHeight p = 1 ↔ p = bookNorthSpherePole := by
  constructor
  · intro h
    have hn : Complex.normSq (bookSphereHorizontal p) = 0 := by
      have e := bookSphere_coordinates_energy p
      rw [h] at e
      linarith
    exact bookSpherePoint_eq_of_coordinates
      ((Complex.normSq_eq_zero.mp hn).trans (bookSpherePoint_horizontal 0 1 _).symm) h
  · rintro rfl
    rfl

theorem bookSphere_height_eq_southPole (p : BookRoundSphere) :
    bookSphereHeight p = -1 ↔ p = bookSouthSpherePole := by
  constructor
  · intro h
    have hn : Complex.normSq (bookSphereHorizontal p) = 0 := by
      have e := bookSphere_coordinates_energy p
      rw [h] at e
      linarith
    exact bookSpherePoint_eq_of_coordinates
      ((Complex.normSq_eq_zero.mp hn).trans (bookSpherePoint_horizontal 0 (-1) _).symm) h
  · rintro rfl
    rfl

theorem bookNorthSphereChart_omits_actual_pole :
    bookNorthSphereChart.source = {bookSouthSpherePole}ᶜ := by
  ext p
  rw [bookNorthSphereChart_source]
  change -1 < bookSphereHeight p ↔ p ≠ bookSouthSpherePole
  constructor
  · intro h he
    exact h.ne.symm ((bookSphere_height_eq_southPole p).mpr he)
  · intro hn
    exact lt_of_le_of_ne (bookSphereHeight_mem p).1
      (fun he => hn ((bookSphere_height_eq_southPole p).mp he.symm))

theorem bookSouthSphereChart_omits_actual_pole :
    bookSouthSphereChart.source = {bookNorthSpherePole}ᶜ := by
  ext p
  rw [bookSouthSphereChart_source]
  change bookSphereHeight p < 1 ↔ p ≠ bookNorthSpherePole
  constructor
  · intro h he
    exact h.ne ((bookSphere_height_eq_northPole p).mpr he)
  · intro hn
    exact lt_of_le_of_ne (bookSphereHeight_mem p).2 (fun he => hn ((bookSphere_height_eq_northPole p).mp he))

theorem bookSphere_oppositeCharts_cover (p : BookRoundSphere) :
    p ∈ bookNorthSphereChart.source ∨ p ∈ bookSouthSphereChart.source := by
  rw [bookNorthSphereChart_source,bookSouthSphereChart_source]
  change -1 < bookSphereHeight p ∨ bookSphereHeight p < 1
  by_cases h : -1 < bookSphereHeight p
  · exact Or.inl h
  · exact Or.inr (by linarith [le_of_not_gt h])

theorem bookSphere_oppositeCharts_product {p : BookRoundSphere}
    (hn : p ∈ bookNorthSphereChart.source) (hs : p ∈ bookSouthSphereChart.source) :
    bookNorthSphereChart p * bookSouthSphereChart p = 1 := by
  have h₁ : -1 < bookSphereHeight p := hn
  have h₂ : bookSphereHeight p < 1 := by
    rw [bookSouthSphereChart_source] at hs
    exact hs
  have hp : 0 < (1 + bookSphereHeight p) * (1 - bookSphereHeight p) :=
    mul_pos (by linarith) (by linarith)
  have he : Complex.normSq (bookSphereHorizontal p) =
      (1 + bookSphereHeight p) * (1 - bookSphereHeight p) := by
    nlinarith [bookSphere_coordinates_energy p]
  rw [bookNorthSphereChart_apply,bookSouthSphereChart_apply,
    div_mul_div_comm,Complex.mul_conj,← Complex.ofReal_mul,he]
  exact div_self (Complex.ofReal_ne_zero.mpr hp.ne')

theorem bookNorthSphereInverse_mem_south (w : ℂ) :
    bookNorthSphereChart.symm w ∈ bookSouthSphereChart.source ↔ w ≠ 0 := by
  rw [bookSouthSphereChart_source,bookNorthSphereChart_symm_apply]
  change bookSphereHeight (bookNorthSphereInverse w) < 1 ↔ w ≠ 0
  rw [bookNorthSphereInverse_height,bookSphereInvScale]
  have hd := bookRoundSphereDenominator_pos w
  constructor
  · intro h
    have h' : 2 / bookRoundSphereDenominator w < 2 := by linarith
    have hh := (div_lt_iff₀ hd).mp h'
    apply Complex.normSq_pos.mp
    dsimp [bookRoundSphereDenominator] at hh
    linarith
  · intro hw
    have h' : 2 / bookRoundSphereDenominator w < 2 :=
      (div_lt_iff₀ hd).mpr (by
        dsimp [bookRoundSphereDenominator]
        linarith [Complex.normSq_pos.mpr hw])
    linarith

theorem bookSouthSphereInverse_mem_north (w : ℂ) :
    bookSouthSphereChart.symm w ∈ bookNorthSphereChart.source ↔ w ≠ 0 := by
  rw [bookNorthSphereChart_source,bookSouthSphereChart_symm_apply]
  change -1 < bookSphereHeight (bookSphereHalfTurn (bookNorthSphereInverse w)) ↔ w ≠ 0
  rw [bookSphereHalfTurn_height]
  have hn := bookNorthSphereInverse_mem_south w
  rw [bookSouthSphereChart_source,bookNorthSphereChart_symm_apply] at hn
  exact (show -1 < -bookSphereHeight (bookNorthSphereInverse w) ↔
    bookSphereHeight (bookNorthSphereInverse w) < 1 from by constructor <;> intro ht <;> linarith).trans hn

theorem bookSphereNorthToSouth_source :
    (bookNorthSphereChart.symm.trans bookSouthSphereChart).source = {w : ℂ | w ≠ 0} := by
  ext w
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,bookNorthSphereChart_target]
  change (w ∈ univ ∧ bookNorthSphereChart.symm w ∈ bookSouthSphereChart.source) ↔ w ≠ 0
  exact ⟨fun h => (bookNorthSphereInverse_mem_south w).mp h.2,
    fun h => ⟨mem_univ _, (bookNorthSphereInverse_mem_south w).mpr h⟩⟩

theorem bookSphereSouthToNorth_source :
    (bookSouthSphereChart.symm.trans bookNorthSphereChart).source = {w : ℂ | w ≠ 0} := by
  ext w
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,bookSouthSphereChart_target]
  change (w ∈ univ ∧ bookSouthSphereChart.symm w ∈ bookNorthSphereChart.source) ↔ w ≠ 0
  exact ⟨fun h => (bookSouthSphereInverse_mem_north w).mp h.2,
    fun h => ⟨mem_univ _, (bookSouthSphereInverse_mem_north w).mpr h⟩⟩

theorem bookSphereNorthToSouth_inv (w : ℂ) (hw : w ≠ 0) :
    bookSouthSphereChart (bookNorthSphereChart.symm w) = w⁻¹ := by
  have ht : w ∈ bookNorthSphereChart.target := by rw [bookNorthSphereChart_target]; exact mem_univ _
  have hm := bookSphere_oppositeCharts_product (bookNorthSphereChart.map_target ht)
    ((bookNorthSphereInverse_mem_south w).mpr hw)
  rw [bookNorthSphereChart.right_inv ht] at hm
  exact mul_left_cancel₀ hw (hm.trans (mul_inv_cancel₀ hw).symm)

theorem bookSphereSouthToNorth_inv (w : ℂ) (hw : w ≠ 0) :
    bookNorthSphereChart (bookSouthSphereChart.symm w) = w⁻¹ := by
  have ht : w ∈ bookSouthSphereChart.target := by rw [bookSouthSphereChart_target]; exact mem_univ _
  have hm := bookSphere_oppositeCharts_product ((bookSouthSphereInverse_mem_north w).mpr hw)
    (bookSouthSphereChart.map_target ht)
  rw [bookSouthSphereChart.right_inv ht,mul_comm] at hm
  exact mul_left_cancel₀ hw (hm.trans (mul_inv_cancel₀ hw).symm)

theorem bookSphereNorthToSouth_holomorphic :
    DifferentiableOn ℂ (bookNorthSphereChart.symm.trans bookSouthSphereChart)
      (bookNorthSphereChart.symm.trans bookSouthSphereChart).source := by
  rw [bookSphereNorthToSouth_source]
  exact ((contDiffOn_inv (𝕜 := ℂ) (𝕜' := ℂ) (n := ∞)).differentiableOn (by simp)).congr (fun w hw => bookSphereNorthToSouth_inv w hw)

theorem bookSphereSouthToNorth_holomorphic :
    DifferentiableOn ℂ (bookSouthSphereChart.symm.trans bookNorthSphereChart)
      (bookSouthSphereChart.symm.trans bookNorthSphereChart).source := by
  rw [bookSphereSouthToNorth_source]
  exact ((contDiffOn_inv (𝕜 := ℂ) (𝕜' := ℂ) (n := ∞)).differentiableOn (by simp)).congr (fun w hw => bookSphereSouthToNorth_inv w hw)

#print axioms bookSphereHalfTurn_involutive
#print axioms bookSouthSphereChart
#print axioms bookSouthSphereChart_apply
#print axioms bookNorthSphereChart_omits_actual_pole
#print axioms bookSouthSphereChart_omits_actual_pole
#print axioms bookSphere_oppositeCharts_cover
#print axioms bookSphereNorthToSouth_source
#print axioms bookSphereSouthToNorth_source
#print axioms bookSphereNorthToSouth_inv
#print axioms bookSphereSouthToNorth_inv
#print axioms bookSphereNorthToSouth_holomorphic
#print axioms bookSphereSouthToNorth_holomorphic
end CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
