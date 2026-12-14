import CannasHarness.Chapter29LiteralBookCylinderSphere
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Topology Complex ComplexConjugate

namespace CannasHarness.Chapter29LiteralBookRoundSphereNorthChart

open CannasHarness.Chapter29LiteralBookCylinderSphere

theorem bookSphereComponent_continuous (i : Fin 3) : Continuous (fun p : BookRoundSphere => p.val i) := by
  have h : Continuous (fun x : BookEuclidean3 => x i) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  exact h.comp continuous_subtype_val

theorem bookSphereHorizontal_continuous : Continuous bookSphereHorizontal := by
  have h0 := bookSphereComponent_continuous 0
  have h1 := bookSphereComponent_continuous 1
  have h : Continuous (fun p : BookRoundSphere => (p.val 0 : ℂ) + (p.val 1 : ℂ) * I) :=
    (Complex.continuous_ofReal.comp h0).add ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  convert h using 1
  funext p
  apply Complex.ext <;> simp [bookSphereHorizontal,Complex.mul_re,Complex.mul_im]

theorem bookSphereHeight_continuous : Continuous bookSphereHeight :=
  bookSphereComponent_continuous 2

/-- The chart centered at the north pole omits the actual south pole. -/
def bookNorthSphereDomain : Set BookRoundSphere := {p | -1 < bookSphereHeight p}

theorem bookNorthSphereDomain_open : IsOpen bookNorthSphereDomain :=
  isOpen_lt continuous_const bookSphereHeight_continuous

def bookNorthSphereCoord (p : BookRoundSphere) : ℂ :=
  bookSphereHorizontal p / ((1 + bookSphereHeight p : ℝ) : ℂ)

def bookRoundSphereDenominator (w : ℂ) : ℝ := 1 + Complex.normSq w

theorem bookRoundSphereDenominator_pos (w : ℂ) : 0 < bookRoundSphereDenominator w :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Complex.normSq_nonneg w))

def bookSphereInvScale (w : ℂ) : ℝ := 2 / bookRoundSphereDenominator w

def bookNorthSphereInverseHeight (w : ℂ) : ℝ := (1 - Complex.normSq w) / bookRoundSphereDenominator w

theorem bookNorthSphereInverse_energy (w : ℂ) :
    Complex.normSq ((bookSphereInvScale w : ℂ) * w) + bookNorthSphereInverseHeight w ^ 2 = 1 := by
  rw [Complex.normSq_mul,Complex.normSq_ofReal]
  have hd : 1 + Complex.normSq w ≠ 0 := (bookRoundSphereDenominator_pos w).ne'
  unfold bookSphereInvScale bookNorthSphereInverseHeight bookRoundSphereDenominator
  field_simp [hd]
  ring

def bookNorthSphereInverse (w : ℂ) : BookRoundSphere :=
  bookSpherePoint ((bookSphereInvScale w : ℂ) * w) (bookNorthSphereInverseHeight w)
    (bookNorthSphereInverse_energy w)

theorem bookNorthSphereInverse_horizontal (w : ℂ) :
    bookSphereHorizontal (bookNorthSphereInverse w) = (bookSphereInvScale w : ℂ) * w :=
  bookSpherePoint_horizontal _ _ _

theorem bookNorthSphereInverse_height (w : ℂ) :
    bookSphereHeight (bookNorthSphereInverse w) = bookSphereInvScale w - 1 := by
  change bookNorthSphereInverseHeight w = bookSphereInvScale w - 1
  have hd : 1 + Complex.normSq w ≠ 0 := (bookRoundSphereDenominator_pos w).ne'
  unfold bookSphereInvScale bookNorthSphereInverseHeight bookRoundSphereDenominator
  field_simp [hd]
  ring

theorem bookNorthSphereInverse_mem (w : ℂ) : bookNorthSphereInverse w ∈ bookNorthSphereDomain := by
  change -1 < bookSphereHeight (bookNorthSphereInverse w)
  rw [bookNorthSphereInverse_height]
  have hp : 0 < bookSphereInvScale w := div_pos (by norm_num) (bookRoundSphereDenominator_pos w)
  linarith

theorem bookNorthSphereCoord_denominator {p : BookRoundSphere} (hp : p ∈ bookNorthSphereDomain) :
    bookRoundSphereDenominator (bookNorthSphereCoord p) = 2/(1 + bookSphereHeight p) := by
  change -1 < bookSphereHeight p at hp
  have hd : 1 + bookSphereHeight p ≠ 0 := by linarith
  have hsq : Complex.normSq (bookSphereHorizontal p) = 1 - bookSphereHeight p ^ 2 := by
    linarith [bookSphere_coordinates_energy p]
  rw [bookRoundSphereDenominator,bookNorthSphereCoord,Complex.normSq_div,Complex.normSq_ofReal,hsq]
  field_simp [hd]
  ring

theorem bookNorthSphereCoord_scale {p : BookRoundSphere} (hp : p ∈ bookNorthSphereDomain) :
    bookSphereInvScale (bookNorthSphereCoord p) = 1 + bookSphereHeight p := by
  have hp' : -1 < bookSphereHeight p := hp
  have hd : 1 + bookSphereHeight p ≠ 0 := by linarith
  rw [bookSphereInvScale,bookNorthSphereCoord_denominator hp]
  field_simp [hd]

theorem bookNorthSphereInverse_left {p : BookRoundSphere} (hp : p ∈ bookNorthSphereDomain) :
    bookNorthSphereInverse (bookNorthSphereCoord p) = p := by
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookNorthSphereInverse_horizontal,bookNorthSphereCoord_scale hp,bookNorthSphereCoord]
    have hp' : -1 < bookSphereHeight p := hp
    have hd : ((1 + bookSphereHeight p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [mul_comm,div_mul_cancel₀ _ hd]
  · rw [bookNorthSphereInverse_height,bookNorthSphereCoord_scale hp]
    ring

theorem bookNorthSphereInverse_right (w : ℂ) :
    bookNorthSphereCoord (bookNorthSphereInverse w) = w := by
  rw [bookNorthSphereCoord,bookNorthSphereInverse_horizontal,bookNorthSphereInverse_height]
  have ee : 1 + (bookSphereInvScale w - 1) = bookSphereInvScale w := by ring
  rw [ee,mul_comm]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (by norm_num) (bookRoundSphereDenominator_pos w).ne'))

theorem bookNorthSphereCoord_continuousOn : ContinuousOn bookNorthSphereCoord bookNorthSphereDomain := by
  apply bookSphereHorizontal_continuous.continuousOn.div
    ((Complex.continuous_ofReal.comp (continuous_const.add bookSphereHeight_continuous)).continuousOn)
  intro p hp
  have hp' : -1 < bookSphereHeight p := hp
  apply Complex.ofReal_ne_zero.mpr
  change 1 + bookSphereHeight p ≠ 0
  linarith

theorem bookNorthSphereInverse_continuous : Continuous bookNorthSphereInverse := by
  have hD : Continuous bookRoundSphereDenominator := continuous_const.add Complex.continuous_normSq
  have hW : Continuous bookSphereInvScale :=
    continuous_const.div hD (fun w => (bookRoundSphereDenominator_pos w).ne')
  have hh : Continuous bookNorthSphereInverseHeight :=
    (continuous_const.sub Complex.continuous_normSq).div hD (fun w => (bookRoundSphereDenominator_pos w).ne')
  have hz : Continuous (fun w : ℂ => (bookSphereInvScale w : ℂ) * w) :=
    (Complex.continuous_ofReal.comp hW).mul continuous_id
  exact (bookSphereVector_continuous.comp (hz.prodMk hh)).subtype_mk _

def bookNorthSphereChart : OpenPartialHomeomorph BookRoundSphere ℂ where
  toPartialEquiv := {
    toFun := bookNorthSphereCoord
    invFun := bookNorthSphereInverse
    source := bookNorthSphereDomain
    target := univ
    map_source' := fun _ _ => mem_univ _
    map_target' := fun w _ => bookNorthSphereInverse_mem w
    left_inv' := fun _ hp => bookNorthSphereInverse_left hp
    right_inv' := fun w _ => bookNorthSphereInverse_right w
  }
  open_source := bookNorthSphereDomain_open
  open_target := isOpen_univ
  continuousOn_toFun := bookNorthSphereCoord_continuousOn
  continuousOn_invFun := bookNorthSphereInverse_continuous.continuousOn

theorem bookNorthSphereChart_source : bookNorthSphereChart.source = bookNorthSphereDomain := rfl
theorem bookNorthSphereChart_target : bookNorthSphereChart.target = univ := rfl

theorem bookNorthSphereChart_apply (p : BookRoundSphere) :
    bookNorthSphereChart p = bookSphereHorizontal p / ((1 + bookSphereHeight p : ℝ) : ℂ) := rfl

theorem bookNorthSphereChart_symm_apply (w : ℂ) :
    bookNorthSphereChart.symm w = bookNorthSphereInverse w := rfl

#print axioms bookSphereHorizontal_continuous
#print axioms bookSphereHeight_continuous
#print axioms bookNorthSphereInverse_energy
#print axioms bookNorthSphereInverse_left
#print axioms bookNorthSphereInverse_right
#print axioms bookNorthSphereChart
#print axioms bookNorthSphereChart_source
#print axioms bookNorthSphereChart_target
#print axioms bookNorthSphereChart_apply
#print axioms bookNorthSphereChart_symm_apply
end CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
