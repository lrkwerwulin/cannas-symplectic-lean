import CannasHarness.Chapter25ActualComplexUnitDiskRadialInverse
import Mathlib.Analysis.Complex.Circle

/-! Twisted complex radial ratio and its exact inverse on the literal
open unit disk. The antipodal phase is allowed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch25SU2

def phaseRatioDenom (c : Circle) (x : ℝ) : ℂ := 1+(c : ℂ)*(x : ℂ)

def phaseRatioSqDenom (c : Circle) (x : ℝ) : ℝ := 1+2*(c : ℂ).re*x+x^2

theorem phaseRatioDenom_normSq (c : Circle) (x : ℝ) :
    Complex.normSq (phaseRatioDenom c x) = phaseRatioSqDenom c x := by
  have hc := Circle.normSq_coe c
  simp only [Complex.normSq_apply] at hc
  simp only [phaseRatioDenom,phaseRatioSqDenom,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination x^2*hc

theorem phaseRatioDenom_ne_zero (c : Circle) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    phaseRatioDenom c x ≠ 0 := by
  intro h
  have he : (c : ℂ)*(x : ℂ) = -1 := by
    unfold phaseRatioDenom at h
    linear_combination h
  have hh := congrArg Complex.normSq he
  simp [Complex.normSq_mul,Complex.normSq_ofReal] at hh
  nlinarith

private theorem phaseRatioSqDenom_pos (c : Circle) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    0 < phaseRatioSqDenom c x := by
  rw [← phaseRatioDenom_normSq]
  exact lt_of_le_of_ne (Complex.normSq_nonneg _) fun h =>
    phaseRatioDenom_ne_zero c hx₀ hx₁ (Complex.normSq_eq_zero.mp h.symm)

def phaseRatioTarget (c : Circle) : Set ℂ := {s | phaseRatioSqDenom c 1*Complex.normSq s < 1}

theorem phaseRatioTarget_norm (c : Circle) (s : ℂ) :
    s ∈ phaseRatioTarget c ↔ ‖(1+(c : ℂ))*s‖ < 1 := by
  rw [← radialUnitDisk_norm]
  change phaseRatioSqDenom c 1*Complex.normSq s < 1 ↔
    Complex.normSq ((1+(c : ℂ))*s) < 1
  rw [Complex.normSq_mul,← phaseRatioDenom_normSq]
  simp [phaseRatioDenom]

def complexPhaseRatio (c : Circle) (w : ℂ) : ℂ :=
  w / phaseRatioDenom c (Complex.normSq w)

theorem complexPhaseRatio_normSq (c : Circle) (w : ℂ) :
    Complex.normSq (complexPhaseRatio c w) =
      Complex.normSq w / phaseRatioSqDenom c (Complex.normSq w) := by
  rw [complexPhaseRatio,Complex.normSq_div,phaseRatioDenom_normSq]

theorem complexPhaseRatio_mapsTo (c : Circle) :
    MapsTo (complexPhaseRatio c) radialUnitDisk (phaseRatioTarget c) := by
  intro w hw
  let x := Complex.normSq w
  have hx₁ : x < 1 := hw
  have hd := phaseRatioSqDenom_pos c (Complex.normSq_nonneg w) hx₁
  change phaseRatioSqDenom c 1 * Complex.normSq (complexPhaseRatio c w) < 1
  rw [complexPhaseRatio_normSq,← mul_div_assoc]
  apply (div_lt_iff₀ hd).mpr
  have h := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hx₁))
  change phaseRatioSqDenom c 1 * x < 1 * phaseRatioSqDenom c x
  unfold phaseRatioSqDenom
  nlinarith

theorem complexPhaseRatio_injOn (c : Circle) : InjOn (complexPhaseRatio c) radialUnitDisk := by
  intro u hu v hv h
  let x := Complex.normSq u
  let y := Complex.normSq v
  have hx : x<1 := hu
  have hy : y<1 := hv
  have he := congrArg Complex.normSq h
  rw [complexPhaseRatio_normSq,complexPhaseRatio_normSq] at he
  have hp : x*phaseRatioSqDenom c y = y*phaseRatioSqDenom c x := (div_eq_div_iff
    (ne_of_gt (phaseRatioSqDenom_pos c (Complex.normSq_nonneg u) hx))
    (ne_of_gt (phaseRatioSqDenom_pos c (Complex.normSq_nonneg v) hy))).mp he
  have hm : x*y < 1 := calc
    x*y ≤ 1*y := mul_le_mul_of_nonneg_right hx.le (Complex.normSq_nonneg v)
    _ = y := one_mul _
    _ < 1 := hy
  have hxy : x=y := by
    unfold phaseRatioSqDenom at hp
    have hh : (x-y)*(1-x*y)=0 := by linear_combination hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (ne_of_gt hm)))
  change u/phaseRatioDenom c x = v/phaseRatioDenom c y at h
  rw [← hxy] at h
  have hd : phaseRatioDenom c x ≠ 0 := phaseRatioDenom_ne_zero c (Complex.normSq_nonneg u) hx
  have he := (div_eq_iff hd).mp h
  rwa [div_mul_cancel₀ _ hd] at he

def ratioInverseA (c : Circle) (s : ℂ) : ℝ := 1-2*Complex.normSq s*(c : ℂ).re
def ratioInverseD (c : Circle) (s : ℂ) : ℝ :=
  Real.sqrt ((ratioInverseA c s)^2-4*(Complex.normSq s)^2)
def ratioInverseX (c : Circle) (s : ℂ) : ℝ := (2*Complex.normSq s)/(ratioInverseA c s+ratioInverseD c s)
def complexPhaseRatioInverse (c : Circle) (s : ℂ) : ℂ := s*phaseRatioDenom c (ratioInverseX c s)

private theorem ratioInverse_a_gt (c : Circle) {s : ℂ} (hs : s ∈ phaseRatioTarget c) :
    2*Complex.normSq s < ratioInverseA c s := by
  change phaseRatioSqDenom c 1*Complex.normSq s < 1 at hs
  unfold phaseRatioSqDenom at hs
  unfold ratioInverseA
  nlinarith

private theorem ratioInverse_denom_pos (c : Circle) {s : ℂ} (hs : s ∈ phaseRatioTarget c) :
    0 < ratioInverseA c s+ratioInverseD c s := by
  have ha := ratioInverse_a_gt c hs
  have hr := Complex.normSq_nonneg s
  have hd : 0 ≤ ratioInverseD c s := Real.sqrt_nonneg _
  linarith

private theorem ratioInverse_x_character (c : Circle) {s : ℂ} (hs : s ∈ phaseRatioTarget c) :
    0 ≤ ratioInverseX c s ∧ ratioInverseX c s < 1 ∧
    Complex.normSq (complexPhaseRatioInverse c s) = ratioInverseX c s := by
  let r := Complex.normSq s
  let a := ratioInverseA c s
  let d := ratioInverseD c s
  let x := ratioInverseX c s
  have hr : 0 ≤ r := Complex.normSq_nonneg s
  have ha : 2*r < a := ratioInverse_a_gt c hs
  have hb : 0 < a+d := ratioInverse_denom_pos c hs
  have hdisc : 0 ≤ a^2-4*r^2 := by
    have hh : 0 ≤ (a-2*r)*(a+2*r) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hd₂ : d^2 = a^2-4*r^2 := Real.sq_sqrt hdisc
  have x₀ : 0 ≤ x := div_nonneg (by linarith) hb.le
  have x₁ : x < 1 := by
    change 2*r/(a+d) < 1
    apply (div_lt_iff₀ hb).mpr
    have hd₀ : 0 ≤ d := Real.sqrt_nonneg _
    linarith
  have hquad : r*x^2-a*x+r = 0 := by
    change r*(2*r/(a+d))^2-a*(2*r/(a+d))+r = 0
    field_simp [ne_of_gt hb]
    linear_combination r*hd₂
  refine ⟨x₀,x₁,?_⟩
  rw [complexPhaseRatioInverse,Complex.normSq_mul,phaseRatioDenom_normSq]
  change r*(1+2*(c : ℂ).re*x+x^2) = x
  dsimp only [a,ratioInverseA] at hquad
  change r*x^2-(1-2*r*(c : ℂ).re)*x+r=0 at hquad
  linear_combination hquad

theorem complexPhaseRatioInverse_mapsTo (c : Circle) :
    MapsTo (complexPhaseRatioInverse c) (phaseRatioTarget c) radialUnitDisk := by
  intro s hs
  obtain ⟨_,hx,he⟩ := ratioInverse_x_character c hs
  change Complex.normSq (complexPhaseRatioInverse c s) < 1
  rw [he]
  exact hx

theorem complexPhaseRatio_right_inverse (c : Circle) {s : ℂ} (hs : s ∈ phaseRatioTarget c) :
    complexPhaseRatio c (complexPhaseRatioInverse c s) = s := by
  obtain ⟨hx₀,hx₁,hx⟩ := ratioInverse_x_character c hs
  rw [complexPhaseRatio,hx,complexPhaseRatioInverse,
    mul_div_cancel_right₀ _ (phaseRatioDenom_ne_zero c hx₀ hx₁)]

theorem complexPhaseRatio_left_inverse (c : Circle) {w : ℂ} (hw : w ∈ radialUnitDisk) :
    complexPhaseRatioInverse c (complexPhaseRatio c w) = w :=
  complexPhaseRatio_injOn c
    (complexPhaseRatioInverse_mapsTo c (complexPhaseRatio_mapsTo c hw)) hw
    (complexPhaseRatio_right_inverse c (complexPhaseRatio_mapsTo c hw))

private theorem continuous_ratio_restricted (c : Circle) :
    Continuous (fun w : ↥radialUnitDisk => complexPhaseRatio c w.val) :=
  continuous_subtype_val.div
    (continuous_const.add (continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp continuous_subtype_val))))
    (fun w => phaseRatioDenom_ne_zero c (Complex.normSq_nonneg w.val) w.property)

private theorem continuous_ratioInverse_restricted (c : Circle) :
    Continuous (fun s : ↥(phaseRatioTarget c) => complexPhaseRatioInverse c s.val) := by
  have hr : Continuous (fun s : ↥(phaseRatioTarget c) => Complex.normSq s.val) :=
    Complex.continuous_normSq.comp continuous_subtype_val
  have ha : Continuous (fun s : ↥(phaseRatioTarget c) => ratioInverseA c s.val) :=
    continuous_const.sub ((continuous_const.mul hr).mul continuous_const)
  have hd : Continuous (fun s : ↥(phaseRatioTarget c) => ratioInverseD c s.val) :=
    Real.continuous_sqrt.comp ((ha.pow 2).sub (continuous_const.mul (hr.pow 2)))
  have hx : Continuous (fun s : ↥(phaseRatioTarget c) => ratioInverseX c s.val) :=
    (continuous_const.mul hr).div (ha.add hd) (fun s =>
      ne_of_gt (ratioInverse_denom_pos c s.property))
  exact continuous_subtype_val.mul
    (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp hx)))

def complexPhaseRatioHomeomorph (c : Circle) : ↥radialUnitDisk ≃ₜ ↥(phaseRatioTarget c) where
  toFun w := ⟨complexPhaseRatio c w.val,complexPhaseRatio_mapsTo c w.property⟩
  invFun s := ⟨complexPhaseRatioInverse c s.val,complexPhaseRatioInverse_mapsTo c s.property⟩
  left_inv w := Subtype.ext (complexPhaseRatio_left_inverse c w.property)
  right_inv s := Subtype.ext (complexPhaseRatio_right_inverse c s.property)
  continuous_toFun := (continuous_ratio_restricted c).subtype_mk _
  continuous_invFun := (continuous_ratioInverse_restricted c).subtype_mk _

#print axioms phaseRatioDenom_ne_zero
#print axioms phaseRatioTarget_norm
#print axioms complexPhaseRatio_right_inverse
#print axioms complexPhaseRatioHomeomorph
end CannasHarness.Smooth.Ch25SU2
