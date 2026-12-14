import CannasHarness.Chapter17ActualKodairaThurstonDeckGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The explicit coordinate realization of C² on the actual printed R⁴.
It is globally invertible, with both maps genuinely smooth over R. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

noncomputable section
open Function
open scoped ContDiff

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev KTComplex := ℂ × ℂ

/-- In the author's (x₁,x₂,y₁,y₂) order, the chosen coordinates are
ζ=y₁+iy₂ and η=x₂+i(x₁−y₁²/2). These coordinates realize the author's
existence statement; they are not written on the author's page. -/
def ktComplexCoordinates (z : Phase) : KTComplex :=
  (⟨z 2,z 3⟩,⟨z 1,z 0-(z 2)^2/2⟩)

def ktRealCoordinates (w : KTComplex) : Phase :=
  ![w.2.im+w.1.re^2/2,w.2.re,w.1.re,w.1.im]

theorem ktComplexCoordinates_formula (z : Phase) :
    ktComplexCoordinates z = ((z 2 : ℂ)+(z 3 : ℂ)*Complex.I,
      (z 1 : ℂ)+((z 0-(z 2)^2/2 : ℝ) : ℂ)*Complex.I) := by
  simp only [ktComplexCoordinates,Complex.mk_eq_add_mul_I]

theorem ktComplexCoordinates_leftInverse : LeftInverse ktRealCoordinates ktComplexCoordinates := by
  intro z
  funext i
  fin_cases i
  · change z 0 - (z 2)^2/2 + (z 2)^2/2 = z 0
    ring
  · rfl
  · rfl
  · rfl

theorem ktComplexCoordinates_rightInverse : RightInverse ktRealCoordinates ktComplexCoordinates := by
  intro w
  apply Prod.ext
  · exact Complex.ext rfl rfl
  · apply Complex.ext
    · rfl
    · change w.2.im + w.1.re^2/2 - w.1.re^2/2 = w.2.im
      ring

theorem ktComplexCoordinates_realContDiff (n : ℕ∞ω) : ContDiff ℝ n ktComplexCoordinates := by
  have hp (j : Fin 4) : ContDiff ℝ n (fun z : Phase => z j) := contDiff_apply ℝ ℝ j
  have hc (f g : Phase → ℝ) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
      ContDiff ℝ n (fun z => Complex.mk (f z) (g z)) := by
    simp only [Complex.mk_eq_add_mul_I]
    have hF : ContDiff ℝ n (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
    have hG : ContDiff ℝ n (fun z => (g z : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    exact hF.add (hG.mul contDiff_const)
  exact (hc _ _ (hp 2) (hp 3)).prodMk (hc _ _ (hp 1) ((hp 0).sub (((hp 2).pow 2).div_const 2)))

theorem ktRealCoordinates_realContDiff (n : ℕ∞ω) : ContDiff ℝ n ktRealCoordinates := by
  have hζr : ContDiff ℝ n (fun w : KTComplex => w.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have hζi : ContDiff ℝ n (fun w : KTComplex => w.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have hηr : ContDiff ℝ n (fun w : KTComplex => w.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have hηi : ContDiff ℝ n (fun w : KTComplex => w.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  apply contDiff_pi.2
  intro i
  fin_cases i
  · change ContDiff ℝ n (fun w : KTComplex => w.2.im+w.1.re^2/2)
    exact hηi.add ((hζr.pow 2).div_const 2)
  · exact hηr
  · exact hζr
  · exact hζi

def ktComplexHomeomorph : Phase ≃ₜ KTComplex where
  toFun := ktComplexCoordinates
  invFun := ktRealCoordinates
  left_inv := ktComplexCoordinates_leftInverse
  right_inv := ktComplexCoordinates_rightInverse
  continuous_toFun := (ktComplexCoordinates_realContDiff ∞).continuous
  continuous_invFun := (ktRealCoordinates_realContDiff ∞).continuous

@[simp] theorem ktComplexHomeomorph_apply (p : Phase) : ktComplexHomeomorph p = ktComplexCoordinates p := rfl
@[simp] theorem ktComplexHomeomorph_symm_apply (w : KTComplex) :
    ktComplexHomeomorph.symm w = ktRealCoordinates w := rfl

#print axioms ktComplexCoordinates_leftInverse
#print axioms ktComplexCoordinates_rightInverse
#print axioms ktComplexCoordinates_realContDiff
#print axioms ktRealCoordinates_realContDiff
#print axioms ktComplexHomeomorph

end CannasHarness.Ch17ActualKodairaThurston
