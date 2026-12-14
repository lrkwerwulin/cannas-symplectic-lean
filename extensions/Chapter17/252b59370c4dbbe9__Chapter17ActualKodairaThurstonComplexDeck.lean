import CannasHarness.Chapter17ActualKodairaThurstonComplexCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum

/-! Each actual printed deck map is complex-affine in the explicit
ζ,η coordinates, with the genuine complex Fréchet derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

noncomputable section
open Function
open scoped ContDiff

namespace CannasHarness.Ch17ActualKodairaThurston

def ktComplexDeck (g : Coordinates) (w : KTComplex) : KTComplex :=
  (w.1 + ⟨(g.d : ℝ),(g.c : ℝ)⟩,
    w.2 + ⟨(g.b : ℝ),(g.a : ℝ)-(g.d : ℝ)^2/2⟩ - (g.d : ℂ)*Complex.I*w.1)

theorem ktComplexDeck_formula (g : Coordinates) (w : KTComplex) :
    ktComplexDeck g w =
      (w.1+(g.d : ℂ)+(g.c : ℂ)*Complex.I,
        w.2+(g.b : ℂ)+(g.a : ℂ)*Complex.I-(g.d : ℂ)*Complex.I*w.1-((g.d : ℂ)^2/2)*Complex.I) := by
  simp only [ktComplexDeck,Complex.mk_eq_add_mul_I,Complex.ofReal_sub,Complex.ofReal_intCast,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  apply Prod.ext <;> dsimp <;> ring

/-- Complex conjugacy of the real affine normal form itself, not a
replacement group with supplied transition maps. -/
theorem ktComplexCoordinates_affineDeck (g : Coordinates) (z : Phase) :
    ktComplexCoordinates (affineDeck g z) = ktComplexDeck g (ktComplexCoordinates z) := by
  have h0 : affineDeck g z 0 = z 0+g.a := rfl
  have h1 : affineDeck g z 1 = z 1+g.b+(g.d : ℝ)*z 3 := rfl
  have h2 : affineDeck g z 2 = z 2+g.d := rfl
  have h3 : affineDeck g z 3 = z 3+g.c := rfl
  apply Prod.ext
  · apply Complex.ext <;> simp [ktComplexCoordinates,ktComplexDeck,h2,h3]
  · apply Complex.ext <;> simp [ktComplexCoordinates,ktComplexDeck,h0,h1,h2,Complex.mul_re,Complex.mul_im]
    all_goals ring

def ktComplexDeckLinear (g : Coordinates) : KTComplex →L[ℂ] KTComplex :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ ℂ -
      ((g.d : ℂ)*Complex.I) • ContinuousLinearMap.fst ℂ ℂ ℂ)

theorem ktComplexDeckLinear_apply (g : Coordinates) (v : KTComplex) :
    ktComplexDeckLinear g v = (v.1,v.2-(g.d : ℂ)*Complex.I*v.1) := rfl

private theorem ktComplexDeck_asAffine (g : Coordinates) :
    ktComplexDeck g = fun w => ktComplexDeckLinear g w +
      (⟨(g.d : ℝ),(g.c : ℝ)⟩,⟨(g.b : ℝ),(g.a : ℝ)-(g.d : ℝ)^2/2⟩) := by
  funext w
  rw [ktComplexDeckLinear_apply]
  apply Prod.ext
  · rfl
  · change w.2 + (⟨(g.b : ℝ),(g.a : ℝ)-(g.d : ℝ)^2/2⟩ : ℂ) - (g.d : ℂ)*Complex.I*w.1 =
      w.2 - (g.d : ℂ)*Complex.I*w.1 + (⟨(g.b : ℝ),(g.a : ℝ)-(g.d : ℝ)^2/2⟩ : ℂ)
    ring

/-- The true derivative is complex-linear, and its off-diagonal entry is −di. -/
theorem ktComplexDeck_hasFDerivAt (g : Coordinates) (w : KTComplex) :
    HasFDerivAt (ktComplexDeck g) (ktComplexDeckLinear g) w := by
  rw [ktComplexDeck_asAffine]
  exact (ktComplexDeckLinear g).hasFDerivAt.add_const _

theorem ktComplexDeck_fderiv (g : Coordinates) (w v : KTComplex) :
    fderiv ℂ (ktComplexDeck g) w v = (v.1,v.2-(g.d : ℂ)*Complex.I*v.1) := by
  rw [(ktComplexDeck_hasFDerivAt g w).fderiv,ktComplexDeckLinear_apply]

/-- In particular analytic (n=ω) over ℂ, not just real smooth. -/
theorem ktComplexDeck_contDiff (g : Coordinates) (n : ℕ∞ω) : ContDiff ℂ n (ktComplexDeck g) := by
  rw [ktComplexDeck_asAffine]
  exact (ktComplexDeckLinear g).contDiff.add contDiff_const

theorem ktComplexDeck_mul (g h : Coordinates) (w : KTComplex) :
    ktComplexDeck (g*h) w = ktComplexDeck g (ktComplexDeck h w) := by
  obtain ⟨z,rfl⟩ := ktComplexHomeomorph.surjective w
  simp only [ktComplexHomeomorph_apply,← ktComplexCoordinates_affineDeck,affineDeck_mul]

theorem ktComplexDeck_one (w : KTComplex) : ktComplexDeck 1 w = w := by
  obtain ⟨z,rfl⟩ := ktComplexHomeomorph.surjective w
  simp only [ktComplexHomeomorph_apply,← ktComplexCoordinates_affineDeck,affineDeck_one]

theorem ktComplexDeck_actual_inverse (g : Coordinates) (w : KTComplex) :
    ktComplexDeck g (ktComplexDeck g⁻¹ w) = w ∧ ktComplexDeck g⁻¹ (ktComplexDeck g w) = w := by
  simp only [← ktComplexDeck_mul,mul_inv_cancel,inv_mul_cancel,ktComplexDeck_one,and_self]

theorem ktComplex_printedGenerator_one (z : Phase) :
    ktComplexCoordinates (printedGenerator (0 : Fin 4) z) =
      ((ktComplexCoordinates z).1,(ktComplexCoordinates z).2+1) := by
  change ktComplexCoordinates (affineDeck ⟨0,1,0,0⟩ z) = _
  rw [ktComplexCoordinates_affineDeck,ktComplexDeck_formula]
  norm_num

theorem ktComplex_printedGenerator_two (z : Phase) :
    ktComplexCoordinates (printedGenerator (1 : Fin 4) z) =
      ((ktComplexCoordinates z).1+Complex.I,(ktComplexCoordinates z).2) := by
  change ktComplexCoordinates (affineDeck ⟨0,0,1,0⟩ z) = _
  rw [ktComplexCoordinates_affineDeck,ktComplexDeck_formula]
  norm_num

theorem ktComplex_printedGenerator_three (z : Phase) :
    ktComplexCoordinates (printedGenerator (2 : Fin 4) z) =
      ((ktComplexCoordinates z).1,(ktComplexCoordinates z).2+Complex.I) := by
  change ktComplexCoordinates (affineDeck ⟨1,0,0,0⟩ z) = _
  rw [ktComplexCoordinates_affineDeck,ktComplexDeck_formula]
  norm_num

theorem ktComplex_printedGenerator_four (z : Phase) :
    ktComplexCoordinates (printedGenerator (3 : Fin 4) z) =
      ((ktComplexCoordinates z).1+1,
        (ktComplexCoordinates z).2-Complex.I*(ktComplexCoordinates z).1-Complex.I/2) := by
  change ktComplexCoordinates (affineDeck ⟨0,0,0,1⟩ z) = _
  rw [ktComplexCoordinates_affineDeck,ktComplexDeck_formula]
  apply Prod.ext
  · norm_num
  · dsimp
    norm_num
    ring

#print axioms ktComplexDeck_formula
#print axioms ktComplexCoordinates_affineDeck
#print axioms ktComplexDeck_hasFDerivAt
#print axioms ktComplexDeck_contDiff
#print axioms ktComplexDeck_actual_inverse
#print axioms ktComplex_printedGenerator_one
#print axioms ktComplex_printedGenerator_two
#print axioms ktComplex_printedGenerator_three
#print axioms ktComplex_printedGenerator_four

end CannasHarness.Ch17ActualKodairaThurston
