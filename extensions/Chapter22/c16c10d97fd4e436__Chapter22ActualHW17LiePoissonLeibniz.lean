import CannasHarness.Chapter22ActualHW17LieDual
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Cannas HW17 (6): the signed canonical Lie–Poisson bracket on the literal
dual of any finite-dimensional real Lie algebra. No Poisson law is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch22HW17
open scoped CannasHarness.Smooth.Ch22HW17

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
local notation "D" => Hw17LieDual L

/-- The vector corresponding to an actual differential on the dual. -/
def hw17DifferentialVector (f : D → ℝ) (ξ : D) : L :=
  (hw17ActualBidualEvaluation L).symm (fderiv ℝ f ξ)

theorem hw17DifferentialVector_pairing (f : D → ℝ) (ξ v : D) :
    v (hw17DifferentialVector L f ξ) = fderiv ℝ f ξ v :=
  hw17ActualBidualEvaluation_symm_apply L _ _

theorem hw17DifferentialVector_smooth {f : D → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hw17DifferentialVector L f) :=
  (hw17ActualBidualEvaluation L).symm.contDiff.comp (hf.fderiv_right (by simp))

/-- The printed sign: {f,g}(ξ) = ξ([dfξ,dgξ]), with the genuine bidual readout. -/
def hw17LiePoissonBracket (f g : D → ℝ) (ξ : D) : ℝ :=
  ξ ⁅hw17DifferentialVector L f ξ,hw17DifferentialVector L g ξ⁆

theorem hw17LiePoissonBracket_smooth {f g : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (hw17LiePoissonBracket L f g) := by
  have hB := ((hw17ActualLieContinuousBracket L).contDiff.comp
    (hw17DifferentialVector_smooth L hf)).clm_apply (hw17DifferentialVector_smooth L hg)
  exact contDiff_id.clm_apply hB

theorem hw17LiePoissonBracket_skew (f g : D → ℝ) (ξ : D) :
    hw17LiePoissonBracket L f g ξ = -hw17LiePoissonBracket L g f ξ := by
  unfold hw17LiePoissonBracket
  rw [← map_neg,lie_skew]

theorem hw17LiePoissonBracket_self (f : D → ℝ) :
    hw17LiePoissonBracket L f f = 0 := by
  funext ξ
  simp [hw17LiePoissonBracket]

/-- The literal HW17 (6) Leibniz law. The second-slot factors need only be
differentiable at the working point; no assumption on the first slot is used. -/
theorem homework17_6_actual_liePoisson_leibniz_at (f g h : D → ℝ) (ξ : D)
    (hg : DifferentiableAt ℝ g ξ) (hh : DifferentiableAt ℝ h ξ) :
    hw17LiePoissonBracket L f (g*h) ξ =
      g ξ * hw17LiePoissonBracket L f h ξ + h ξ * hw17LiePoissonBracket L f g ξ := by
  have hprod := (hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  have he : hw17DifferentialVector L (g*h) ξ =
      g ξ • hw17DifferentialVector L h ξ + h ξ • hw17DifferentialVector L g ξ := by
    unfold hw17DifferentialVector
    rw [hprod,map_add,map_smul,map_smul]
  unfold hw17LiePoissonBracket
  rw [he]
  simp only [lie_add,lie_smul,map_add,map_smul,smul_eq_mul]

theorem homework17_6_actual_liePoisson_leibniz (f g h : D → ℝ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    hw17LiePoissonBracket L f (g*h) =
      g * hw17LiePoissonBracket L f h + h * hw17LiePoissonBracket L f g := by
  funext ξ
  exact homework17_6_actual_liePoisson_leibniz_at L f g h ξ
    (hg.differentiable (by simp) ξ) (hh.differentiable (by simp) ξ)

/-- The actual evaluation linear function on the dual. -/
def hw17LinearEvaluationFunction (X : L) (ξ : D) : ℝ := ξ X

theorem hw17LinearEvaluationFunction_smooth (X : L) :
    ContDiff ℝ ∞ (hw17LinearEvaluationFunction L X) :=
  (hw17ActualBidualEvaluation L X).contDiff

theorem hw17DifferentialVector_linearEvaluation (X : L) (ξ : D) :
    hw17DifferentialVector L (hw17LinearEvaluationFunction L X) ξ = X := by
  have h : fderiv ℝ (hw17LinearEvaluationFunction L X) ξ = hw17ActualBidualEvaluation L X :=
    (hw17ActualBidualEvaluation L X).hasFDerivAt.fderiv
  exact (congrArg (hw17ActualBidualEvaluation L).symm h).trans
    ((hw17ActualBidualEvaluation L).symm_apply_apply X)

theorem hw17LiePoissonBracket_linear_functions (X Y : L) :
    hw17LiePoissonBracket L (hw17LinearEvaluationFunction L X) (hw17LinearEvaluationFunction L Y) =
      hw17LinearEvaluationFunction L ⁅X,Y⁆ := by
  funext ξ
  simp only [hw17LiePoissonBracket,hw17DifferentialVector_linearEvaluation,hw17LinearEvaluationFunction]

theorem hw17LiePoissonBracket_as_directionalDifferential (f g : D → ℝ) (ξ : D) :
    hw17LiePoissonBracket L f g ξ =
      fderiv ℝ f ξ (hw17CoadjointDirection L ξ (hw17DifferentialVector L g ξ)) := by
  calc
    _ = hw17CoadjointDirection L ξ (hw17DifferentialVector L g ξ) (hw17DifferentialVector L f ξ) :=
      (hw17CoadjointDirection_apply L ξ _ _).symm
    _ = _ := hw17DifferentialVector_pairing L f ξ _

#print axioms hw17DifferentialVector_pairing
#print axioms hw17LiePoissonBracket_smooth
#print axioms hw17LiePoissonBracket_skew
#print axioms homework17_6_actual_liePoisson_leibniz
#print axioms hw17LiePoissonBracket_linear_functions
#print axioms hw17LiePoissonBracket_as_directionalDifferential
end CannasHarness.Smooth.Ch22HW17
