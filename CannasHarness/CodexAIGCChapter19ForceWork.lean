import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Work and conservative forces
Cannas da Silva §19.1, physical PDF 121:b007–b011. The printed work
sign is used here, without treating the subsequent minus-gradient
equation as a consequence of that sign convention. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff
open Set

namespace CannasHarness.Smooth.Ch19Work

abbrev Configuration := EuclideanSpace ℝ (Fin 3)

/-- A force field's work along a path, with the oriented interval
integral and the actual Euclidean dot product. -/
def pathWork (F : Configuration → Configuration) (γ : ℝ → Configuration)
    (a b : ℝ) : ℝ :=
  ∫ t in a..b, @inner ℝ Configuration _ (F (γ t)) (derivWithin γ (Icc a b) t)

/-- Work on positive-duration smooth paths depends only on the two
ordered endpoints, not on the path or its time interval. -/
def HasPathIndependentWork (F : Configuration → Configuration) : Prop :=
  ∀ (γ η : ℝ → Configuration) (a b c d : ℝ), a < b → c < d →
    ContDiffOn ℝ ∞ γ (Icc a b) → ContDiffOn ℝ ∞ η (Icc c d) →
    γ a = η c → γ b = η d → pathWork F γ a b = pathWork F η c d

/-- The straight path from the chosen reference point to the endpoint. -/
def straightPath (p₀ q : Configuration) (t : ℝ) : Configuration :=
  p₀ + t • (q - p₀)

/-- The printed work-from-reference potential. The sign is the sign of
work done by `F`, rather than its negative. -/
def workFromReference (F : Configuration → Configuration)
    (p₀ q : Configuration) : ℝ :=
  pathWork F (straightPath p₀ q) 0 1

/-- The straight-path construction agrees with the work along any
admissible path joining the reference point to the endpoint. -/
theorem workFromReference_eq_pathWork (F : Configuration → Configuration)
    (hF : HasPathIndependentWork F) (p₀ q : Configuration)
    (γ : ℝ → Configuration) {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hstart : γ a = p₀) (hend : γ b = q) :
    workFromReference F p₀ q = pathWork F γ a b := by
  unfold workFromReference
  refine hF (straightPath p₀ q) γ 0 1 a b zero_lt_one hab ?_ hγ ?_ ?_
  · exact (show ContDiff ℝ ∞ (straightPath p₀ q) by
      unfold straightPath
      exact contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  · simp [straightPath, hstart]
  · simp [straightPath, hend]

#print axioms pathWork
#print axioms HasPathIndependentWork
#print axioms straightPath
#print axioms workFromReference
#print axioms workFromReference_eq_pathWork
end CannasHarness.Smooth.Ch19Work
