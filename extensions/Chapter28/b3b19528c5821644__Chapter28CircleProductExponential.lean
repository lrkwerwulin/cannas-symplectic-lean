import CannasHarness.Chapter28CircleCalibratedExponential
import CannasHarness.Chapter28ProductCalibratedExponential

/-!
# Genuine arbitrary finite products of the standard Mathlib Circle

CirclePower n has n+1 literal Circle factors, with the ordinary standard
product topology and unchanged standard product analytic atlas. No
AddCircle quotient model or missing historical source is substituted.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CircleProductExponential
open CannasHarness.Chapter28CalibratedExponential
open CannasHarness.Chapter28CircleCalibratedExponential
open CannasHarness.Chapter28ProductCalibratedExponential
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualFullMomentMap
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact

/-- A literal iterated product of n+1 Mathlib Circles. -/
def CirclePower : ℕ → Type
  | 0 => Circle
  | n+1 => Circle × CirclePower n

/-- The original standard product tangent model. -/
def CirclePowerModel : ℕ → Type
  | 0 => CircleModel
  | n+1 => CircleModel × CirclePowerModel n

instance circlePowerCommGroup (n : ℕ) : CommGroup (CirclePower n) := by
  induction n with
  | zero => exact inferInstanceAs (CommGroup Circle)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (CommGroup (Circle × CirclePower n))

instance circlePowerTopology (n : ℕ) : TopologicalSpace (CirclePower n) := by
  induction n with
  | zero => exact inferInstanceAs (TopologicalSpace Circle)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (TopologicalSpace (Circle × CirclePower n))

instance circlePowerCompact (n : ℕ) : CompactSpace (CirclePower n) := by
  induction n with
  | zero => exact inferInstanceAs (CompactSpace Circle)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (CompactSpace (Circle × CirclePower n))

instance circlePowerModelNormed (n : ℕ) : NormedAddCommGroup (CirclePowerModel n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedAddCommGroup CircleModel)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedAddCommGroup (CircleModel × CirclePowerModel n))

instance circlePowerModelSpace (n : ℕ) : NormedSpace ℝ (CirclePowerModel n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedSpace ℝ CircleModel)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedSpace ℝ (CircleModel × CirclePowerModel n))

instance circlePowerModelFinite (n : ℕ) : FiniteDimensional ℝ (CirclePowerModel n) := by
  induction n with
  | zero => exact inferInstanceAs (FiniteDimensional ℝ CircleModel)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (FiniteDimensional ℝ (CircleModel × CirclePowerModel n))

instance circlePowerAtlas (n : ℕ) : ChartedSpace (CirclePowerModel n) (CirclePower n) := by
  induction n with
  | zero => exact inferInstanceAs (ChartedSpace CircleModel Circle)
  | succ n ih =>
    letI := ih
    exact ordinaryProductChartedSpace (D := CircleModel) (E := CirclePowerModel n)
      (G := Circle) (H := CirclePower n)

instance circlePowerLieGroup (n : ℕ) : LieGroup 𝓘(ℝ,CirclePowerModel n) ∞ (CirclePower n) := by
  induction n with
  | zero => exact inferInstanceAs (LieGroup 𝓘(ℝ,CircleModel) ∞ Circle)
  | succ n ih =>
    letI := ih
    exact ordinaryProduct_lieGroup (D := CircleModel) (E := CirclePowerModel n)
      (G := Circle) (H := CirclePower n)

/-- Actual native exponential on every positive-dimensional standard
Circle product; its original native differential at zero is identity. -/
def circlePowerCalibratedExponential : (n : ℕ) → CalibratedExponential (CirclePowerModel n) (CirclePower n)
  | 0 => circleCalibratedExponential
  | n+1 => productCalibratedExponential circleCalibratedExponential (circlePowerCalibratedExponential n)

theorem circlePower_exp_base (X : CircleModel) :
    (circlePowerCalibratedExponential 0).exp X =
      Circle.exp (2*Real.pi*unitLieCoordinate X) := rfl

theorem circlePower_exp_succ (n : ℕ) (X : CircleModel × CirclePowerModel n) :
    (circlePowerCalibratedExponential (n+1)).exp X =
      (Circle.exp (2*Real.pi*unitLieCoordinate X.1),(circlePowerCalibratedExponential n).exp X.2) := rfl

/-- Exact actual dimension, rather than an unproved n-dimensional label. -/
theorem circlePowerModel_finrank (n : ℕ) : Module.finrank ℝ (CirclePowerModel n) = n+1 := by
  induction n with
  | zero => simp [CirclePowerModel,CircleModel]
  | succ n ih =>
    change Module.finrank ℝ (CircleModel × CirclePowerModel n) = n+1+1
    rw [Module.finrank_prod,ih]
    simp [CircleModel]
    omega

/-- Native period-one direction of each actual Circle factor. -/
def periodVector : (n : ℕ) → Fin (n+1) → CirclePowerModel n
  | 0, _ => generatorModel
  | n+1, i => Fin.cases (generatorModel,0) (fun j ↦ (0,periodVector n j)) i

theorem circlePower_exp_periodVector : ∀ (n : ℕ) (i : Fin (n+1)),
    (circlePowerCalibratedExponential n).exp (periodVector n i) = 1
  | 0, _ => by
    change circleExpNative generatorModel = 1
    simpa only [zero_add,circleExpNative_zero] using circleExpNative_period_one 0
  | n+1, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (circleExpNative generatorModel,(circlePowerCalibratedExponential n).exp 0) = (1,1)
      exact Prod.ext (circlePower_exp_periodVector 0 0) (circlePowerCalibratedExponential n).zero
    · change (circleExpNative 0,(circlePowerCalibratedExponential n).exp (periodVector n j)) = (1,1)
      exact Prod.ext circleExpNative_zero (circlePower_exp_periodVector n j)

theorem circlePower_exp_add_periodVector (n : ℕ) (X : CirclePowerModel n) (i : Fin (n+1)) :
    (circlePowerCalibratedExponential n).exp (X+periodVector n i) =
      (circlePowerCalibratedExponential n).exp X := by
  rw [(circlePowerCalibratedExponential n).add,circlePower_exp_periodVector,mul_one]

end CannasHarness.Chapter28CircleProductExponential
