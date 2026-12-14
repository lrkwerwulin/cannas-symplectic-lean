import CannasHarness.Chapter25NativeTwoFormSmoothSectionDirectness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {X E W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "TwoE" => E [⋀^Fin 2]→L[ℝ] W
local notation "EndE" => E →L[ℝ] E

theorem raw_ch25_actual_unique_smooth_chart_twoform [FiniteDimensional ℝ E]
    {s : Set X} {a : X → TwoE} {P : X → EndE}
    (ha : ContDiffOn ℝ ∞ a s) (hp : ContDiffOn ℝ ∞ P s) (hP : ∀ x, (P x).comp (P x) = P x) :
    ∃! t : (X → TwoE) × (X → TwoE) × (X → TwoE),
      ContDiffOn ℝ ∞ t.1 s ∧ ContDiffOn ℝ ∞ t.2.1 s ∧ ContDiffOn ℝ ∞ t.2.2 s ∧
      (∀ x, vertTwoProjection (P x) (t.1 x) = t.1 x) ∧
      (∀ x, mixedTwoProjection (P x) (t.2.1 x) = t.2.1 x) ∧
      (∀ x, horizTwoProjection (P x) (t.2.2 x) = t.2.2 x) ∧
      ∀ x, t.1 x + t.2.1 x + t.2.2 x = a x :=
  nativeTwoForm_uniqueSmoothChartDecomposition ha hp hP

#print axioms raw_ch25_actual_unique_smooth_chart_twoform
end CannasHarness.Smooth.Ch25NativeDirectSum
