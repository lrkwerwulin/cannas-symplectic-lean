import CannasHarness.Chapter27ActualHW21SymplecticMusical
import CannasHarness.Chapter27ActualHW21MovingHaarMetric
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The actual raised operator in the actual inverse coordinate chart

Both bilinear tensors are identified with their native push-pull
expressions. Smoothness of the operator comes from the true inverse
metric and the given smooth symplectic form, not from a supplied frame
of eigenvectors or a supplied smooth field of operators.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 65000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21NativePolar
open Ch06RiemannianCoordinates Ch27HW21InvariantMetric
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)

def hw21ChartInvD (p : M) (y : E) : Op E := mfderiv IM IM (extChartAt IM p).symm y

def hw21ChartD (p : M) (y : E) : Op E := mfderiv IM IM (extChartAt IM p) ((extChartAt IM p).symm y)

omit [FiniteDimensional ℝ E] in
theorem hw21ChartInvD_invertible (p : M) {y : E} (hy : y ∈ (extChartAt IM p).target) :
    (hw21ChartInvD p y).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := IM) (x := p) hy
  rw [show range IM = (univ : Set E) from by simp,mfderivWithin_univ] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem hw21ChartD_mul_invD (p : M) {y : E} (hy : y ∈ (extChartAt IM p).target) :
    hw21ChartD p y * hw21ChartInvD p y = 1 := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := IM) (x := p) hy
  rw [show range IM = (univ : Set E) from by simp,mfderivWithin_univ] at h
  exact h

/-- A true endomorphism field expressed in the manifold's own chart. -/
def hw21EndoInChart (F : M → Op E) (p : M) (y : E) : Op E :=
  hw21ChartD p y * (F ((extChartAt IM p).symm y) * hw21ChartInvD p y)

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] in
theorem hw21Chart_target (p : M) : (extChartAt IM p).target = (chartAt E p).target := by
  rw [extChartAt_target]
  simp

def hw21ChartForm (w : Form E M 2) (p : M) (y : E) : Gram E :=
  hw21FormFlat (w.inChart p y)

def hw21ChartA (G : SmoothRiemannianMetric E M) (w : Form E M 2) (p : M) (y : E) : Op E :=
  hw21Raise (chartGram G p y) (hw21ChartForm w p y)

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] in
/-- Pairing equality in the exact same ordered chart coordinates. -/
theorem hw21ChartForm_eval (w : Form E M 2) (p : M) (y u v : E) :
    hw21ChartForm w p y u v =
      hw21TangentFormFlat w ((extChartAt IM p).symm y)
        (hw21ChartInvD p y u) (hw21ChartInvD p y v) := by
  rw [hw21ChartForm,hw21TangentFormFlat,hw21FormFlat_eval,hw21FormFlat_eval]
  let d := mfderiv IM IM (chartAt E p).symm y
  have he : d ∘ (![u,v] : Fin 2 → E) = ![d u,d v] := by
    funext i
    fin_cases i <;> rfl
  change w ((chartAt E p).symm y) (d ∘ ![u,v]) = w ((chartAt E p).symm y) ![d u,d v]
  rw [he]

theorem hw21ChartGram_eval (G : SmoothRiemannianMetric E M) (p : M) {y : E}
    (hy : y ∈ (extChartAt IM p).target) (u v : E) :
    chartGram G p y u v =
      hw21TangentMetricFlat G ((extChartAt IM p).symm y)
        (hw21ChartInvD p y u) (hw21ChartInvD p y v) := by
  rw [chartGram_apply]
  dsimp only
  rw [chartFrame_eq_actual_dinverse p hy u,chartFrame_eq_actual_dinverse p hy v]
  rfl

/-- Actual inverse-chart covariance of the raised endomorphism. -/
theorem hw21ChartA_transport (G : SmoothRiemannianMetric E M) (w : Form E M 2)
    (p : M) {y : E} (hy : y ∈ (extChartAt IM p).target) :
    hw21TangentA G w ((extChartAt IM p).symm y) * hw21ChartInvD p y =
      hw21ChartInvD p y * hw21ChartA G w p y := by
  exact hw21Raise_transport (hw21MetricGram_invertible _ (chartGram_positive G p hy))
    (hw21TangentMetricFlat_invertible G _) (hw21ChartInvD p y)
    (hw21ChartInvD_invertible p hy).surjective
    (fun u v => (hw21ChartGram_eval G p hy u v).symm)
    (fun u v => (hw21ChartForm_eval w p y u v).symm)

theorem hw21TangentA_inChart (G : SmoothRiemannianMetric E M) (w : Form E M 2)
    (p : M) {y : E} (hy : y ∈ (extChartAt IM p).target) :
    hw21EndoInChart (hw21TangentA G w) p y = hw21ChartA G w p y := by
  rw [hw21EndoInChart,hw21ChartA_transport G w p hy,←mul_assoc,hw21ChartD_mul_invD p hy,one_mul]

omit [IsManifold IM ∞ M] in
theorem hw21ChartForm_contDiffOn (w : Form E M 2) (hw : w.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (hw21ChartForm w p) (extChartAt IM p).target := by
  rw [hw21Chart_target]
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  let L := ContinuousAlternatingMap.apply ℝ E ℝ (![u,v] : Fin 2 → E)
  have h := L.contDiff.comp_contDiffOn (hw p)
  exact h.congr (fun y _ => hw21FormFlat_eval (w.inChart p y) u v)

variable [T2Space M]

theorem hw21ChartA_contDiffOn (G : SmoothRiemannianMetric E M) (w : Form E M 2)
    (hw : w.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (hw21ChartA G w p) (extChartAt IM p).target := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hG : ContDiffOn ℝ ∞ (fun y => (chartGram G p y).inverse) (extChartAt IM p).target := by
    intro y hy
    exact ((hw21MetricGram_invertible _ (chartGram_positive G p hy)).contDiffAt_map_inverse
      (𝕜 := ℝ) (n := ∞)).comp_contDiffWithinAt y (chartGram_smooth G p y hy)
  exact hG.clm_comp (hw21ChartForm_contDiffOn w hw p)

theorem hw21TangentA_chartSmooth (G : SmoothRiemannianMetric E M) (w : Form E M 2)
    (hw : w.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (hw21EndoInChart (hw21TangentA G w) p) (extChartAt IM p).target :=
  (hw21ChartA_contDiffOn G w hw p).congr (fun _ hy => hw21TangentA_inChart G w p hy)

variable {K : Type} [Fintype K]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local instance hw21Atlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- The actual moving-base action intertwines the raised original form
for the actual Haar metric, with no supplied orbit representation. -/
theorem hw21TangentA_haarAction (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (G : SmoothRiemannianMetric E M) (g : T) (p : M) :
    let d : Op E := mfderiv IM IM (ψ.action g) p
    hw21TangentA (hw21HaarMetric ψ G) w.form (ψ.action g p) * d =
      d * hw21TangentA (hw21HaarMetric ψ G) w.form p := by
  let d : Op E := mfderiv IM IM (ψ.action g) p
  let H := hw21HaarMetric ψ G
  have hd : Surjective d :=
    LinearMap.injective_iff_surjective.mp (hw21ActionDerivative_injective ψ g p)
  apply hw21Raise_transport (hw21TangentMetricFlat_invertible H p)
    (hw21TangentMetricFlat_invertible H (ψ.action g p)) d hd
  · intro u v
    exact hw21HaarMetric_invariant ψ G g p u v
  · intro u v
    simp only [hw21TangentFormFlat,hw21FormFlat_eval]
    have h := congrArg (fun η : Form E M 2 => Form.eval₂ η p u v) (hψ g)
    have hv : d ∘ (![u,v] : Fin 2 → E) = ![d u,d v] := by
      funext i
      fin_cases i <;> rfl
    change w.form (ψ.action g p) (d ∘ ![u,v]) = w.form p ![u,v] at h
    rwa [hv] at h

#print axioms hw21ChartInvD_invertible
#print axioms hw21ChartForm_eval
#print axioms hw21ChartGram_eval
#print axioms hw21ChartA_transport
#print axioms hw21TangentA_chartSmooth
#print axioms hw21TangentA_haarAction
end CannasHarness.Smooth.Ch27HW21NativePolar
