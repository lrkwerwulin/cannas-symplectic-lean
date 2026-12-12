import CannasHarness.CodexAIGCAlmostComplex
import CannasHarness.Chapter06TimeChartPushback
import CannasHarness.Chapter13MetricChartCutoff
import CannasHarness.Chapter13PairingOperator
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # The original smooth metric tests give the actual chart operator
No chart-coefficient smoothness is assumed. Compactly supported genuine
smooth tangent fields recover every inverse-chart diagonal; real
polarization recovers the mixed metric coefficients. Their true Riesz
operator is consequently C∞ in every actual chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13NativeMetricOperator
open Ch13MetricChartCutoff Ch06TimeChartPushback Ch13PairingOperator Ch13PolarOperatorRoot
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

abbrev Hilbert (E : Type*) [AddCommGroup E] [Module ℝ E] := EuclideanSpace ℝ (Fin (finrank ℝ E))
def modelEquiv : E ≃L[ℝ] Hilbert E :=
  ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv

def chartDerivativeEquiv (p : M) (y : E) (hy : y ∈ (chartAt E p).target) : E ≃L[ℝ] E :=
  (mdifferentiable_chart (I := IE) p).mfderiv ((chartAt E p).map_target hy)

def inverseChartHilbert (p : M) (y : E) (hy : y ∈ (chartAt E p).target) : Hilbert E ≃L[ℝ] E :=
  (modelEquiv (E := E)).symm.trans (chartDerivativeEquiv p y hy).symm

omit [T2Space M] in
theorem inverseChartHilbert_apply (p : M) (y : E) (hy : y ∈ (chartAt E p).target)
    (u : Hilbert E) : inverseChartHilbert p y hy u =
      mfderiv IE IE (chartAt E p).symm y ((modelEquiv (E := E)).symm u) := by
  let e := chartAt E p
  let S (z : E) : E →L[ℝ] E := mfderiv IE IE e.symm z
  let u' := (modelEquiv (E := E)).symm u
  have h₁ : inverseChartHilbert p y hy u = S (e (e.symm y)) u' := rfl
  exact h₁.trans (congrArg (fun z => S z u') (e.right_inv hy))

private def metricChartQuad (g : SmoothRiemannianMetric E M) (p : M) (u y : E) : ℝ :=
  (g.metric ((chartAt E p).symm y)).bilinear
    (mfderiv IE IE (chartAt E p).symm y u) (mfderiv IE IE (chartAt E p).symm y u)

/-- Genuine inverse-chart metric diagonals follow from the source's
smoothness tests on global native tangent fields. -/
theorem metricChartQuad_smooth (g : SmoothRiemannianMetric E M) (p : M) (u : E) :
    ContDiffOn ℝ ∞ (metricChartQuad g p u) (chartAt E p).target := by
  intro y hy
  let e := chartAt E p
  obtain ⟨β,hβ,hK,hKU,hOne⟩ := exists_contDiff_cutoff e.open_target hy
  let z (q : ℝ × E) := β q.2 • u
  have hz : ContDiff ℝ ∞ z := (hβ.comp contDiff_snd).smul contDiff_const
  have hzero : ∀ t x, x ∉ tsupport β → z (t,x) = 0 := by
    intro t x hx
    change β x • u = 0
    rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  let X : SmoothVectorField E M :=
    ⟨chartPushback p z 0,by
      have hh := chartPushback_smooth p z hz (tsupport β) hK hKU hzero
      have hi : ContMDiff IE (ModelWithCorners.prod IR IE) ∞ (fun q : M => ((0 : ℝ),q)) :=
        contMDiff_const.prodMk contMDiff_id
      exact hh.comp hi⟩
  have he : ContMDiffAt IE IE ∞ e.symm y :=
    (contMDiffOn_chart_symm y hy).contMDiffAt (e.open_target.mem_nhds hy)
  have hs := (g.smooth X).contMDiffAt.comp y he
  have hv : (fun a : E => (g.metric (e.symm a)).bilinear
      (X.atPoint (e.symm a)) (X.atPoint (e.symm a))) =ᶠ[𝓝 y] metricChartQuad g p u := by
    filter_upwards [e.open_target.mem_nhds hy,hOne] with a ha hβa
    have hX : X.atPoint (e.symm a) = mfderiv IE IE e.symm a u := by
      change chartPushback p z 0 (e.symm a) = _
      rw [chartPushback_eq z 0 (e.map_target ha),e.right_inv ha]
      change mfderiv IE IE e.symm a (β a • u) = _
      rw [hβa,one_smul]
    change (g.metric (e.symm a)).bilinear _ _ = _
    rw [hX]
    rfl
  exact (hs.contDiffAt.congr_of_eventuallyEq hv.symm).contDiffWithinAt

/-- Mixed chart metric coefficients follow by real polarization. -/
theorem metricChartEval_smooth (g : SmoothRiemannianMetric E M) (p : M) (u v : E) :
    ContDiffOn ℝ ∞ (fun y => (g.metric ((chartAt E p).symm y)).bilinear
      (mfderiv IE IE (chartAt E p).symm y u) (mfderiv IE IE (chartAt E p).symm y v))
      (chartAt E p).target := by
  have h := (((metricChartQuad_smooth g p (u+v)).sub (metricChartQuad_smooth g p u)).sub (metricChartQuad_smooth g p v)).const_smul (1 / 2 : ℝ)
  apply h.congr
  intro y _
  let q := (chartAt E p).symm y
  let D := mfderiv IE IE (chartAt E p).symm y
  change (g.metric q).bilinear (D u) (D v) =
    (1 / 2 : ℝ) • (metricChartQuad g p (u+v) y - metricChartQuad g p u y - metricChartQuad g p v y)
  simp only [metricChartQuad,map_add,LinearMap.add_apply,smul_eq_mul]
  have hsym := (g.metric q).symmetric (D u) (D v)
  change (g.metric q).bilinear (D u) (D v) = _
  linarith

/-- The actual pullback metric in a fixed Euclidean model. -/
def chartMetricBilin (g : SmoothRiemannianMetric E M) (p : M) (y : E) :
    LinearMap.BilinForm ℝ (Hilbert E) :=
  let S : Hilbert E →L[ℝ] E :=
    (mfderiv IE IE (chartAt E p).symm y).comp (modelEquiv (E := E)).symm.toContinuousLinearMap
  (g.metric ((chartAt E p).symm y)).bilinear.compl₁₂ S.toLinearMap S.toLinearMap

def chartG (g : SmoothRiemannianMetric E M) (p : M) (y : E) : Op (Hilbert E) :=
  operatorOfBilinear (chartMetricBilin g p y)

omit [T2Space M] in
theorem chartMetricBilin_pair (g : SmoothRiemannianMetric E M) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) (u v : Hilbert E) :
    chartMetricBilin g p y u v = (g.metric ((chartAt E p).symm y)).bilinear
      (inverseChartHilbert p y hy u) (inverseChartHilbert p y hy v) := by
  rw [inverseChartHilbert_apply,inverseChartHilbert_apply]
  rfl

theorem chartG_smooth (g : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (chartG g p) (chartAt E p).target := by
  apply operatorOfBilinear_contDiffOn
  intro u v
  exact metricChartEval_smooth g p ((modelEquiv (E := E)).symm u) ((modelEquiv (E := E)).symm v)

omit [T2Space M] in
theorem chartG_positive (g : SmoothRiemannianMetric E M) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) : SymmetricPositive (chartG g p y) := by
  let q := (chartAt E p).symm y
  let S := inverseChartHilbert p y hy
  apply operatorOfBilinear_positive
  · intro u v
    rw [chartMetricBilin_pair g p y hy u v,chartMetricBilin_pair g p y hy v u]
    exact (g.metric q).symmetric _ _
  · intro u hu
    rw [chartMetricBilin_pair g p y hy u u]
    exact (g.metric q).positive _ (fun hz => hu (S.injective (hz.trans S.map_zero.symm)))

end CannasHarness.Smooth.Ch13NativeMetricOperator
