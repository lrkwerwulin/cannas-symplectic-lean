import CannasHarness.Chapter06RiemannianMetricNormalLinear
import CannasHarness.Chapter06RiemannianActualChartMetric
import CannasHarness.Chapter06LiteralNormalVectorBundle

/-! The original metric's orthogonal representative gives a smooth
actual lift of the literal tangent quotient bundle. Its coordinate
matrix is identified on the previously verified original atlas. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

omit [T2Space M] in
def nativeMetricGram (G : SmoothRiemannianMetric E M) (y : M) : Gram E :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] Covector E).toLinearMap.comp
      ((G.metric y).bilinear : LinearMap.BilinForm ℝ E))

omit [T2Space M] in
theorem nativeMetricGram_apply (G : SmoothRiemannianMetric E M) (y : M) (v w : E) :
    nativeMetricGram G y v w = (G.metric y).bilinear v w := rfl

variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)

include h in
omit [T2Space M] [IsManifold IF ∞ X] in
theorem nativeMetricTangentGram_invertible (x : X) :
    (inducedTangentGram (show F →L[ℝ] E from mfderiv IF IE i x) (nativeMetricGram G (i x))).IsInvertible :=
  inducedTangentGram_isInvertible _ _ (h.tangent_injective x)
    (fun v w => (G.metric (i x)).symmetric v w)
    (fun v hv => (G.metric (i x)).positive v hv)

omit [T2Space M] in
def nativeMetricNormalLift (x : X) :
    ActualNormalFiber (F := F) (E := E) i x →ₗ[ℝ] TangentSpace IE (i x) :=
  metricNormalQuotientLift (show F →L[ℝ] E from mfderiv IF IE i x) (nativeMetricGram G (i x))
    (nativeMetricTangentGram_invertible h G x)

omit [T2Space M] [IsManifold IF ∞ X] in
theorem nativeMetricNormalLift_correct (x : X) (q : ActualNormalFiber (F := F) (E := E) i x) :
    (∀ u : TangentSpace IF x, (G.metric (i x)).bilinear (nativeMetricNormalLift h G x q)
      (mfderiv IF IE i x u) = 0) ∧
      (Submodule.Quotient.mk (nativeMetricNormalLift h G x q) : ActualNormalFiber (F := F) (E := E) i x) = q := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (tangentImage (F := F) (E := E) i x) q
  refine ⟨?_,?_⟩
  · intro u
    exact metricNormalResidual_orthogonal (nativeMetricTangentGram_invertible h G x) v u
  · exact metricNormalResidual_same_quotient (D := (show F →L[ℝ] E from mfderiv IF IE i x))
      (g := nativeMetricGram G (i x)) (show E from v)

omit [T2Space M] [IsManifold IF ∞ X] in
theorem nativeMetricNormalLift_unique (x : X) (q : ActualNormalFiber (F := F) (E := E) i x)
    (v : TangentSpace IE (i x))
    (hOrt : ∀ u : TangentSpace IF x, (G.metric (i x)).bilinear v (mfderiv IF IE i x u) = 0)
    (hQ : (Submodule.Quotient.mk v : ActualNormalFiber (F := F) (E := E) i x) = q) :
    v = nativeMetricNormalLift h G x q := by
  obtain ⟨r,_,hR⟩ := metricNormal_unique_representative (nativeMetricTangentGram_invertible h G x) q
  exact (hR v ⟨hOrt,hQ⟩).trans ((hR _ (nativeMetricNormalLift_correct h G x q)).symm)

omit [T2Space M] [FiniteDimensional ℝ F] in
theorem fixedAmbientFrame_symm_chartFrame (p x : X) (hx : x ∈ normalQuotientPatch h p) (v : E) :
    (fixedAmbientFrame h p x hx).symm v = chartFrame (i p) v (i x) := by
  let e := trivializationAt E (TangentSpace IE) (i p)
  have he : i x ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet] using (show i x ∈ (chartAt E (i p)).source from hx.1.2)
  have hh := actualTangentChart_bundle (i p) (i x) hx.1.2 (chartFrame (i p) v (i x))
  change (e ⟨i x,e.symmL ℝ (i x) v⟩).2 = fixedAmbientFrame h p x hx (chartFrame (i p) v (i x)) at hh
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ he,e.continuousLinearMapAt_symmL he] at hh
  apply (fixedAmbientFrame h p x hx).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hh

omit [T2Space M] [FiniteDimensional ℝ F] in
theorem chartGram_in_fixedAmbientFrame (p x : X) (hx : x ∈ normalQuotientPatch h p) (v w : E) :
    chartGram G (i p) (extChartAt IE (i p) (i x)) v w =
      (G.metric (i x)).bilinear ((fixedAmbientFrame h p x hx).symm v)
        ((fixedAmbientFrame h p x hx).symm w) := by
  let c := extChartAt IE (i p)
  have hS : i x ∈ c.source := by simpa only [c,extChartAt_source] using (show i x ∈ (chartAt E (i p)).source from hx.1.2)
  rw [chartGram_apply]
  change (G.metric (c.symm (c (i x)))).bilinear
    (chartFrame (i p) v (c.symm (c (i x)))) (chartFrame (i p) w (c.symm (c (i x)))) = _
  rw [c.left_inv hS, fixedAmbientFrame_symm_chartFrame h p x hx v,
    fixedAmbientFrame_symm_chartFrame h p x hx w]

#print axioms nativeMetricNormalLift_correct
#print axioms chartGram_in_fixedAmbientFrame
end CannasHarness.Smooth.Ch06RiemannianCoordinates
