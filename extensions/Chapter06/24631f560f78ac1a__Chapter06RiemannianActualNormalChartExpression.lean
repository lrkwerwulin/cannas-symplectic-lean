import CannasHarness.Chapter06RiemannianActualNormalOperators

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

variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)

theorem actual_metricNormalLift_in_original_quotient_chart (p x : X) (hx : x ∈ normalQuotientPatch h p)
    (a : Q) :
    fixedAmbientFrame h p x hx (nativeMetricNormalLift h G x ((actualNormalFiberChart h p x hx).symm a)) =
      chartActualMetricNormalOperator h G p x a := by
  let T := fixedAmbientFrame h p x hx
  let C := actualTangentChart p x hx.1.1
  let D := derivativeInChosenCharts (F := F) (E := E) i p x
  let b := chartGram G (i p) (extChartAt IE (i p) (i x))
  let w := fixedNormalInclusion h p a
  let v := metricNormalResidual D b w
  let K := (inducedTangentGram D b).inverse
  have hI := chartTangentMetric_invertible_on_normal_patch h G p x hx
  have hd (u : TangentSpace IF x) : D (C u) = T (mfderiv IF IE i x u) :=
    chartDerivative_intertwines_actual i h.smooth p (i p) hx.1 u
  have hN (u : TangentSpace IF x) :
      (G.metric (i x)).bilinear (T.symm v) (mfderiv IF IE i x u) = 0 := by
    have H := chartGram_in_fixedAmbientFrame h G p x hx v (D (C u))
    change b v (D (C u)) = (G.metric (i x)).bilinear (T.symm v) (T.symm (D (C u))) at H
    have hZero : b v (D (C u)) = 0 := metricNormalResidual_orthogonal hI w (C u)
    rw [hZero,hd,ContinuousLinearEquiv.symm_apply_apply] at H
    exact H.symm
  have hQ :
      (Submodule.Quotient.mk (T.symm v) : ActualNormalFiber (F := F) (E := E) i x) =
        (actualNormalFiberChart h p x hx).symm a := by
    rw [actualNormalFiberChart_symm]
    apply (Submodule.Quotient.eq (tangentImage (F := F) (E := E) i x)).2
    change (T.symm v - T.symm w) ∈ tangentImage (F := F) (E := E) i x
    let u : F := -(K (tangentMetricAdjoint D b w))
    refine ⟨C.symm u,T.injective ?_⟩
    change T (mfderiv IF IE i x (C.symm u)) = T (T.symm v - T.symm w)
    rw [← hd,ContinuousLinearEquiv.apply_symm_apply,map_sub,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    change D (-(K (tangentMetricAdjoint D b w))) = w - D (K (tangentMetricAdjoint D b w)) - w
    rw [map_neg]
    abel
  have H := nativeMetricNormalLift_unique h G x _ _ hN hQ
  change T (nativeMetricNormalLift h G x ((actualNormalFiberChart h p x hx).symm a)) = v
  rw [← H,ContinuousLinearEquiv.apply_symm_apply]

#print axioms actual_metricNormalLift_in_original_quotient_chart
end CannasHarness.Smooth.Ch06RiemannianCoordinates
