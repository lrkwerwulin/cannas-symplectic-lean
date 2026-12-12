import CannasHarness.Chapter13AlmostSymplecticNativeFiber
import CannasHarness.Chapter13RawCompatibleMetric
import CannasHarness.Chapter13SmoothMetricExhaustion

/-! # Cannas §13.1: genuine compatible almost-complex structures without closedness
The canonical tangent polar operator is defined using the actual form
and metric, then proved identical in each chart to the newly constructed
C∞ variable-metric polar representative. Metric existence is derived
from native chart cutoffs and a compact exhaustion, not supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch13AlmostSymplecticComplete
open Ch13NativeMetricOperator Ch13AlmostSymplecticCharts Ch13AlmostSymplecticNativeFiber
  Ch13RawTwoFormPairing Ch13PairingOperator Ch13PolarOperatorRoot Ch13PolarRootAlgebra
  Ch13FixedPolar Ch13VariableMetricPolar Ch13PolarMetricUniqueness
  Ch13RawCompatibleMetric Ch13SmoothMetricExhaustion
abbrev Operator (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

def conjugation {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : V ≃L[ℝ] F) (J : Operator V) : Operator F :=
  S.toContinuousLinearMap.comp (J.comp S.symm.toContinuousLinearMap)

theorem conjugation_apply {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : V ≃L[ℝ] F) (J : Operator V) (u : F) :
    conjugation S J u = S (J (S.symm u)) := rfl
/-- The underlying change-of-coordinate calculation is independent of
Hilbert bases, polar roots, and tangent-space reducibility. -/
private theorem fromHilbertCoordinate {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] F) (d : V ≃L[ℝ] V) (J : Operator V) (A : Operator F)
    (h : let S := L.symm.trans d.symm;
      S.symm.toContinuousLinearMap.comp (J.comp S.toContinuousLinearMap) = A) :
    conjugation d J = L.symm.toContinuousLinearMap.comp (A.comp L.toContinuousLinearMap) := by
  let S := L.symm.trans d.symm
  have hS (u : V) : S (L u) = d.symm u := congrArg d.symm (L.symm_apply_apply u)
  have hS' (v : V) : S.symm v = L (d v) := rfl
  apply ContinuousLinearMap.ext
  intro u
  have he : S.symm (J (S (L u))) = A (L u) :=
    DFunLike.congr_fun h (L u)
  calc
    conjugation d J u = d (J (d.symm u)) := conjugation_apply d J u
    _ = L.symm (S.symm (J (S (L u)))) := by rw [hS,hS',L.symm_apply_apply]
    _ = L.symm (A (L u)) := congrArg L.symm he

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem inChart_eq_conjugation (J : TangentEndomorphism E M) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) :
    TangentEndomorphism.inChart J p y =
      conjugation (chartDerivativeEquiv p y hy) (show Operator E from J ((chartAt E p).symm y)) := by
  let e := chartAt E p
  change (mfderiv IE IE e (e.symm y)).comp ((J (e.symm y)).comp (mfderiv IE IE e.symm y)) =
    (mfderiv IE IE e (e.symm y)).comp ((J (e.symm y)).comp (mfderiv IE IE e.symm (e (e.symm y))))
  rw [e.right_inv hy]

/-- The fixed Euclidean coding of the chart polar formula, transported
back to the actual manifold model. -/
def chartPolarModel (w : Form E M 2) (g : SmoothRiemannianMetric E M)
    (p : M) (y : E) : Operator E :=
  let L := modelEquiv (E := E)
  L.symm.toContinuousLinearMap.comp
    ((metricPolarJ (chartG g p y) (chartW w p y)).comp L.toContinuousLinearMap)

omit [T2Space M] in
private theorem nativePolarJ_transportInChart (w : Form E M 2) (hN : w.IsNondegenerate)
    (g : SmoothRiemannianMetric E M) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) :
    let S := inverseChartHilbert p y hy
    let J : Operator E := nativePolarJ w g ((chartAt E p).symm y)
    S.symm.toContinuousLinearMap.comp (J.comp S.toContinuousLinearMap) =
      metricPolarJ (chartG g p y) (chartW w p y) := by
  let S : Hilbert E ≃L[ℝ] E := inverseChartHilbert p y hy
  let q := (chartAt E p).symm y
  let G : Op (Hilbert E) := chartG g p y
  let W : Op (Hilbert E) := chartW w p y
  let J : Operator E := nativePolarJ w g q
  let P : Operator E := nativePolarP w g q
  change S.symm.toContinuousLinearMap.comp (J.comp S.toContinuousLinearMap) = metricPolarJ G W
  have hG : SymmetricPositive G := chartG_positive g p hy
  have hW : SkewOp W ∧ Function.Injective W := chartW_skew_and_injective w hN p hy
  have hg (u v : Hilbert E) :
      metricPair G u v = (g.metric q).bilinear (S u) (S v) :=
    (operatorOfBilinear_pair (chartMetricBilin g p y) u v).trans (chartMetricBilin_pair g p y hy u v)
  have hw (u v : Hilbert E) : inner ℝ (W u) v = Form.eval₂ w q (S u) (S v) :=
    (operatorOfBilinear_pair (chartSymplBilin w p y) u v).trans (chartSymplBilin_pair w p y hy u v)
  have hFiber : FiberPolar w g q J P := (nativePolar_fiber w hN g q).2.1
  exact fiberPolar_transport_unique w g q S G W hG hW.1 hW.2 hg hw J P hFiber

omit [T2Space M] in
theorem nativePolarJ_inChart (w : Form E M 2) (hN : w.IsNondegenerate) (g : SmoothRiemannianMetric E M)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    TangentEndomorphism.inChart (nativePolarJ w g) p y = chartPolarModel w g p y := by
  let L := modelEquiv (E := E)
  let d := chartDerivativeEquiv p y hy
  let J : Operator E := nativePolarJ w g ((chartAt E p).symm y)
  let A : Op (Hilbert E) := metricPolarJ (chartG g p y) (chartW w p y)
  have hChart : TangentEndomorphism.inChart (nativePolarJ w g) p y = conjugation d J :=
    inChart_eq_conjugation (nativePolarJ w g) p hy
  have h : conjugation d J = chartPolarModel w g p y :=
    fromHilbertCoordinate L d J A (nativePolarJ_transportInChart w hN g p y hy)
  exact hChart.trans h


/-- Native fully smooth almost-complex structure determined by a smooth nondegenerate
form and the book's actual smooth Riemannian metric. -/
def nativePolarComplex (w : Form E M 2) (hw : w.IsSmooth) (hN : w.IsNondegenerate) (g : SmoothRiemannianMetric E M) :
    AlmostComplexStructure E M where
  endomorphism := nativePolarJ w g
  square_neg q := (nativePolar_fiber w hN g q).1
  smooth p := by
    let L : E ≃L[ℝ] Hilbert E := modelEquiv (E := E)
    have hl : ContDiffOn ℝ ∞ (fun _ : E => L.symm.toContinuousLinearMap)
        (chartAt E p).target := contDiffOn_const
    have hr : ContDiffOn ℝ ∞ (fun _ : E => L.toContinuousLinearMap)
        (chartAt E p).target := contDiffOn_const
    have hChart : ContDiffOn ℝ ∞ (chartPolarModel w g p) (chartAt E p).target :=
      hl.clm_comp ((chartPolar_smooth w hw hN g p).clm_comp hr)
    exact hChart.congr (fun y hy => nativePolarJ_inChart w hN g p y hy)


/-- The induced metric is the actual smooth positive metric of Definition
12.5, evaluated on genuine tangent vectors, not a fiberwise-only predicate. -/
theorem nativePolarComplex_compatible (w : Form E M 2) (hw : w.IsSmooth)
    (hN : w.IsNondegenerate) (g : SmoothRiemannianMetric E M) :
    (nativePolarComplex w hw hN g).IsCompatibleWithForm w := by
  apply smoothCompatibleMetric_of_rawForm w hw (nativePolarComplex w hw hN g)
  · intro q u v
    have h := nativePolar_fiber w hN g q
    change Form.eval₂ w q u (nativePolarJ w g q v) = Form.eval₂ w q v (nativePolarJ w g q u)
    calc
      _ = (g.metric q).bilinear (nativePolarP w g q u) v := h.2.2 u v
      _ = (g.metric q).bilinear u (nativePolarP w g q v) := h.2.1.2.1 u v
      _ = (g.metric q).bilinear (nativePolarP w g q v) u := (g.metric q).symmetric _ _
      _ = _ := (h.2.2 v u).symm
  · intro q u hu
    have h := nativePolar_fiber w hN g q
    change 0 < Form.eval₂ w q u (nativePolarJ w g q u)
    exact lt_of_lt_of_eq (h.2.1.2.2.1 u hu) (h.2.2 u u).symm

/-- Exact frozen original first Remark of §13.1 (print p.74 / PDF82 b007).
No closedness, preexisting metric, chosen root, selected local compatible
J, or chart-smoothness provider is assumed. -/
theorem almostSymplecticCompatibleExists [SecondCountableTopology M] (w : Form E M 2) :
    almostSymplecticCompatibleExistsStatement w := by
  intro hw
  obtain ⟨g⟩ := smoothMetric_exists (E := E) (M := M)
  exact ⟨nativePolarComplex w hw.1 hw.2 g,nativePolarComplex_compatible w hw.1 hw.2 g⟩

end CannasHarness.Smooth.Ch13AlmostSymplecticComplete
