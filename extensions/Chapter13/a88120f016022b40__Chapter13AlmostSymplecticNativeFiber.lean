import CannasHarness.Chapter13AlmostSymplecticCharts
import CannasHarness.Chapter13PolarMetricUniqueness

/-! # Canonical native tangent polar factors without closedness
New scoped reproof/adaptation of BookPolarNativeFiber. The tangent
operators are defined pointwise from the actual raw two-form and metric,
not by chart choices; their exact chart equality will be proved next. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch13AlmostSymplecticNativeFiber
open Ch13NativeMetricOperator Ch13AlmostSymplecticCharts Ch13RawTwoFormPairing
  Ch13PairingOperator Ch13PolarOperatorRoot Ch13PolarRootAlgebra Ch13FixedPolar
  Ch13VariableMetricPolar Ch13PolarMetricUniqueness
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
private def pointMetricBilin (g : SmoothRiemannianMetric E M) (q : M) :
    LinearMap.BilinForm ℝ (Hilbert E) :=
  let T : Hilbert E →ₗ[ℝ] TangentSpace IE q :=
    (modelEquiv (E := E)).symm.toLinearEquiv.toLinearMap
  (g.metric q).bilinear.compl₁₂ T T

private def pointSymplBilin (w : Form E M 2) (q : M) :
    LinearMap.BilinForm ℝ (Hilbert E) :=
  let T : Hilbert E →ₗ[ℝ] E := (modelEquiv (E := E)).symm.toLinearEquiv.toLinearMap
  (asBilinear (show TwoForm E from w q)).compl₁₂ T T

private def pointG (g : SmoothRiemannianMetric E M) (q : M) : Op (Hilbert E) :=
  operatorOfBilinear (pointMetricBilin g q)

private def pointW (w : Form E M 2) (q : M) : Op (Hilbert E) :=
  operatorOfBilinear (pointSymplBilin w q)

private theorem pointG_pair (g : SmoothRiemannianMetric E M) (q : M) (u v : Hilbert E) :
    metricPair (pointG g q) u v =
      (g.metric q).bilinear ((modelEquiv (E := E)).symm u) ((modelEquiv (E := E)).symm v) :=
  operatorOfBilinear_pair (pointMetricBilin g q) u v

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem pointW_pair (w : Form E M 2) (q : M) (u v : Hilbert E) :
    inner ℝ (pointW w q u) v = Form.eval₂ w q
      ((modelEquiv (E := E)).symm u) ((modelEquiv (E := E)).symm v) :=
  (operatorOfBilinear_pair (pointSymplBilin w q) u v).trans
    (asBilinear_apply _ _ _)

private theorem pointG_positive (g : SmoothRiemannianMetric E M) (q : M) :
    SymmetricPositive (pointG g q) := by
  refine ⟨?_,?_⟩
  · intro u v
    change inner ℝ (pointG g q u) v = inner ℝ u (pointG g q v)
    exact (pointG_pair g q u v).trans
      (((g.metric q).symmetric _ _).trans
        ((pointG_pair g q v u).symm.trans (real_inner_comm _ _)))
  · intro u hu
    change 0 < metricPair (pointG g q) u u
    rw [pointG_pair]
    exact (g.metric q).positive _ (fun h =>
      hu ((modelEquiv (E := E)).symm.injective (h.trans (map_zero _).symm)))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem pointW_skew_and_inj (w : Form E M 2) (hN : w.IsNondegenerate) (q : M) :
    SkewOp (pointW w q) ∧ Function.Injective (pointW w q) := by
  let L := modelEquiv (E := E)
  constructor
  · intro u v
    rw [real_inner_comm (pointW w q v) u,pointW_pair,pointW_pair]
    exact twoForm_swap (show TwoForm E from w q) (L.symm u) (L.symm v)
  · apply operatorOfBilinear_injective
    intro u h
    have hz : L.symm u = 0 := hN q (L.symm u) (fun v => by
      have hv := h (L v)
      have hE := pointW_pair w q u (L v)
      have hp := (operatorOfBilinear_pair (pointSymplBilin w q) u (L v)).symm.trans hE
      change pointSymplBilin w q u (L v) = Form.eval₂ w q (L.symm u) (L.symm (L v)) at hp
      rw [L.symm_apply_apply] at hp
      exact hp.symm.trans hv)
    exact L.symm.injective (hz.trans (map_zero _).symm)

/-- Exact fixed metric orthogonality, the positive factor, and the
signed factorization, in the original tangent fibers. -/
def FiberPolar (w : Form E M 2) (g : SmoothRiemannianMetric E M) (q : M)
    (J P : E →L[ℝ] E) : Prop :=
  (∀ u v : E, (g.metric q).bilinear (J u) (J v) = (g.metric q).bilinear u v) ∧
  (∀ u v : E, (g.metric q).bilinear (P u) v = (g.metric q).bilinear u (P v)) ∧
  (∀ u : E, u ≠ 0 → 0 < (g.metric q).bilinear (P u) u) ∧
  ∀ u v : E, (g.metric q).bilinear (J (P u)) v = Form.eval₂ w q u v

/-- The true tangent polar operator, defined pointwise without choosing
any local chart as its defining object. -/
def nativePolarJ (w : Form E M 2) (g : SmoothRiemannianMetric E M) :
    TangentEndomorphism E M := fun q =>
  let L := modelEquiv (E := E)
  let J : E →L[ℝ] E := L.symm.toContinuousLinearMap.comp
    ((metricPolarJ (pointG g q) (pointW w q)).comp L.toContinuousLinearMap)
  J

/-- The positive factor associated to the original metric in each fiber. -/
def nativePolarP (w : Form E M 2) (g : SmoothRiemannianMetric E M) (q : M) :
    E →L[ℝ] E :=
  let L := modelEquiv (E := E)
  L.symm.toContinuousLinearMap.comp ((metricPolarP (pointG g q) (pointW w q)).comp L.toContinuousLinearMap)

theorem nativePolar_fiber (w : Form E M 2) (hN : w.IsNondegenerate) (g : SmoothRiemannianMetric E M) (q : M) :
    let J : E →L[ℝ] E := nativePolarJ w g q
    let P := nativePolarP w g q
    (∀ u : E, J (J u) = -u) ∧ FiberPolar w g q J P ∧
      ∀ u v : E, Form.eval₂ w q u (J v) = (g.metric q).bilinear (P u) v := by
  let L := modelEquiv (E := E)
  let G := pointG g q
  let W := pointW w q
  let J : E →L[ℝ] E := nativePolarJ w g q
  let P := nativePolarP w g q
  have h := metricPolar_spec G W (pointG_positive g q) (pointW_skew_and_inj w hN q).1
    (pointW_skew_and_inj w hN q).2
  have hj (u : E) : L (J u) = metricPolarJ G W (L u) := L.apply_symm_apply _
  have hp (u : E) : L (P u) = metricPolarP G W (L u) := L.apply_symm_apply _
  have hg (u v : E) : metricPair G (L u) (L v) = (g.metric q).bilinear u v := by
    change metricPair (pointG g q) (L u) (L v) = _
    rw [pointG_pair,L.symm_apply_apply,L.symm_apply_apply]
  have hw (u v : E) : inner ℝ (W (L u)) (L v) = Form.eval₂ w q u v := by
    change inner ℝ (pointW w q (L u)) (L v) = _
    rw [pointW_pair,L.symm_apply_apply,L.symm_apply_apply]
  refine ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩
  · intro u
    change J (J u) = -u
    apply L.injective
    rw [hj,hj,h.1,map_neg]
  · intro u v
    change (g.metric q).bilinear (J u) (J v) = (g.metric q).bilinear u v
    rw [← hg (J u) (J v),← hg u v,hj,hj]
    exact h.2.1 _ _
  · intro u v
    change (g.metric q).bilinear (P u) v = (g.metric q).bilinear u (P v)
    rw [← hg (P u) v,← hg u (P v),hp,hp]
    exact h.2.2.1 _ _
  · intro u hu
    change 0 < (g.metric q).bilinear (P u) u
    rw [← hg (P u) u,hp]
    exact h.2.2.2.1 _ (fun hz => hu (L.injective (hz.trans L.map_zero.symm)))
  · intro u v
    change (g.metric q).bilinear (J (P u)) v = Form.eval₂ w q u v
    rw [← hg (J (P u)) v,← hw u v,hj,hp]
    exact h.2.2.2.2.1 _ _
  · intro u v
    change Form.eval₂ w q u (J v) = (g.metric q).bilinear (P u) v
    rw [← hw u (J v),← hg (P u) v,hj,hp]
    exact h.2.2.2.2.2 _ _

omit [FiniteDimensional ℝ E] in
theorem fiberPolar_transport_unique (w : Form E M 2) (g : SmoothRiemannianMetric E M)
    (q : M) (S : Hilbert E ≃L[ℝ] E) (G W : Op (Hilbert E))
    (hG : SymmetricPositive G) (hW : SkewOp W) (hi : Function.Injective W)
    (hg : ∀ u v, metricPair G u v = (g.metric q).bilinear (S u) (S v))
    (hw : ∀ u v, inner ℝ (W u) v = Form.eval₂ w q (S u) (S v))
    (J P : E →L[ℝ] E) (h : FiberPolar w g q J P) :
    S.symm.toContinuousLinearMap.comp (J.comp S.toContinuousLinearMap) = metricPolarJ G W := by
  let j : Op (Hilbert E) := S.symm.toContinuousLinearMap.comp (J.comp S.toContinuousLinearMap)
  let p : Op (Hilbert E) := S.symm.toContinuousLinearMap.comp (P.comp S.toContinuousLinearMap)
  have hj (u : Hilbert E) : S (j u) = J (S u) := S.apply_symm_apply _
  have hp (u : Hilbert E) : S (p u) = P (S u) := S.apply_symm_apply _
  have ho (u v : Hilbert E) : metricPair G (j u) (j v) = metricPair G u v := by
    rw [hg,hg,hj,hj]
    exact h.1 _ _
  have hs (u v : Hilbert E) : metricPair G (p u) v = metricPair G u (p v) := by
    rw [hg,hg,hp,hp]
    exact h.2.1 _ _
  have hpos (u : Hilbert E) (hu : u ≠ 0) : 0 < metricPair G (p u) u := by
    rw [hg,hp]
    exact h.2.2.1 _ (fun hz => hu (S.injective (hz.trans S.map_zero.symm)))
  have hfact (u v : Hilbert E) : metricPair G (j (p u)) v = inner ℝ (W u) v := by
    rw [hg,hw,hj,hp]
    exact h.2.2.2 _ _
  exact (metricPolar_unique G W j p hG hW hi ho hs hpos hfact).1

/-- Uniqueness of the actual tangent operator with an orthogonal J and
the exact positive self-adjoint factor. -/
theorem nativePolarJ_eq_of_fiberPolar (w : Form E M 2) (hN : w.IsNondegenerate) (g : SmoothRiemannianMetric E M)
    (q : M) (Jq Pq : E →L[ℝ] E) (h : FiberPolar w g q Jq Pq) :
    Jq = (show E →L[ℝ] E from nativePolarJ w g q) := by
  let L := modelEquiv (E := E)
  have he := fiberPolar_transport_unique w g q L.symm (pointG g q) (pointW w q)
    (pointG_positive g q) (pointW_skew_and_inj w hN q).1 (pointW_skew_and_inj w hN q).2
    (pointG_pair g q) (pointW_pair w q) Jq Pq h
  apply ContinuousLinearMap.ext
  intro u
  have hEq := DFunLike.congr_fun he (L u)
  change L (Jq (L.symm (L u))) = metricPolarJ (pointG g q) (pointW w q) (L u) at hEq
  rw [L.symm_apply_apply] at hEq
  exact L.injective (hEq.trans (L.apply_symm_apply _).symm)


end CannasHarness.Smooth.Ch13AlmostSymplecticNativeFiber
