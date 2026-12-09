import CannasHarness.BookPolarNativeFiber
import CannasHarness.BookCompatibleMetricFromFiber

/-! # Cannas Proposition 12.6: canonical compatible almost complex structure
p.70 / PDF78 b009–010. A native pointwise field is identified in each actual
smooth chart by exact transport uniqueness; the resulting compatible J is
uniquely selected by the input metric. Same theorem as the monolithic draft. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.BookProp12_6

open BookCayleyTangentCharts BookCompatibleMetricFromFiber BookPolarManifoldCharts
  BookPolarPairingOperator BookPolarSquareIFT BookPolarRootSmooth BookPolarFixedMetric
  BookPolarVariableMetric BookPolarMetricUniqueness
  BookCompatibleFiberCayley BookCayleyFamily BookTwoFormLinearClassification BookSymplecticLocalGauge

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
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)

/-- The fixed Euclidean coding of the chart polar formula, transported
back to the actual manifold model. -/
def chartPolarModel (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M)
    (p : M) (y : E) : Operator E :=
  let L := modelEquiv (E := E)
  L.symm.toContinuousLinearMap.comp
    ((metricPolarJ (chartG g p y) (chartW w p y)).comp L.toContinuousLinearMap)

private theorem nativePolarJ_transportInChart (w : SymplecticForm E M)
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
  have hW : SkewOp W ∧ Function.Injective W := chartW_skew_and_injective w p hy
  have hg (u v : Hilbert E) :
      metricPair G u v = (g.metric q).bilinear (S u) (S v) :=
    (operatorOfBilinear_pair (chartMetricBilin g p y) u v).trans (chartMetricBilin_pair g p y hy u v)
  have hw (u v : Hilbert E) : inner ℝ (W u) v = Form.eval₂ w.form q (S u) (S v) :=
    (operatorOfBilinear_pair (chartSymplBilin w p y) u v).trans (chartSymplBilin_pair w p y hy u v)
  have hFiber : FiberPolar w g q J P := (nativePolar_fiber w g q).2.1
  exact fiberPolar_transport_unique w g q S G W hG hW.1 hW.2 hg hw J P hFiber

theorem nativePolarJ_inChart (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    TangentEndomorphism.inChart (nativePolarJ w g) p y = chartPolarModel w g p y := by
  let L := modelEquiv (E := E)
  let d := chartDerivativeEquiv p y hy
  let J : Operator E := nativePolarJ w g ((chartAt E p).symm y)
  let A : Op (Hilbert E) := metricPolarJ (chartG g p y) (chartW w p y)
  have hChart : TangentEndomorphism.inChart (nativePolarJ w g) p y = conjugation d J :=
    inChart_eq_conjugation (nativePolarJ w g) p hy
  have h : conjugation d J = chartPolarModel w g p y :=
    fromHilbertCoordinate L d J A (nativePolarJ_transportInChart w g p y hy)
  exact hChart.trans h

variable [T2Space M]

/-- Native fully smooth almost-complex structure determined by a symplectic
form and the book's actual smooth Riemannian metric. -/
def nativePolarComplex (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M) :
    AlmostComplexStructure E M where
  endomorphism := nativePolarJ w g
  square_neg q := (nativePolar_fiber w g q).1
  smooth p := by
    let L : E ≃L[ℝ] Hilbert E := modelEquiv (E := E)
    have hl : ContDiffOn ℝ ∞ (fun _ : E => L.symm.toContinuousLinearMap)
        (chartAt E p).target := contDiffOn_const
    have hr : ContDiffOn ℝ ∞ (fun _ : E => L.toContinuousLinearMap)
        (chartAt E p).target := contDiffOn_const
    have hChart : ContDiffOn ℝ ∞ (chartPolarModel w g p) (chartAt E p).target :=
      hl.clm_comp ((chartPolar_smooth w g p).clm_comp hr)
    exact hChart.congr (fun y hy => nativePolarJ_inChart w g p y hy)

theorem nativePolarComplex_compatible (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M) :
    (nativePolarComplex w g).IsCompatible w := by
  apply smooth_compatibility_of_fiberwise_compatibility
  intro q
  let J : E →L[ℝ] E := nativePolarJ w g q
  have h := nativePolar_fiber w g q
  change J ∈ CompatibleFiber w q
  refine ⟨h.1,?_,?_⟩
  · intro u v
    rw [h.2.2 u v,h.2.2 v u,h.2.1.2.1 u v]
    exact (g.metric q).symmetric _ _
  · intro u hu
    rw [h.2.2 u u]
    exact h.2.1.2.2.1 u hu

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem complex_eq_of_endomorphism {J K : AlmostComplexStructure E M}
    (h : J.endomorphism = K.endomorphism) : J = K := by
  cases J
  cases K
  cases h
  rfl

/-- Exact canonical book proposition, on the Hausdorff manifolds of
the source text. Also proves the stronger explicit archived factor
characterization, including its genuine smooth compatibility witness. -/
theorem proposition12_6 (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M) :
    polarCompatibleStructureStatement w g := by
  refine ⟨nativePolarComplex w g,⟨nativePolarComplex_compatible w g,?_,?_⟩,?_⟩
  · exact fun q => (nativePolar_fiber w g q).2.1.1
  · intro q
    let P := nativePolarP w g q
    have h := (nativePolar_fiber w g q).2.1
    exact ⟨P,h.2.1,h.2.2.1,h.2.2.2⟩
  · rintro J ⟨_,hO,hP⟩
    apply complex_eq_of_endomorphism
    funext q
    let Jq : E →L[ℝ] E := J.endomorphism q
    obtain ⟨P,hS,hpos,hJP⟩ := hP q
    let Pq : E →L[ℝ] E := P
    have h : FiberPolar w g q Jq Pq := ⟨hO q,hS,hpos,hJP⟩
    exact nativePolarJ_eq_of_fiberPolar w g q Jq Pq h

end CannasHarness.Smooth.BookProp12_6
