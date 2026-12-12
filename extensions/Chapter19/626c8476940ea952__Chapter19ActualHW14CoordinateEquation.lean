import CannasHarness.Chapter19ActualHW14ChristoffelMatrix

/-! Literal numbered-coordinate equations for HW14 (7), including the
two genuine time derivatives of each coordinate and the full double
sum against the actual inverse-metric Christoffel coefficients. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch19HW14

open Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def koszulBilinear (g : E → Gram E) (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] Covector E where
  toFun u :=
    { toFun := fun v => koszulCovector g x u v
      map_add' := fun v z => by
        ext w
        simp only [koszulCovector_apply,map_add,add_apply]
        ring
      map_smul' := fun c v => by
        ext w
        simp only [RingHom.id_apply,koszulCovector_apply,map_smul,smul_apply,smul_eq_mul]
        ring }
  map_add' u v := by
    ext z w
    change koszulCovector g x (u+v) z w = koszulCovector g x u z w+koszulCovector g x v z w
    simp only [koszulCovector_apply,map_add,add_apply]
    ring
  map_smul' c v := by
    ext z w
    change koszulCovector g x (c • v) z w = c * koszulCovector g x v z w
    simp only [koszulCovector_apply,map_smul,smul_apply,smul_eq_mul]
    ring

variable {ι : Type*} [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

theorem actual_Christoffel_diagonal_coords (e : Module.Basis ι ℝ E) {U : Set E}
    {g : E → Gram E} {x : E} (hg : IsSmoothChartMetric U g) (hx : x ∈ U) (k : ι) (v : E) :
    e.repr (christoffel g x v v) k =
      ∑ i, ∑ j, bookChristoffelSymbol e g x k i j * e.repr v i * e.repr v j := by
  let B := koszulBilinear g x
  have hB : B v v = ∑ i, ∑ j, (e.repr v i * e.repr v j) • B (e i) (e j) := by
    let ev : (E →ₗ[ℝ] Covector E) →ₗ[ℝ] Covector E :=
      { toFun := fun L => L v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hL := congrArg (ev.comp B) (e.sum_repr v)
    simp only [map_sum,map_smul] at hL
    change (∑ i, e.repr v i • B (e i) v) = B v v at hL
    rw [← hL]
    apply Finset.sum_congr rfl
    intro i _
    have hr := congrArg (B (e i)) (e.sum_repr v)
    simp only [map_sum,map_smul] at hr
    rw [← hr,Finset.smul_sum]
    simp only [smul_smul]
  let L := (coordCovector e k).comp (g x).inverse
  change L (B v v) = _
  rw [hB]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change e.repr v i * e.repr v j * e.repr (christoffel g x (e i) (e j)) k = _
  rw [actual_ChristoffelSymbol_eq_book e hg hx]
  ring

def actualChartCoordinate (e : Module.Basis ι ℝ E) (q : ℝ → E) (i : ι) : ℝ → ℝ :=
  fun t => e.repr (q t) i

omit [Fintype ι] [DecidableEq ι] in
theorem actualChartCoordinate_deriv (e : Module.Basis ι ℝ E) {q : ℝ → E} {t : ℝ}
    (h : DifferentiableAt ℝ q t) (i : ι) :
    deriv (actualChartCoordinate e q i) t = e.repr (deriv q t) i := by
  have f := HasFDerivAt.comp_hasDerivAt t (coordCovector e i).hasFDerivAt h.hasDerivAt
  exact f.deriv

omit [Fintype ι] [DecidableEq ι] in
theorem actualChartCoordinate_second_deriv (e : Module.Basis ι ℝ E) {q : ℝ → E} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hA : DifferentiableAt ℝ (deriv q) t) (i : ι) :
    deriv (deriv (actualChartCoordinate e q i)) t = e.repr (deriv (deriv q) t) i := by
  have hE : deriv (actualChartCoordinate e q i) =ᶠ[𝓝 t] fun s => coordCovector e i (deriv q s) :=
    h.mono (fun _ hs => actualChartCoordinate_deriv e hs i)
  have f := HasFDerivAt.comp_hasDerivAt t (coordCovector e i).hasFDerivAt hA.hasDerivAt
  exact hE.deriv_eq.trans f.deriv

theorem homework14_metric_EulerLagrange_iff_printed_CoordinateEquations
    (e : Module.Basis ι ℝ E) {U : Set E} {g : E → Gram E} (hg : IsSmoothChartMetric U g)
    {q : ℝ → E} {t : ℝ} (hx : q t ∈ U)
    (hD : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hA : DifferentiableAt ℝ (deriv q) t) :
    actualMetricEulerLagrange g q t ↔ ∀ k : ι,
      deriv (deriv (actualChartCoordinate e q k)) t +
        ∑ i, ∑ j, bookChristoffelSymbol e g (q t) k i j *
          deriv (actualChartCoordinate e q i) t * deriv (actualChartCoordinate e q j) t = 0 := by
  let A := deriv (deriv q) t + christoffel g (q t) (deriv q t) (deriv q t)
  have hE (k : ι) :
      deriv (deriv (actualChartCoordinate e q k)) t +
        ∑ i, ∑ j, bookChristoffelSymbol e g (q t) k i j *
          deriv (actualChartCoordinate e q i) t * deriv (actualChartCoordinate e q j) t = e.repr A k := by
    rw [actualChartCoordinate_second_deriv e hD hA]
    simp_rw [actualChartCoordinate_deriv e hD.self_of_nhds]
    simp only [A,map_add,Finsupp.add_apply,actual_Christoffel_diagonal_coords e hg hx]
  rw [homework14_metric_EulerLagrange_iff_native_geodesic hg hx hD.self_of_nhds hA]
  constructor
  · intro h k
    rw [hE k,show A = 0 from h,map_zero,Finsupp.zero_apply]
  · intro h
    apply e.repr.injective
    ext k
    rw [map_zero,Finsupp.zero_apply,← hE k]
    exact h k

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem homework14_actual_chart_EulerLagrange_iff_printed_CoordinateEquations
    (e : Module.Basis ι ℝ E) (G : SmoothRiemannianMetric E M) (p : M)
    {q : ℝ → E} {t : ℝ} (hq : q t ∈ (extChartAt 𝓘(ℝ,E) p).target)
    (hD : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hA : DifferentiableAt ℝ (deriv q) t) :
    actualMetricEulerLagrange (chartGram G p) q t ↔ ∀ k : ι,
      deriv (deriv (actualChartCoordinate e q k)) t +
        ∑ i, ∑ j, bookChristoffelSymbol e (chartGram G p) (q t) k i j *
          deriv (actualChartCoordinate e q i) t * deriv (actualChartCoordinate e q j) t = 0 :=
  homework14_metric_EulerLagrange_iff_printed_CoordinateEquations e (actual_chart_metric G p) hq hD hA

#print axioms actual_Christoffel_diagonal_coords
#print axioms actualChartCoordinate_deriv
#print axioms actualChartCoordinate_second_deriv
#print axioms homework14_actual_chart_EulerLagrange_iff_printed_CoordinateEquations

end CannasHarness.Smooth.Ch19HW14
