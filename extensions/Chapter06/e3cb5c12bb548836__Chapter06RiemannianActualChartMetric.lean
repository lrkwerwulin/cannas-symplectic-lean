import CannasHarness.Chapter06RiemannianCoordinateKoszul
import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! The metric is exactly the original tangent metric evaluated against
the actual derivative of the chart inverse. Its coefficient smoothness
is proved from the book's global smooth-vector-field test. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def chartFrame (p : M) (v : E) (q : M) : TangentSpace IE q :=
  (trivializationAt E (TangentSpace IE) p).symmL ℝ q v

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem chartFrame_smoothOn (p : M) (v : E) :
    ContMDiffOn IE (IE).tangent ∞ (fun q : M => (⟨q,chartFrame p v q⟩ : TangentBundle IE M))
      (chartAt E p).source := by
  let e := trivializationAt E (TangentSpace IE) p
  change ContMDiffOn IE (IE).tangent ∞ _ e.baseSet
  apply (e.contMDiffOn_section_baseSet_iff (IB := IE) (n := ∞)).mpr
  apply contMDiffOn_const.congr
  intro q hq
  change (e ⟨q,(e.symmL ℝ q) v⟩).2 = v
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq, e.continuousLinearMapAt_symmL hq]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem chartFrame_eq_actual_dinverse (p : M) {y : E} (hy : y ∈ (extChartAt IE p).target)
    (v : E) : chartFrame p v ((extChartAt IE p).symm y) =
      mfderiv IE IE (extChartAt IE p).symm y v := by
  let c := extChartAt IE p
  have hs : c.symm y ∈ (chartAt E p).source := by simpa only [c, extChartAt_source] using c.map_target hy
  have h := TangentBundle.symmL_trivializationAt (I := IE) hs
  rw [show extChartAt IE p (c.symm y) = y from c.right_inv hy,
    show range IE = (univ : Set E) from by simp, mfderivWithin_univ] at h
  exact congrArg (fun L : E →L[ℝ] E => L v) h

/-- Global smooth test fields actually extending the fixed coordinate
field near each point. Their cutoffs have closed support in the same chart. -/
theorem exists_smoothField_eventually_eq_chartFrame (p q : M)
    (hq : q ∈ (chartAt E p).source) (v : E) :
    ∃ X : SmoothVectorField E M, X.atPoint =ᶠ[𝓝 q] chartFrame p v := by
  obtain ⟨b,_,hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := IE) q).mem_iff.mp
      ((chartAt E p).open_source.mem_nhds hq)
  let X : (z : M) → TangentSpace IE z := (b : M → ℝ) • chartFrame p v
  have hX : ContMDiff IE (IE).tangent ∞ (fun z : M => (⟨z,X z⟩ : TangentBundle IE M)) :=
    b.contMDiff.contMDiffOn.smul_section_of_tsupport (chartAt E p).open_source hb (chartFrame_smoothOn p v)
  refine ⟨⟨X,hX⟩,?_⟩
  filter_upwards [b.eventuallyEq_one] with z hz
  change b z • chartFrame p v z = chartFrame p v z
  rw [show b z = 1 from hz,one_smul]

theorem metric_chartFrame_square_smoothAt (G : SmoothRiemannianMetric E M) (p q : M)
    (hq : q ∈ (chartAt E p).source) (v : E) :
    ContMDiffAt IE IR ∞ (fun z : M => (G.metric z).bilinear (chartFrame p v z) (chartFrame p v z)) q := by
  obtain ⟨X,hX⟩ := exists_smoothField_eventually_eq_chartFrame p q hq v
  apply (G.smooth X).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hX] with z hz
  rw [← hz]

theorem metric_chartFrame_pair_smoothAt (G : SmoothRiemannianMetric E M) (p q : M)
    (hq : q ∈ (chartAt E p).source) (v w : E) :
    ContMDiffAt IE IR ∞ (fun z : M => (G.metric z).bilinear (chartFrame p v z) (chartFrame p w z)) q := by
  let H : ℝ →L[ℝ] ℝ := (1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have h := H.contMDiffAt.comp q
    (((metric_chartFrame_square_smoothAt G p q hq (v+w)).sub
      (metric_chartFrame_square_smoothAt G p q hq v)).sub
      (metric_chartFrame_square_smoothAt G p q hq w))
  apply h.congr_of_eventuallyEq
  filter_upwards with z
  change (G.metric z).bilinear (chartFrame p v z) (chartFrame p w z) =
    (1/2 : ℝ) * (((G.metric z).bilinear (chartFrame p (v+w) z) (chartFrame p (v+w) z) -
    (G.metric z).bilinear (chartFrame p v z) (chartFrame p v z)) -
    (G.metric z).bilinear (chartFrame p w z) (chartFrame p w z))
  have he : chartFrame p (v+w) z = chartFrame p v z + chartFrame p w z := map_add _ _ _
  rw [he]
  simp only [map_add,LinearMap.add_apply]
  rw [(G.metric z).symmetric (chartFrame p w z) (chartFrame p v z)]
  ring

omit [T2Space M] in
/-- Original bilinear tensor in the fixed coordinates. -/
def chartAlgebraicGram (G : SmoothRiemannianMetric E M) (p : M) (y : E) : LinearMap.BilinForm ℝ E :=
  let q := (extChartAt IE p).symm y
  let L := ((trivializationAt E (TangentSpace IE) p).symmL ℝ q).toLinearMap
  (G.metric q).bilinear.comp L L

omit [T2Space M] in
/-- The same metric as a continuous linear operator into the continuous dual. -/
def chartGram (G : SmoothRiemannianMetric E M) (p : M) (y : E) : Gram E :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] Covector E).toLinearMap.comp
      (chartAlgebraicGram G p y))

omit [T2Space M] in
theorem chartGram_apply (G : SmoothRiemannianMetric E M) (p : M) (y v w : E) :
    chartGram G p y v w =
      let q := (extChartAt IE p).symm y
      (G.metric q).bilinear (chartFrame p v q) (chartFrame p w q) := rfl

/-- Smoothness of all coefficients assembled in the operator topology,
not just scalar smoothness on separately chosen points. -/
theorem chartGram_smooth (G : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (chartGram G p) (extChartAt IE p).target := by
  let c := extChartAt IE p
  let b := Module.finBasis ℝ E
  let a : Fin (Module.finrank ℝ E) → Covector E := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let Q (i j : Fin (Module.finrank ℝ E)) : Gram E := (a i).smulRight (a j)
  have hcoeff (v w : E) :
      ContDiffOn ℝ ∞ (fun y : E => (G.metric (c.symm y)).bilinear
        (chartFrame p v (c.symm y)) (chartFrame p w (c.symm y))) c.target := by
    intro y hy
    have hqy : c.symm y ∈ (chartAt E p).source := by
      simpa only [c,extChartAt_source] using c.map_target hy
    exact ((metric_chartFrame_pair_smoothAt G p (c.symm y) hqy v w).comp_contMDiffWithinAt y
      (contMDiffOn_extChartAt_symm (I := IE) p y hy)).contDiffWithinAt
  have hsum : ContDiffOn ℝ ∞ (fun y : E =>
      ∑ i, ∑ j, ((G.metric (c.symm y)).bilinear (chartFrame p (b i) (c.symm y))
        (chartFrame p (b j) (c.symm y))) • Q i j) c.target := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    let L : ℝ →L[ℝ] Gram E := (ContinuousLinearMap.id ℝ ℝ).smulRight (Q i j)
    have hL : ContDiff ℝ ∞ (L : ℝ → Gram E) := L.contDiff
    exact hL.comp_contDiffOn (hcoeff (b i) (b j))
  apply hsum.congr
  intro y hy
  ext v w
  have hv : chartGram G p y v w = ∑ i, b.repr v i * chartGram G p y (b i) w := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  have hw (i : Fin (Module.finrank ℝ E)) : chartGram G p y (b i) w =
      ∑ j, b.repr w j * chartGram G p y (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hv]
  simp_rw [hw, Finset.mul_sum]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Q, a,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [chartGram_apply G p y (b i) (b j)]
  dsimp only [c]
  ring

omit [T2Space M] in
theorem chartGram_positive (G : SmoothRiemannianMetric E M) (p : M)
    {y : E} (hy : y ∈ (extChartAt IE p).target) (v : E) (hv : v ≠ 0) :
    0 < chartGram G p y v v := by
  let c := extChartAt IE p
  let q := c.symm y
  let e := trivializationAt E (TangentSpace IE) p
  have hq : q ∈ e.baseSet := by simpa only [e,TangentBundle.trivializationAt_baseSet,← extChartAt_source IE] using c.map_target hy
  have hn : chartFrame p v q ≠ 0 := by
    intro h
    have he := e.continuousLinearMapAt_symmL (R := ℝ) hq v
    change e.continuousLinearMapAt ℝ q (chartFrame p v q) = v at he
    rw [h,map_zero] at he
    exact hv he.symm
  rw [chartGram_apply]
  exact (G.metric q).positive _ hn

/-- No coefficient family, chart orthogonality, or connection is supplied. -/
theorem actual_chart_metric (G : SmoothRiemannianMetric E M) (p : M) :
    IsSmoothChartMetric (extChartAt IE p).target (chartGram G p) := by
  refine ⟨isOpen_extChartAt_target p, chartGram_smooth G p, ?_,?_⟩
  · intro y _ v w
    rw [chartGram_apply,chartGram_apply]
    exact (G.metric _).symmetric _ _
  · intro y hy v hv
    exact chartGram_positive G p hy v hv

#print axioms chartFrame_eq_actual_dinverse
#print axioms exists_smoothField_eventually_eq_chartFrame
#print axioms chartGram_smooth
#print axioms actual_chart_metric

end CannasHarness.Smooth.Ch06RiemannianCoordinates
