import CannasHarness.Chapter30ActualLiouvilleArcJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-! Independent patch measures for Definition 30.1. The basic
atlas patch structure is recovered from the exact historical
source, with its wide old dependency path replaced by the
already accepted direct actual coordinate Jacobian. No global
Liouville measure is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {m : ℕ} {M : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*m)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ M]
local notation "V" => RealCoordinates (2*m)
local notation "IV" => 𝓘(ℝ,V)
private def bookExtendLiouvilleChartInverse (p : M) : V → M := by
  classical
  exact (chartAt V p).target.piecewise (chartAt V p).symm (fun _ => p)

omit [IsManifold 𝓘(ℝ,V) ∞ M] in
private theorem bookExtendLiouvilleChartInverse_measurable (p : M) :
    Measurable (bookExtendLiouvilleChartInverse (m := m) p) := by
  classical
  exact (chartAt V p).continuousOn_symm.measurable_piecewise continuous_const.continuousOn
    (chartAt V p).open_target.measurableSet

/-- The actual reference chart density pushed into the manifold. Values
of the inverse outside the chart target are irrelevant to this measure. -/
def actualBookLocalLiouvilleChartMeasure (w : SymplecticForm V M) (p : M) : Measure M :=
  let c := chartAt V p
  Measure.map (bookExtendLiouvilleChartInverse (m := m) p)
    (((volume : Measure V).restrict c.target).withDensity
      (fun y => ENNReal.ofReal (liouvilleDensity w p y)))

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,V) ∞ M] in
private theorem actualLiouvilleChartImage_eq_preimage_restrict (p : M) (S : Set M)
    (hCS : S ⊆ (chartAt V p).source) :
    (chartAt V p) '' S = bookExtendLiouvilleChartInverse (m := m) p ⁻¹' S ∩ (chartAt V p).target := by
  classical
  let c := chartAt V p
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hy := c.map_source (hCS hx)
    refine ⟨?_,hy⟩
    change (bookExtendLiouvilleChartInverse (m := m) p) (c x) ∈ S
    rw [bookExtendLiouvilleChartInverse,piecewise_eq_of_mem _ _ _ hy,c.left_inv (hCS hx)]
    exact hx
  · rintro ⟨hy,ht⟩
    change (bookExtendLiouvilleChartInverse (m := m) p) y ∈ S at hy
    rw [bookExtendLiouvilleChartInverse,piecewise_eq_of_mem _ _ _ ht] at hy
    exact ⟨c.symm y,hy,c.right_inv ht⟩

omit [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem actual_liouville_original_chart_image_measurable (p : M) {S : Set M} (hS : MeasurableSet S)
    (hCS : S ⊆ (chartAt V p).source) : MeasurableSet ((chartAt V p) '' S) := by
  rw [actualLiouvilleChartImage_eq_preimage_restrict p S hCS]
  exact ((bookExtendLiouvilleChartInverse_measurable p) hS).inter (chartAt V p).open_target.measurableSet

theorem actualBookLocalLiouvilleChartMeasure_apply (w : SymplecticForm V M) (p : M)
    (S : Set M) (hS : MeasurableSet S) (hCS : S ⊆ (chartAt V p).source) :
    actualBookLocalLiouvilleChartMeasure w p S =
      ∫⁻ y in (chartAt V p) '' S, ENNReal.ofReal (liouvilleDensity w p y) ∂volume := by
  let g := bookExtendLiouvilleChartInverse (m := m) p
  have hg : Measurable g := bookExtendLiouvilleChartInverse_measurable p
  unfold actualBookLocalLiouvilleChartMeasure
  rw [Measure.map_apply hg hS,withDensity_apply _ (hg hS),Measure.restrict_restrict (hg hS),
    actualLiouvilleChartImage_eq_preimage_restrict p S hCS]


omit [MeasurableSpace M] [BorelSpace M] in
/-- The true standard-coordinate density transforms under an
ordinary native inverse-chart transition, without using any
global Liouville measure. -/
theorem actual_book_native_chart_liouville_jacobian (w : SymplecticForm V M)
    (p q : M) (y : V) (hy : y∈(chartAt V p).target)
    (hq : (chartAt V p).symm y∈(chartAt V q).source) :
    liouvilleDensity (n:=m) w p y =
      |LinearMap.det (fderiv ℝ ((chartAt V q)∘(chartAt V p).symm) y).toLinearMap| *
        liouvilleDensity (n:=m) w q ((chartAt V q) ((chartAt V p).symm y)) := by
  let c := chartAt V p
  have hC : ContMDiffOn IV IV ∞ c.symm c.target := contMDiffOn_chart_symm
  have h := actual_book_liouville_coordinate_jacobian w q c.symm y
    (hC.contMDiffAt (c.open_target.mem_nhds hy)) hq
  rw [book_liouville_density_standard_basis]
  exact h

/-- Actual patch compatibility on every measurable subset of
an original chart overlap. -/
theorem actual_book_liouville_chart_measure_overlap (w : SymplecticForm V M) (p q : M)
    (S : Set M) (hS : MeasurableSet S)
    (hp : S⊆(chartAt V p).source) (hq : S⊆(chartAt V q).source) :
    actualBookLocalLiouvilleChartMeasure w p S=actualBookLocalLiouvilleChartMeasure w q S := by
  let c := chartAt V p
  let d := chartAt V q
  let t : V→V := d∘c.symm
  let U := c '' S
  have hU : MeasurableSet U := actual_liouville_original_chart_image_measurable p hS hp
  have hyc (y : V) (hy : y∈U) : y∈c.target := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact c.map_source (hp hz)
  have hyd (y : V) (hy : y∈U) : c.symm y∈d.source := by
    obtain ⟨z,hz,rfl⟩ := hy
    rw [c.left_inv (hp hz)]
    exact hq hz
  have hc : ContMDiffOn IV IV ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiffOn IV IV ∞ d d.source := contMDiffOn_chart
  have hder (y : V) (hy : y∈U) : HasFDerivWithinAt t (fderiv ℝ t y) U y := by
    have H := (hd.contMDiffAt (d.open_source.mem_nhds (hyd y hy))).comp y
      (hc.contMDiffAt (c.open_target.mem_nhds (hyc y hy)))
    exact (H.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hT : InjOn t U := fun x hx y hy H => c.symm.injOn (hyc x hx) (hyc y hy)
    (d.injOn (hyd x hx) (hyd y hy) H)
  have hImage : t '' U=d '' S := by
    ext v
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,congrArg d (c.left_inv (hp hz)).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨c z,⟨z,hz,rfl⟩,congrArg d (c.left_inv (hp hz))⟩
  rw [actualBookLocalLiouvilleChartMeasure_apply w p S hS hp,
    actualBookLocalLiouvilleChartMeasure_apply w q S hS hq]
  change (∫⁻ y in U, ENNReal.ofReal (liouvilleDensity w p y) ∂volume) =
    ∫⁻ y in d '' S, ENNReal.ofReal (liouvilleDensity w q y) ∂volume
  rw [←hImage,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hder hT]
  apply setLIntegral_congr_fun hU
  intro y hy
  change ENNReal.ofReal (liouvilleDensity w p y) =
    ENNReal.ofReal |LinearMap.det (fderiv ℝ t y).toLinearMap| *
      ENNReal.ofReal (liouvilleDensity w q (t y))
  rw [actual_book_native_chart_liouville_jacobian w p q y (hyc y hy) (hyd y hy),
    ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

#print axioms actualBookLocalLiouvilleChartMeasure_apply
#print axioms actual_book_native_chart_liouville_jacobian
#print axioms actual_book_liouville_chart_measure_overlap
end CannasHarness.Smooth.Ch30BookCircle
