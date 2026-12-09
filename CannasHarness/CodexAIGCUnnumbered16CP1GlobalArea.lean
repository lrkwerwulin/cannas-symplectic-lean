import CannasHarness.CodexAIGCUnnumbered16CP1AffineArea
import CannasHarness.CodexAIGCUnnumbered16CP1ChartIntegral

/-! Homework 12 item 6, printed p. 97, PDF105:b011–b012.
An actual form-induced finite Borel measure is defined through both charts. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal
open MeasureTheory Set

namespace CannasHarness.Smooth.Ch16CP1GlobalArea

open Ch15ProjectiveCharts Ch16CP1AffineArea Ch16CP1ChartIntegral
open Ch16ProjectiveOverlap Ch16ProjectiveFSDescent Ch16LocalFSKahler
open scoped Manifold

local notation "X" => Ch15Chart 1
local notation "P" => CP 1

/-- Density of the real FS two-form in either normalized complex coordinate. -/
def complexDensity (z : ℂ) : ℝ := (((‖z‖^2+1)^2)⁻¹)

private theorem complexDensity_nonneg (z : ℂ) : 0 ≤ complexDensity z := by
  unfold complexDensity
  positivity

private theorem integral_complexDensity : (∫ z : ℂ, complexDensity z) = Real.pi := by
  calc
    _ = ∫ p : ℝ × ℝ, complexDensity (Complex.measurableEquivRealProd.symm p) :=
      (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding complexDensity).symm
    _ = Real.pi := by
      convert integral_affineDensity_plane using 1
      apply integral_congr_ae
      filter_upwards with p
      unfold complexDensity
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (((p.1 * p.1 + p.2 * p.2 + 1)^2)⁻¹) = _
      ring

/-- Lebesgue measure on the complex chart weighted by the actual form coefficient. -/
def affineArea : Measure ℂ := volume.withDensity (fun z => ENNReal.ofReal (complexDensity z))

theorem affineArea_univ : affineArea univ = ENNReal.ofReal Real.pi := by
  rw [affineArea, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall complexDensity_nonneg),
    integral_complexDensity]
  by_contra h
  have hh := integral_undef h
  rw [integral_complexDensity] at hh
  exact Real.pi_ne_zero hh

private theorem affineArea_zero : affineArea {0} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton 0)

private def inverseDerivative (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (((- (z^2)⁻¹) • ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ

private theorem inverse_hasFDerivAt (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => w⁻¹) (inverseDerivative z) z := by
  have h : inverseDerivative z =
      (ContinuousLinearMap.toSpanSingleton ℂ (- (z^2)⁻¹)).restrictScalars ℝ := by
    ext w
    change - (z^2)⁻¹ * w = w * (- (z^2)⁻¹)
    exact mul_comm _ _
  rw [h]
  exact (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ

/-- Actual real Jacobian of complex inversion. -/
theorem inverseDerivative_det (z : ℂ) :
    (inverseDerivative z).det = Complex.normSq (- (z^2)⁻¹) := by
  let k := - (z^2)⁻¹
  change LinearMap.det (inverseDerivative z).toLinearMap = Complex.normSq k
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  change (k * 1).re * (k * Complex.I).im - (k * Complex.I).re * (k * 1).im = _
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]

private theorem inverse_density_jacobian (z : ℂ) (hz : z ≠ 0) :
    |(inverseDerivative z).det| * complexDensity z⁻¹ = complexDensity z := by
  rw [inverseDerivative_det, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, norm_neg, norm_inv, norm_pow]
  unfold complexDensity
  rw [norm_inv]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hd : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  have hi : (‖z‖⁻¹) ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem affineArea_inv_image {s : Set ℂ} (hs : MeasurableSet s)
    (hn : s ⊆ {0}ᶜ) : affineArea ((fun z : ℂ => z⁻¹) '' s) = affineArea s := by
  have hD : ∀ z ∈ s, HasFDerivWithinAt (fun w : ℂ => w⁻¹) (inverseDerivative z) s z :=
    fun z hz => (inverse_hasFDerivAt z (hn hz)).hasFDerivWithinAt
  have hinj : InjOn (fun w : ℂ => w⁻¹) s := fun _ _ _ _ h => inv_injective h
  rw [affineArea, withDensity_apply _ (measurable_image_of_fderivWithin hs hD hinj),
    withDensity_apply _ hs, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hD hinj]
  apply setLIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _), inverse_density_jacobian z (hn hz)]

#print axioms affineArea_univ
#print axioms inverseDerivative_det
#print axioms affineArea_inv_image


/-- The complete chart measure is invariant under inversion. The apparent
exception at zero is a null singleton, not an additional hypothesis. -/
theorem affineArea_map_inv :
    Measure.map (fun z : ℂ => z⁻¹) affineArea = affineArea := by
  ext s hs
  rw [Measure.map_apply measurable_inv hs]
  have hm (u : Set ℂ) : affineArea (u ∩ {0}ᶜ) = affineArea u :=
    measure_inter_conull (by simpa using affineArea_zero)
  rw [← hm ((fun z : ℂ => z⁻¹) ⁻¹' s), ← hm s]
  have hpre : ((fun z : ℂ => z⁻¹) ⁻¹' s) ∩ {0}ᶜ =
      (fun z : ℂ => z⁻¹) '' (s ∩ {0}ᶜ) := by
    ext z
    constructor
    · rintro ⟨hz,h0⟩
      exact ⟨z⁻¹, ⟨hz, by simpa using h0⟩, inv_inv z⟩
    · rintro ⟨w, ⟨hw,h0⟩, rfl⟩
      exact ⟨by simpa using hw, by simpa using h0⟩
  rw [hpre]
  exact affineArea_inv_image (hs.inter (measurableSet_singleton 0).compl) inter_subset_right

instance projectiveLineMeasurableSpace : MeasurableSpace P := borel P

instance projectiveLineBorelSpace : BorelSpace P := ⟨rfl⟩

private def complexVector (z : ℂ) : X := EuclideanSpace.single 0 z

private theorem complexVector_apply (z : ℂ) : complexVector z 0 = z := by
  simp [complexVector]

private theorem complexVector_ext (z : X) : complexVector (z 0) = z := by
  ext i
  fin_cases i
  exact complexVector_apply _

/-- The actual inverse normalized affine chart, in a scalar complex coordinate. -/
def chartFromComplex (i : Fin 2) (z : ℂ) : P := fromAffine i (complexVector z)

/-- The actual forward affine chart's complex coordinate. -/
def chartToComplex (i : Fin 2) (p : P) : ℂ := affineCoordinates i p 0

private theorem chartFromComplex_continuous (i : Fin 2) : Continuous (chartFromComplex i) := by
  apply (fromAffine_continuous i).comp
  have heq : complexVector = fun z => WithLp.toLp 2 (fun _ : Fin 1 => z) := by
    funext z
    ext j
    fin_cases j
    exact complexVector_apply z
  rw [heq]
  have h : Continuous (WithLp.toLp 2 : (Fin 1 → ℂ) → X) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℂ)
  exact h.comp (continuous_pi (fun _ => continuous_id))

private theorem chartFromComplex_mem (i : Fin 2) (z : ℂ) :
    chartFromComplex i z ∈ affineDomain i := fromAffine_mem i _

private theorem chartTo_from (i : Fin 2) (z : ℂ) :
    chartToComplex i (chartFromComplex i z) = z := by
  unfold chartToComplex chartFromComplex
  rw [affineCoordinates_fromAffine, complexVector_apply]

private theorem chartFrom_to (i : Fin 2) (p : P) (hp : p ∈ affineDomain i) :
    chartFromComplex i (chartToComplex i p) = p := by
  unfold chartFromComplex chartToComplex
  rw [complexVector_ext, fromAffine_affineCoordinates i p hp]

private theorem chartFromComplex_reciprocal (z : ℂ) (hz : z ≠ 0) :
    chartFromComplex (0 : Fin 2) z⁻¹ = chartFromComplex (1 : Fin 2) z := by
  let p := chartFromComplex (0 : Fin 2) z⁻¹
  have hp : p ∈ affineDomain (1 : Fin 2) := by
    change complexVector z⁻¹ ∈ transitionDomain (0 : Fin 2) (1 : Fin 2)
    rw [transitionDomain_zero_one]
    change complexVector z⁻¹ 0 ≠ 0
    rw [complexVector_apply]
    exact inv_ne_zero hz
  have hcoord : chartToComplex (1 : Fin 2) p = z := by
    change transition (0 : Fin 2) (1 : Fin 2) (complexVector z⁻¹) 0 = z
    rw [transition_zero_one, reciprocalTransition_zero, complexVector_apply, inv_inv]
  exact (chartFrom_to _ _ hp).symm.trans (congrArg (chartFromComplex 1) hcoord)

/-- Actual projective measure obtained from the FS area element. -/
def projectiveFSArea : Measure P := Measure.map (chartFromComplex 0) affineArea

/-- The same global measure is induced using either normalized chart. -/
theorem projectiveFSArea_eq_chart (i : Fin 2) :
    projectiveFSArea = Measure.map (chartFromComplex i) affineArea := by
  fin_cases i
  · rfl
  · unfold projectiveFSArea
    rw [← affineArea_map_inv, Measure.map_map (chartFromComplex_continuous 0).measurable measurable_inv]
    rw [affineArea_map_inv]
    apply Measure.map_congr
    filter_upwards [compl_mem_ae_iff.2 affineArea_zero] with z hz
    exact chartFromComplex_reciprocal z hz

/-- The form induces the proposed global area on each actual chart, on every
Borel set. Expressed in local coordinates, its density is the coefficient
of the smooth positive FS form. -/
theorem projectiveFSArea_chart (i : Fin 2) {s : Set ℂ} (hs : MeasurableSet s) :
    projectiveFSArea (chartFromComplex i '' s) =
      ∫⁻ z in s, ENNReal.ofReal (complexDensity z) := by
  have hEq : chartFromComplex i '' s = (affineDomain i) ∩ (chartToComplex i ⁻¹' s) := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨chartFromComplex_mem i z, ?_⟩
      change chartToComplex i (chartFromComplex i z) ∈ s
      rwa [chartTo_from]
    · rintro ⟨hp,hps⟩
      exact ⟨chartToComplex i p, hps, chartFrom_to i p hp⟩
  have hc : ContinuousOn (chartToComplex i) (affineDomain i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℂ) 0).comp_continuousOn
      (affineCoordinates_continuousOn i)
  have hB : MeasurableSet (chartFromComplex i '' s) := by
    rw [hEq]
    let C := affineDomain i
    have hm : MeasurableSet C := (affineDomain_isOpen i).measurableSet
    have hsub := ((continuousOn_iff_continuous_restrict.1 hc).measurable hs)
    have him : (Subtype.val : C → P) '' ((C.restrict (chartToComplex i)) ⁻¹' s) =
        C ∩ (chartToComplex i ⁻¹' s) := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q.property,hq⟩
      · rintro ⟨hp,hp'⟩
        exact ⟨⟨p,hp⟩,hp',rfl⟩
    rw [← him]
    exact (MeasurableEmbedding.subtype_coe hm).measurableSet_image.2 hsub
  rw [projectiveFSArea_eq_chart i, Measure.map_apply (chartFromComplex_continuous i).measurable hB]
  rw [show chartFromComplex i ⁻¹' (chartFromComplex i '' s) = s from
    preimage_image_eq _ (show Function.LeftInverse (chartToComplex i) (chartFromComplex i)
      from chartTo_from i).injective]
  exact withDensity_apply _ hs

/-- The affine chart omission has measure zero, verified for each chart. -/
theorem projectiveFSArea_compl_chart (i : Fin 2) :
    projectiveFSArea (affineDomain i)ᶜ = 0 := by
  rw [projectiveFSArea_eq_chart i,
    Measure.map_apply (chartFromComplex_continuous i).measurable (affineDomain_isOpen i).measurableSet.compl]
  rw [show chartFromComplex i ⁻¹' (affineDomain i)ᶜ = ∅ by
    ext z
    simp [chartFromComplex_mem i z]]
  exact measure_empty

/-- The missing point of the first chart is the origin of the reciprocal chart. -/
theorem affineDomain_zero_compl :
    (affineDomain (0 : Fin 2))ᶜ = {chartFromComplex (1 : Fin 2) 0} := by
  ext p
  change (p ∉ affineDomain (0 : Fin 2)) ↔ p = chartFromComplex 1 0
  constructor
  · intro h0
    have hp1 : p ∈ affineDomain (1 : Fin 2) := by
      obtain ⟨i,hi⟩ := exists_mem_affineDomain p
      fin_cases i
      · exact (h0 hi).elim
      · exact hi
    let z := chartToComplex 1 p
    have hpz : chartFromComplex 1 z = p := chartFrom_to _ _ hp1
    have hz : z = 0 := by
      by_contra hz
      exact h0 (((chartFromComplex_reciprocal z hz).trans hpz) ▸ chartFromComplex_mem 0 z⁻¹)
    simpa only [hz] using hpz.symm
  · intro hp
    rw [hp]
    change complexVector 0 ∉ transitionDomain (1 : Fin 2) (0 : Fin 2)
    rw [mem_transitionDomain]
    have hindex : (0 : Fin 2) = (1 : Fin 2).succAbove (0 : Fin 1) := rfl
    rw [hindex, homogeneousRepresentative_succAbove, complexVector_apply]
    simp

theorem projectiveFSArea_point_at_infinity : projectiveFSArea {chartFromComplex 1 0} = 0 := by
  rw [← affineDomain_zero_compl]
  exact projectiveFSArea_compl_chart 0

/-- The total mass defining the area of CP¹ for its actual Fubini--Study form is π. -/
theorem projectiveFSArea_univ : projectiveFSArea univ = ENNReal.ofReal Real.pi := by
  rw [projectiveFSArea, Measure.map_apply (chartFromComplex_continuous 0).measurable
    MeasurableSet.univ, preimage_univ, affineArea_univ]

instance projectiveFSArea_finite : IsFiniteMeasure projectiveFSArea :=
  ⟨by rw [projectiveFSArea_univ]; exact ENNReal.ofReal_lt_top⟩

theorem projectiveFSArea_total : projectiveFSArea.real univ = Real.pi := by
  rw [measureReal_def, projectiveFSArea_univ, ENNReal.toReal_ofReal Real.pi_nonneg]

/-- The scalar placed into the chart measures is precisely the volume
coefficient of the already checked differential-form pullback. -/
theorem complexDensity_eq_affineDensity (z : ℂ) :
    complexDensity z = affineDensity (complexVector z) := by
  unfold complexDensity affineDensity
  rw [complexVector_apply, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- In any affine chart, the very same volume density is evaluation of the
actual pullback of the global two-form on the ordered coordinate basis. -/
theorem complexDensity_eq_form (i : Fin 2) (z : ℂ) :
    complexDensity z =
      Form.pullback (E := X) (F := X) (fromAffine i) projectiveFSForm
        (complexVector z) ![complexVector 1, complexVector Complex.I] := by
  rw [projectiveFSForm_pullback_affine]
  change complexDensity z = localFSRealForm (complexVector z) ![complexVector 1, complexVector Complex.I]
  rw [localFSRealForm_one, complexDensity_eq_affineDensity,
    ContinuousAlternatingMap.smul_apply, dxWedgeDy_apply,
    complexVector_apply, complexVector_apply]
  simp

/-- The Borel area is induced on both charts by the actual global FS form. -/
theorem projectiveFSArea_chart_form (i : Fin 2) {s : Set ℂ} (hs : MeasurableSet s) :
    projectiveFSArea (chartFromComplex i '' s) =
      ∫⁻ z in s, ENNReal.ofReal
        (Form.pullback (E := X) (F := X) (fromAffine i) projectiveFSForm
          (complexVector z) ![complexVector 1, complexVector Complex.I]) := by
  simp_rw [← complexDensity_eq_form]
  exact projectiveFSArea_chart i hs

/-- The equality of the global area and the planar integral as in the book,
with the area defined by its actual two-chart local expression. -/
theorem projectiveFSArea_total_eq_plane :
    projectiveFSArea.real univ =
      ∫ p : ℝ × ℝ, (((p.1^2 + p.2^2 + 1)^2)⁻¹) :=
  projectiveFSArea_total.trans integral_affineDensity_plane.symm

#print axioms affineArea_map_inv
#print axioms projectiveFSArea_eq_chart
#print axioms projectiveFSArea_chart
#print axioms projectiveFSArea_compl_chart
#print axioms projectiveFSArea_point_at_infinity
#print axioms projectiveFSArea_total
#print axioms complexDensity_eq_affineDensity
#print axioms projectiveFSArea_chart_form
#print axioms projectiveFSArea_total_eq_plane

end CannasHarness.Smooth.Ch16CP1GlobalArea
