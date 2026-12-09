import CannasHarness.CodexAIGCUnnumbered17HodgeOverlap
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Cannas da Silva §17.1, PDF106:b007 (printed 98), the orientation and
change-of-variables foundation of the actual integral of a top form.
No global partition or Stokes theorem is constructed here. -/
set_option autoImplicit false
noncomputable section

open Module Set MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch17TopFormChartIntegral

open Ch15ChartNaturality Ch17HodgeCovector Ch17HodgeOverlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- An actual top continuous alternating map evaluates after a linear
pullback by multiplying by the genuine determinant. -/
theorem topCAM_pullback_basis (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E n)
    (L : E →L[ℝ] E) :
    (A.compContinuousLinearMap L) b = L.det * A b := by
  change A (L ∘ b) = _
  have he := AlternatingMap.eq_smul_basis_det b A.toAlternatingMap
  have hh := DFunLike.congr_fun he (L ∘ b)
  change A (L ∘ b) = A b * b.det (L ∘ b) at hh
  rw [hh]
  change A b * b.det (L.toLinearMap ∘ b) = LinearMap.det L.toLinearMap * A b
  rw [b.det_comp L.toLinearMap b, b.det_self, mul_one, mul_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The signed coefficient of an actual real top form in the fixed
ordered coordinate basis, in the stated chart. -/
def topFormCoefficient (b : Basis (Fin n) ℝ E) (A : Form E M n) (p : M) (y : E) : ℝ :=
  Form.inChart A p y b

private def topFiberEvaluation (b : Basis (Fin n) ℝ E) : AlternatingFiber E n →L[ℝ] ℝ :=
  (show AlternatingFiber E n →ₗ[ℝ] ℝ from
    {toFun := fun A => A b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}).mkContinuous
      (∏ i, ‖b i‖) (fun A => (A.le_opNorm b).trans_eq (mul_comm _ _))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem topFormCoefficient_isSmooth (b : Basis (Fin n) ℝ E) (A : Form E M n)
    (hA : A.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (topFormCoefficient b A p) (chartAt E p).target :=
  (topFiberEvaluation b).contDiff.comp_contDiffOn (hA p)

omit [FiniteDimensional ℝ E] in
/-- Coordinate covariance, before any orientation assumption: the
signed Jacobian multiplies the coefficient on the second chart. -/
theorem topFormCoefficient_overlap (b : Basis (Fin n) ℝ E) (A : Form E M n)
    (p q : M) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    topFormCoefficient b A p y = (fderiv ℝ (chartTransition (E := E) p q) y).det *
      topFormCoefficient b A q (chartTransition (E := E) p q y) := by
  unfold topFormCoefficient
  rw [realForm_inChart_overlap A p q y hy, chartOverlapEquiv_deriv p q y hy]
  exact topCAM_pullback_basis b _ _

omit [FiniteDimensional ℝ E] in
/-- On the oriented overlap the signed determinant is exactly the
nonnegative weight in the Bochner change-of-variables theorem. -/
theorem topFormCoefficient_overlap_abs (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M) (A : Form E M n)
    (p q : M) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    |(fderiv ℝ (chartTransition (E := E) p q) y).det| •
      topFormCoefficient b A q (chartTransition (E := E) p q y) = topFormCoefficient b A p y := by
  have hp : 0 < (fderiv ℝ (chartTransition (E := E) p q) y).det := ho p q y hy
  rw [abs_of_pos hp, smul_eq_mul, topFormCoefficient_overlap b A p q y hy]

section Integration

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Integration of the literal top coefficient on a specified set of
model coordinates, with one fixed Haar normalization on the model. -/
def topFormChartIntegral (b : Basis (Fin n) ℝ E) (A : Form E M n) (p : M) (U : Set E) : ℝ :=
  ∫ y in U, topFormCoefficient b A p y ∂μ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem transition_hasFDeriv (p q : M) {U : Set E}
    (hU : U ⊆ (chartTransition (E := E) p q).source) :
    ∀ y ∈ U, HasFDerivWithinAt (chartTransition (E := E) p q)
      (fderiv ℝ (chartTransition (E := E) p q) y) U y := by
  intro y hy
  exact ((chartTransition_contDiffAt p q y (hU hy)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt

/-- Change of variables for any measurable source region contained in
an actual positive chart overlap. No smoothness or integrability of the
top form is needed for equality of Bochner set integrals. -/
theorem topFormChartIntegral_overlap (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (p q : M) (U : Set E) (hm : MeasurableSet U)
    (hU : U ⊆ (chartTransition (E := E) p q).source) :
    topFormChartIntegral μ b A q (chartTransition (E := E) p q '' U) = topFormChartIntegral μ b A p U := by
  unfold topFormChartIntegral
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hm (transition_hasFDeriv p q hU)
    ((chartTransition (E := E) p q).injOn.mono hU)]
  exact setIntegral_congr_fun hm (fun y hy => topFormCoefficient_overlap_abs b ho A p q y (hU hy))

/-- Actual integrability transports in both directions on the same
measurable oriented overlap, not just equality of possibly zero integrals. -/
theorem topFormChartIntegrable_overlap (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (p q : M) (U : Set E) (hm : MeasurableSet U)
    (hU : U ⊆ (chartTransition (E := E) p q).source) :
    IntegrableOn (topFormCoefficient b A q) (chartTransition (E := E) p q '' U) μ ↔
      IntegrableOn (topFormCoefficient b A p) U μ := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hm (transition_hasFDeriv p q hU)
    ((chartTransition (E := E) p q).injOn.mono hU)]
  exact integrableOn_congr_fun (fun y hy => topFormCoefficient_overlap_abs b ho A p q y (hU hy)) hm

/-- Whole source/target version of oriented chart change of variables. -/
theorem topFormChartIntegral_overlap_full (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (p q : M) :
    let t := chartTransition (E := E) p q
    topFormChartIntegral μ b A q t.target = topFormChartIntegral μ b A p t.source := by
  dsimp only
  let t := chartTransition (E := E) p q
  rw [← t.toPartialEquiv.image_source_eq_target]
  exact topFormChartIntegral_overlap μ b ho A p q t.source t.open_source.measurableSet Subset.rfl


omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace E] [BorelSpace E] in
/-- The same geometric set is transported between chart images by the
actual transition, provided it lies in the first chart source. -/
theorem chartTransition_image_sameRegion (p q : M) {R : Set M}
    (hp : R ⊆ (chartAt E p).source) :
    chartTransition (E := E) p q '' (chartAt E p '' R) = chartAt E q '' R := by
  rw [image_image]
  apply Set.EqOn.image_eq
  intro x hx
  change (chartAt E q) ((chartAt E p).symm (chartAt E p x)) = chartAt E q x
  rw [(chartAt E p).left_inv (hp hx)]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace E] [BorelSpace E] in
theorem chartImage_subset_overlap (p q : M) {R : Set M}
    (hp : R ⊆ (chartAt E p).source) (hq : R ⊆ (chartAt E q).source) :
    chartAt E p '' R ⊆ (chartTransition (E := E) p q).source := by
  rintro _ ⟨x,hx,rfl⟩
  rw [chartTransition_source]
  refine ⟨(chartAt E p).map_source (hp hx), ?_⟩
  change (chartAt E p).symm (chartAt E p x) ∈ (chartAt E q).source
  rw [(chartAt E p).left_inv (hp hx)]
  exact hq hx

/-- Measurability of the source image of a region in a chart overlap
implies measurable image in the second chart. -/
theorem chartImage_measurable_sameRegion (p q : M) (R : Set M)
    (hp : R ⊆ (chartAt E p).source) (hq : R ⊆ (chartAt E q).source)
    (hm : MeasurableSet (chartAt E p '' R)) : MeasurableSet (chartAt E q '' R) := by
  rw [← chartTransition_image_sameRegion p q hp]
  have ht := chartImage_subset_overlap p q hp hq
  exact measurable_image_of_fderivWithin hm (transition_hasFDeriv p q ht)
    ((chartTransition (E := E) p q).injOn.mono ht)

/-- The chart integral on a single region of the manifold is independent
of the two positive charts used to integrate it. -/
theorem topFormChartIntegral_sameRegion (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (p q : M) (R : Set M) (hp : R ⊆ (chartAt E p).source)
    (hq : R ⊆ (chartAt E q).source) (hm : MeasurableSet (chartAt E p '' R)) :
    topFormChartIntegral μ b A q (chartAt E q '' R) = topFormChartIntegral μ b A p (chartAt E p '' R) := by
  rw [← chartTransition_image_sameRegion p q hp]
  exact topFormChartIntegral_overlap μ b ho A p q _ hm (chartImage_subset_overlap p q hp hq)

/-- The corresponding integrability equivalence for one geometric set. -/
theorem topFormChartIntegrable_sameRegion (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (p q : M) (R : Set M) (hp : R ⊆ (chartAt E p).source)
    (hq : R ⊆ (chartAt E q).source) (hm : MeasurableSet (chartAt E p '' R)) :
    IntegrableOn (topFormCoefficient b A q) (chartAt E q '' R) μ ↔
      IntegrableOn (topFormCoefficient b A p) (chartAt E p '' R) μ := by
  rw [← chartTransition_image_sameRegion p q hp]
  exact topFormChartIntegrable_overlap μ b ho A p q _ hm (chartImage_subset_overlap p q hp hq)

theorem topFormChartIntegrable_overlap_full (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (p q : M) :
    let t := chartTransition (E := E) p q
    IntegrableOn (topFormCoefficient b A q) t.target μ ↔ IntegrableOn (topFormCoefficient b A p) t.source μ := by
  dsimp only
  let t := chartTransition (E := E) p q
  rw [← t.toPartialEquiv.image_source_eq_target]
  exact topFormChartIntegrable_overlap μ b ho A p q t.source t.open_source.measurableSet Subset.rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Smooth top coefficients are genuinely integrable on compact subsets
inside a chart target, for the same model Haar measure. -/
theorem topFormChartIntegrable_compact (b : Basis (Fin n) ℝ E) (A : Form E M n)
    (hA : A.IsSmooth) (p : M) (K : Set E) (hK : IsCompact K)
    (hsub : K ⊆ (chartAt E p).target) : IntegrableOn (topFormCoefficient b A p) K μ :=
  ((topFormCoefficient_isSmooth b A hA p).continuousOn.mono hsub).integrableOn_compact hK

end Integration

section StandardCoordinates

abbrev StandardCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (StandardCoordinates n) X]
    [IsManifold 𝓘(ℝ,StandardCoordinates n) ∞ X]

/-- Standard ordered Euclidean coordinates and Mathlib's Lebesgue
volume, on one region shared by two positive charts. -/
theorem euclideanTopFormChartIntegral_sameRegion
    (ho : PositiveAtlas (EuclideanSpace.basisFun (Fin n) ℝ).toBasis X)
    (A : Form (StandardCoordinates n) X n) (p q : X) (R : Set X)
    (hp : R ⊆ (chartAt (StandardCoordinates n) p).source)
    (hq : R ⊆ (chartAt (StandardCoordinates n) q).source)
    (hm : MeasurableSet (chartAt (StandardCoordinates n) p '' R)) :
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    topFormChartIntegral volume b A q (chartAt (StandardCoordinates n) q '' R) =
      topFormChartIntegral volume b A p (chartAt (StandardCoordinates n) p '' R) :=
  topFormChartIntegral_sameRegion volume _ ho A p q R hp hq hm

end StandardCoordinates

#print axioms topCAM_pullback_basis
#print axioms topFormCoefficient_isSmooth
#print axioms topFormCoefficient_overlap
#print axioms topFormCoefficient_overlap_abs
#print axioms topFormChartIntegral_overlap
#print axioms topFormChartIntegrable_overlap
#print axioms topFormChartIntegral_overlap_full
#print axioms topFormChartIntegrable_overlap_full
#print axioms chartImage_measurable_sameRegion
#print axioms topFormChartIntegral_sameRegion
#print axioms topFormChartIntegrable_sameRegion
#print axioms topFormChartIntegrable_compact
#print axioms euclideanTopFormChartIntegral_sameRegion

end CannasHarness.Smooth.Ch17TopFormChartIntegral
