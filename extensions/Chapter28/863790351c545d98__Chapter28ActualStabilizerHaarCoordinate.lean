import CannasHarness.Chapter28ActualStabilizerCoordinateWindow
import CannasHarness.Chapter28CompactFixedTangentAverage

/-! Actual stabilizer derivative representation and actual C-infinity
Haar coordinate at an arbitrary original orbit point. ↥(ψ.stabilizer p) is the native
compact subgroup with its induced topology, NOT a supplied Lie group.
All-order SPATIAL smoothness is derived through ambient G charts and
merely continuous ↥(ψ.stabilizer p) coordinates/operator weights. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Smooth
open CannasHarness.NativeMultiChartHaarDerivative
open CannasHarness.NativeHaarWeightedDerivative
open CannasHarness.Chapter28CompactSmoothParameterAverage
open CannasHarness.Chapter28RestrictedNativeParameterCharts
open CannasHarness.Chapter28ActualStabilizerCoordinateWindow
open CannasHarness.Chapter28CompactFixedTangentAverage (compactProbabilityHaar)
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

private def stabilizerDifferentiable (h : ↥(ψ.stabilizer p)) : MDifferentiableAt I I (ψ.action h.val) p :=
  (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)

/-- The unchanged actual native isotropy derivative, bundled as a
continuous linear equivalence using its actual inverse action map. -/
def stabilizerRepresentation : ↥(ψ.stabilizer p) →* (E ≃L[ℝ] E) := by
  letI : MulAction G M := ψ.toMulAction
  exact {
  toFun h :=
    { toLinearEquiv := CannasHarness.NativeStabilizerTangent.tangentRepresentation I p (stabilizerDifferentiable ψ p) h
      continuous_toFun := (CannasHarness.NativeStabilizerTangent.actionDerivative I p h).continuous
      continuous_invFun := (CannasHarness.NativeStabilizerTangent.actionDerivative I p h⁻¹).continuous }
  map_one' := by
    ext v
    change CannasHarness.NativeStabilizerTangent.tangentRepresentation I p (stabilizerDifferentiable ψ p) 1 v = v
    rw [map_one]
    rfl
  map_mul' h k := by
    ext v
    change CannasHarness.NativeStabilizerTangent.tangentRepresentation I p (stabilizerDifferentiable ψ p) (h*k) v =
      CannasHarness.NativeStabilizerTangent.tangentRepresentation I p (stabilizerDifferentiable ψ p) h
        (CannasHarness.NativeStabilizerTangent.tangentRepresentation I p (stabilizerDifferentiable ψ p) k v)
    rw [map_mul]
    rfl }

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
@[simp] theorem stabilizerRepresentation_actual (h : ↥(ψ.stabilizer p)) :
    (stabilizerRepresentation ψ p h).toContinuousLinearMap = mfderiv I I (ψ.action h.val) p := rfl

def coordinateFamily (q : E × ↥(ψ.stabilizer p)) : E := ambientCoordinateFamily ψ p (q.1,q.2.val)
def inverseCoordinateFamily (q : E × ↥(ψ.stabilizer p)) : E := coordinateFamily ψ p (q.1,q.2⁻¹)

omit [IsTopologicalGroup G] in
theorem coordinateFamily_charts (q : E × ↥(ψ.stabilizer p)) (hq : q.1 ∈ (stabilizerWindowChart ψ p).target) :
    Nonempty (SmoothParameterChart (P := D) (coordinateFamily ψ p) q) :=
  actualStabilizer_parameter_charts ψ p Subtype.val continuous_subtype_val
    (fun h x hx ↦ (stabilizerWindowChart_source_invariant ψ p h x).mpr hx) q hq

theorem inverseCoordinateFamily_charts (q : E × ↥(ψ.stabilizer p)) (hq : q.1 ∈ (stabilizerWindowChart ψ p).target) :
    Nonempty (SmoothParameterChart (P := D) (inverseCoordinateFamily ψ p) q) :=
  actualStabilizer_parameter_charts ψ p (fun h : ↥(ψ.stabilizer p) ↦ (h⁻¹).val) (continuous_subtype_val.comp continuous_inv)
    (fun h x hx ↦ (stabilizerWindowChart_source_invariant ψ p h⁻¹ x).mpr hx) q hq

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [IsManifold 𝓘(ℝ,E) ∞ M] in
@[simp] theorem coordinateFamily_zero (h : ↥(ψ.stabilizer p)) : coordinateFamily ψ p (0,h) = 0 := by
  dsimp only [coordinateFamily,ambientCoordinateFamily]
  rw [stabilizerWindowChart_symm_zero ψ p]
  have hf : ψ.action h.val p = p := h.property
  rw [hf,stabilizerWindowChart_center ψ p]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [IsManifold 𝓘(ℝ,E) ∞ M] in

theorem coordinateFamily_mem_target {x : E} (hx : x ∈ (stabilizerWindowChart ψ p).target) (h : ↥(ψ.stabilizer p)) :
    coordinateFamily ψ p (x,h) ∈ (stabilizerWindowChart ψ p).target :=
  (stabilizerWindowChart ψ p).map_source
    ((stabilizerWindowChart_source_invariant ψ p h _).mpr ((stabilizerWindowChart ψ p).map_target hx))

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem coordinateFamily_mul {x : E} (hx : x ∈ (stabilizerWindowChart ψ p).target) (h k : ↥(ψ.stabilizer p)) :
    coordinateFamily ψ p (coordinateFamily ψ p (x,k),h) = coordinateFamily ψ p (x,h*k) := by
  dsimp only [coordinateFamily,ambientCoordinateFamily]
  rw [(stabilizerWindowChart ψ p).left_inv
    ((stabilizerWindowChart_source_invariant ψ p k _).mpr ((stabilizerWindowChart ψ p).map_target hx))]
  change stabilizerWindowChart ψ p (ψ.action h.val (ψ.action k.val ((stabilizerWindowChart ψ p).symm x))) =
    stabilizerWindowChart ψ p (ψ.action (h.val*k.val) ((stabilizerWindowChart ψ p).symm x))
  rw [ψ.mul]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- True native centered derivative at zero, not a separately supplied
linear representation or derivative matching witness. -/
theorem coordinateFamily_hasFDerivAt_zero (h : ↥(ψ.stabilizer p)) :
    HasFDerivAt (fun x : E ↦ coordinateFamily ψ p (x,h)) (stabilizerRepresentation ψ p h).toContinuousLinearMap 0 := by
  have hD := ((ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (x := p) (by simp) :
    MDifferentiableAt I I (ψ.action h.val) p).hasMFDerivAt
  have hh := centeredFixedPointChart_hasFDerivAt h.property hD
  convert! hh using 1
  funext x
  simp only [coordinateFamily,ambientCoordinateFamily,stabilizerWindowChart_apply,stabilizerWindowChart_symm_apply,
    centeredFixedPointChartMap,extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.comp_apply,id_eq]

omit [IsTopologicalGroup G] in
/-- Operator-norm continuity on the actual compact subgroup is DERIVED
from genuine restricted spatial charts, not assumed smooth on ↥(ψ.stabilizer p). -/
theorem stabilizerRepresentation_continuous :
    Continuous (fun h : ↥(ψ.stabilizer p) ↦ (stabilizerRepresentation ψ p h).toContinuousLinearMap) := by
  let U := (stabilizerWindowChart ψ p).target
  have hDC : ContinuousOn (sliceDerivative (coordinateFamily ψ p)) (U ×ˢ (univ : Set ↥(ψ.stabilizer p))) := by
    intro q hq
    obtain ⟨C⟩ := coordinateFamily_charts ψ p q hq.1
    exact (chart_spatial_continuous C.chart).continuousWithinAt
  have hh : Continuous (fun h : ↥(ψ.stabilizer p) ↦ sliceDerivative (coordinateFamily ψ p) (0,h)) :=
    hDC.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨stabilizerWindowChart_zero_target ψ p,mem_univ _⟩)
  exact hh.congr (fun h ↦ (coordinateFamily_hasFDerivAt_zero ψ p h).fderiv)

local instance parameterMeasurable : MeasurableSpace ↥(ψ.stabilizer p) := borel ↥(ψ.stabilizer p)
local instance parameterBorel : BorelSpace ↥(ψ.stabilizer p) := ⟨rfl⟩

def actualStabilizerHaarCoordinate (x : E) : E :=
  ∫ h : ↥(ψ.stabilizer p), stabilizerRepresentation ψ p h (inverseCoordinateFamily ψ p (x,h)) ∂(compactProbabilityHaar (G := ↥(ψ.stabilizer p)))

variable [CompleteSpace E]
/-- Genuine C-infinity in the spatial variable of the ACTUAL Haar
coordinate. ↥(ψ.stabilizer p) receives NO manifold/Lie-group structure. -/
theorem actualStabilizerHaarCoordinate_smooth :
    ContDiffOn ℝ ∞ (actualStabilizerHaarCoordinate ψ p) (stabilizerWindowChart ψ p).target := by
  exact contDiffOn_continuously_weighted_parameter_average (E := E) (V := E) (W := E) (P := D)
    (compactProbabilityHaar (G := ↥(ψ.stabilizer p))) (measure_univ) (inverseCoordinateFamily ψ p)
    (stabilizerWindowChart ψ p).open_target
    (fun q hq ↦ inverseCoordinateFamily_charts ψ p q hq.1)
    (fun h : ↥(ψ.stabilizer p) ↦ (stabilizerRepresentation ψ p h).toContinuousLinearMap) (stabilizerRepresentation_continuous ψ p)

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
@[simp] theorem actualStabilizerHaarCoordinate_zero : actualStabilizerHaarCoordinate ψ p 0 = 0 := by
  simp [actualStabilizerHaarCoordinate,inverseCoordinateFamily,coordinateFamily_zero]

/-- Identity derivative of the genuine stabilizer average, derived from
actual action derivatives and genuine mass-one Haar measure. -/
theorem actualStabilizerHaarCoordinate_hasFDerivAt_zero :
    HasFDerivAt (actualStabilizerHaarCoordinate ψ p) (ContinuousLinearMap.id ℝ E) 0 := by
  apply weighted_average_of_local_charts (P := D) (stabilizerRepresentation ψ p)
    (stabilizerRepresentation_continuous ψ p) (inverseCoordinateFamily ψ p)
    (compactProbabilityHaar (G := ↥(ψ.stabilizer p))) (measure_univ) (stabilizerWindowChart ψ p).open_target
    (stabilizerWindowChart_zero_target ψ p)
  · intro q hq
    obtain ⟨C⟩ := inverseCoordinateFamily_charts ψ p q hq.1
    exact ⟨C.chart⟩
  · intro h
    exact (coordinateFamily_hasFDerivAt_zero ψ p h⁻¹).fderiv

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Full equivariance on the SAME invariant coordinate window, using
actual subgroup multiplication and actual normalized LEFT Haar. -/
theorem actualStabilizerHaarCoordinate_equivariant {x : E}
    (hx : x ∈ (stabilizerWindowChart ψ p).target) (h : ↥(ψ.stabilizer p)) :
    actualStabilizerHaarCoordinate ψ p (coordinateFamily ψ p (x,h)) =
      stabilizerRepresentation ψ p h (actualStabilizerHaarCoordinate ψ p x) := by
  let F : E × ↥(ψ.stabilizer p) → E := fun q ↦ stabilizerRepresentation ψ p q.2 (inverseCoordinateFamily ψ p q)
  have hTranslate (u : ↥(ψ.stabilizer p)) : F (coordinateFamily ψ p (x,h),h*u) = stabilizerRepresentation ψ p h (F (x,u)) := by
    dsimp only [F,inverseCoordinateFamily]
    rw [coordinateFamily_mul ψ p hx]
    have he : (h*u)⁻¹*h = u⁻¹ := by simp [mul_inv_rev,mul_assoc]
    rw [he,map_mul]
    rfl
  unfold actualStabilizerHaarCoordinate
  rw [← integral_mul_left_eq_self (μ := compactProbabilityHaar (G := ↥(ψ.stabilizer p)))
    (fun u : ↥(ψ.stabilizer p) ↦ F (coordinateFamily ψ p (x,h),u)) h]
  simp_rw [hTranslate]
  exact (stabilizerRepresentation ψ p h).integral_comp_comm _

end CannasHarness.Chapter28ActualStabilizerHaarCoordinate
