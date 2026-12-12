import CannasHarness.Chapter28CompactFixedCoordinateWindow
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Canonical ACTUAL fixed-point derivative representation and genuinely
smooth normalized Haar coordinate for an arbitrary original compact-group manifold.
The representation, all parameter/spatial smoothness, derivative identity,
and full common-window equivariance are DERIVED, not supplied.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Smooth
open CannasHarness.NativeMultiChartHaarDerivative
open CannasHarness.NativeHaarWeightedDerivative
open CannasHarness.Chapter28CompactSmoothParameterAverage
open CannasHarness.Chapter28NativeCompactParameterCharts
open CannasHarness.Chapter28CompactFixedCoordinateWindow
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)
variable (ψ : SmoothAction D G E M) (p : M) (hp : ∀ u : G, ψ.action u p = p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem action_slice_smooth (u : G) : ContMDiff I I ∞ (ψ.action u) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- Original native derivative, with no separately supplied linear action. -/
def fixedTangentHom : G →* (E →L[ℝ] E) where
  toFun u := mfderiv I I (ψ.action u) p
  map_one' := by
    have hf : ψ.action 1 = id := funext ψ.one
    rw [hf,mfderiv_id]
    rfl
  map_mul' u v := by
    have hf : ψ.action (u*v) = ψ.action u ∘ ψ.action v := funext (ψ.mul u v)
    rw [hf,mfderiv_comp p ((action_slice_smooth ψ u).mdifferentiableAt (by simp))
      ((action_slice_smooth ψ v).mdifferentiableAt (by simp)),hp v]
    rfl

def fixedTangentUnit (u : G) : (E →L[ℝ] E)ˣ where
  val := fixedTangentHom ψ p hp u
  inv := fixedTangentHom ψ p hp u⁻¹
  val_inv := by rw [← map_mul,mul_inv_cancel,map_one]
  inv_val := by rw [← map_mul,inv_mul_cancel,map_one]

def fixedTangentRepresentation : G →* (E ≃L[ℝ] E) where
  toFun u := ContinuousLinearEquiv.ofUnit (fixedTangentUnit ψ p hp u)
  map_one' := by
    apply ContinuousLinearEquiv.coe_injective
    change fixedTangentHom ψ p hp 1 = 1
    exact map_one _
  map_mul' u v := by
    apply ContinuousLinearEquiv.coe_injective
    change fixedTangentHom ψ p hp (u*v) = fixedTangentHom ψ p hp u*fixedTangentHom ψ p hp v
    exact map_mul _ u v

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
@[simp] theorem fixedTangentRepresentation_actual (u : G) :
    (fixedTangentRepresentation ψ p hp u).toContinuousLinearMap = mfderiv I I (ψ.action u) p := rfl

variable [CompactSpace G]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Native derivative of the actual original preferred centered coordinate
action at zero is EXACTLY the original action derivative at p. -/
theorem coordinateAction_hasFDerivAt_center (u : G) :
    HasFDerivAt (fun x : E ↦ coordinateAction ψ p (x,u))
      (fixedTangentRepresentation ψ p hp u).toContinuousLinearMap 0 := by
  have hD := ((action_slice_smooth ψ u).mdifferentiableAt (by simp) : MDifferentiableAt I I (ψ.action u) p).hasMFDerivAt
  have h := centeredFixedPointChart_hasFDerivAt (hp u) hD
  convert! h using 1
  funext x
  simp only [coordinateAction,originalWindowChart_apply,originalWindowChart_symm_apply,
    centeredFixedPointChartMap,extChartAt_coe,extChartAt_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_apply,id_eq]

variable [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Joint C∞ of the original coordinate action gives native C∞ of the
ACTUAL tangent representation in operator norm, not just continuity on
individual tangent vectors. -/
theorem fixedTangentRepresentation_contMDiff :
    ContMDiff J 𝓘(ℝ,E →L[ℝ] E) ∞ (fun u : G ↦
      (fixedTangentRepresentation ψ p hp u).toContinuousLinearMap) := by
  let κ := originalWindowChart ψ p
  have h0 : (0 : E) ∈ κ.target := originalWindowChart_zero_target ψ p hp
  have hD := native_spatialDerivative_contMDiffOn (coordinateAction ψ p) κ.open_target
    (coordinateAction_contMDiffOn ψ p)
  have hMap : ContMDiff J ((I).prod J) ∞ (fun u : G ↦ ((0 : E),u)) :=
    contMDiff_const.prodMk contMDiff_id
  have hAll : ContMDiffOn J 𝓘(ℝ,E →L[ℝ] E) ∞
      (fun u : G ↦ sliceDerivative (coordinateAction ψ p) (0,u)) univ :=
    hD.comp hMap.contMDiffOn (fun _ _ ↦ ⟨h0,mem_univ _⟩)
  have hf : (fun u : G ↦ sliceDerivative (coordinateAction ψ p) (0,u)) =
      fun u : G ↦ (fixedTangentRepresentation ψ p hp u).toContinuousLinearMap :=
    funext (fun u ↦ (coordinateAction_hasFDerivAt_center ψ p hp u).fderiv)
  rw [hf,contMDiffOn_univ] at hAll
  exact hAll

variable [IsTopologicalGroup G]

local instance parameterMeasurable : MeasurableSpace G := borel G
local instance parameterBorel : BorelSpace G := ⟨rfl⟩

/-- Normalized ACTUAL Haar measure, reconstructed directly from the native
Haar construction; no missing historical Bochner provider is assumed. -/
def compactProbabilityHaar : Measure G :=
  haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts G)

instance compactProbabilityHaar_probability : IsProbabilityMeasure (compactProbabilityHaar (G := G)) :=
  isProbabilityMeasure_iff.mpr (haarMeasure_self
    (K₀ := (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts G)))

instance compactProbabilityHaar_leftInvariant : IsMulLeftInvariant (compactProbabilityHaar (G := G)) := by
  unfold compactProbabilityHaar
  infer_instance

def weightedCoordinateFamily (q : E × G) : E :=
  fixedTangentRepresentation ψ p hp q.2 (coordinateAction ψ p (q.1,q.2⁻¹))

def actualHaarCoordinate (x : E) : E := ∫u, weightedCoordinateFamily ψ p hp (x,u) ∂(compactProbabilityHaar (G := G))

omit [IsTopologicalGroup G] in
/-- Genuine joint native C∞ of the actual Haar integrand. Both the
original inverse group parameter and its ACTUAL derivative representation
are handled in the unchanged original compact-group atlas. -/
theorem weightedCoordinateFamily_contMDiffOn :
    ContMDiffOn ((I).prod J) I ∞ (weightedCoordinateFamily ψ p hp)
      ((originalWindowChart ψ p).target ×ˢ (univ : Set G)) := by
  have hInv : ContMDiff ((I).prod J) ((I).prod J) ∞
      (fun q : E × G ↦ (q.1,q.2⁻¹)) :=
    contMDiff_fst.prodMk ((contMDiff_inv J ∞).comp contMDiff_snd)
  have hMaps : MapsTo (fun q : E × G ↦ (q.1,q.2⁻¹))
      ((originalWindowChart ψ p).target ×ˢ (univ : Set G))
      ((originalWindowChart ψ p).target ×ˢ (univ : Set G)) := fun _ hq ↦ ⟨hq.1,mem_univ _⟩
  have hC := (coordinateAction_contMDiffOn ψ p).comp hInv.contMDiffOn hMaps
  exact ((fixedTangentRepresentation_contMDiff ψ p hp).comp contMDiff_snd).contMDiffOn.clm_apply hC

variable [CompleteSpace E]

/-- The original manifold's normalized Haar coordinate is ACTUALLY C∞ on
one genuine invariant coordinate window. This is the all-order step,
not a C1 theorem relabeled as smooth. -/
theorem actualHaarCoordinate_contDiffOn :
    ContDiffOn ℝ ∞ (actualHaarCoordinate ψ p hp) (originalWindowChart ψ p).target :=
  contDiffOn_nativeCompactParameterAverage (compactProbabilityHaar (G := G)) (measure_univ)
    (weightedCoordinateFamily ψ p hp) (originalWindowChart ψ p).open_target
    (weightedCoordinateFamily_contMDiffOn ψ p hp)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [LieGroup 𝓘(ℝ,D) ∞ G] [CompleteSpace E] in
@[simp] theorem actualHaarCoordinate_zero : actualHaarCoordinate ψ p hp 0 = 0 := by
  simp [actualHaarCoordinate,weightedCoordinateFamily,coordinateAction_zero ψ p hp]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompleteSpace E] in
theorem weightedCoordinateFamily_translate {x : E} (hx : x ∈ (originalWindowChart ψ p).target)
    (h u : G) :
    weightedCoordinateFamily ψ p hp (coordinateAction ψ p (x,h),h*u) =
      fixedTangentRepresentation ψ p hp h (weightedCoordinateFamily ψ p hp (x,u)) := by
  unfold weightedCoordinateFamily
  rw [coordinateAction_mul ψ p hx]
  have he : (h*u)⁻¹*h = u⁻¹ := by simp [mul_inv_rev,mul_assoc]
  rw [he,map_mul]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [LieGroup 𝓘(ℝ,D) ∞ G] [CompleteSpace E] in
/-- Full common-window equivariance for EVERY group element at EVERY
point of the SAME invariant target, not separate per-element germs. -/
theorem actualHaarCoordinate_equivariant {x : E} (hx : x ∈ (originalWindowChart ψ p).target) (h : G) :
    actualHaarCoordinate ψ p hp (coordinateAction ψ p (x,h)) =
      fixedTangentRepresentation ψ p hp h (actualHaarCoordinate ψ p hp x) := by
  unfold actualHaarCoordinate
  rw [← integral_mul_left_eq_self (μ := compactProbabilityHaar (G := G))
    (fun u : G ↦ weightedCoordinateFamily ψ p hp (coordinateAction ψ p (x,h),u)) h]
  simp_rw [weightedCoordinateFamily_translate ψ p hp hx h]
  exact (fixedTangentRepresentation ψ p hp h).integral_comp_comm _

/-- The actual averaged coordinate has the IDENTITY real derivative at
zero. The cancellation uses the ACTUAL native action derivatives, not
an independently supplied center-derivative hypothesis. -/
theorem actualHaarCoordinate_hasFDerivAt_zero :
    HasFDerivAt (actualHaarCoordinate ψ p hp) (ContinuousLinearMap.id ℝ E) 0 := by
  let F := weightedCoordinateFamily ψ p hp
  let U := (originalWindowChart ψ p).target
  have h0 : (0 : E) ∈ U := originalWindowChart_zero_target ψ p hp
  have hcharts : ∀ q ∈ U ×ˢ (univ : Set G),
      Nonempty (SmoothParameterChart (P := D) F q) := fun q hq ↦
    ⟨nativeParameterChart F (originalWindowChart ψ p).open_target
      (weightedCoordinateFamily_contMDiffOn ψ p hp) q hq⟩
  have h := hasFDerivAt_smoothParameterAverage (compactProbabilityHaar (G := G))
    (originalWindowChart ψ p).open_target F hcharts h0
  have hD (u : G) : sliceDerivative F (0,u) = ContinuousLinearMap.id ℝ E := by
    have hc := (fixedTangentRepresentation ψ p hp u).toContinuousLinearMap.hasFDerivAt.comp 0
      (coordinateAction_hasFDerivAt_center ψ p hp u⁻¹)
    rw [inverse_rep_derivative_cancels] at hc
    exact hc.fderiv
  have hi : (∫u, sliceDerivative F (0,u) ∂(compactProbabilityHaar (G := G))) = ContinuousLinearMap.id ℝ E := by
    simp_rw [hD]
    rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [hi] at h
  exact h

end CannasHarness.Chapter28CompactFixedTangentAverage
