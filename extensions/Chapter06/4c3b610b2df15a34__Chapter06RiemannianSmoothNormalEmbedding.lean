import CannasHarness.Chapter06RiemannianActualNormalChartExpression

/-! The metric-normal representatives form a smooth actual bundle map
from the literal tangent quotient into the genuine ambient tangent
bundle, and its image is the orthogonal subbundle along the immersion. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
local notation "Q" => QuotientModel E F

variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

omit [T2Space M] in
def normalMetricToTangent (z : NB) : TangentBundle IE M :=
  ⟨i z.proj,nativeMetricNormalLift h G z.proj z.snd⟩

omit [T2Space M] [IsManifold IF ∞ X] in
theorem normalMetricToTangent_zero (x : X) :
    normalMetricToTangent h G (⟨x,0⟩ : NB) = (⟨i x,0⟩ : TangentBundle IE M) := by
  change (⟨i x,nativeMetricNormalLift h G x 0⟩ : TangentBundle IE M) = ⟨i x,0⟩
  rw [map_zero]

omit [T2Space M] [IsManifold IF ∞ X] in
theorem native_metricNormal_map_injective (hi : Injective i) :
    Injective (normalMetricToTangent h G) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ he
  have hxy : x = y := hi (congrArg Bundle.TotalSpace.proj he)
  subst y
  have hEq : nativeMetricNormalLift h G x u = nativeMetricNormalLift h G x v :=
    (Bundle.TotalSpace.mk_injective (F := E) (E := TangentSpace IE) (b := i x)) he
  have hQ := congrArg (fun w : TangentSpace IE (i x) =>
    (Submodule.Quotient.mk w : NF x)) hEq
  rw [(nativeMetricNormalLift_correct h G x u).2,(nativeMetricNormalLift_correct h G x v).2] at hQ
  subst v
  rfl

theorem normalMetricToTangent_smooth :
    let A := actualNormalPrebundle h
    letI := A.totalSpaceTopology
    letI := A.toFiberBundle
    letI := A.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := A.contMDiffVectorBundle (n := ∞) IF
    ContMDiff IN IT ∞ (normalMetricToTangent h G) := by
  let A := actualNormalPrebundle h
  letI := A.totalSpaceTopology
  letI := A.toFiberBundle
  letI := A.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := A.contMDiffVectorBundle (n := ∞) IF
  change ContMDiff IN IT ∞ (normalMetricToTangent h G)
  intro z
  let p := z.proj
  let C := trivializationAt Q NF p
  let D := trivializationAt E (TangentSpace IE) (i p)
  let P : NB → X := Bundle.TotalSpace.proj
  let η : NB → Q := fun w => (C w).2
  let L := chartActualMetricNormalOperator h G p
  have hP : ContMDiffAt IN IF ∞ P z :=
    (Bundle.contMDiff_proj (IB := IF) (n := ∞) (E := NF)).contMDiffAt
  have hη : ContMDiffAt IN 𝓘(ℝ,Q) ∞ η z := by
    have hI : ContMDiffAt IN IN ∞ (fun w : NB => w) z := contMDiffAt_id
    exact (Bundle.contMDiffAt_totalSpace.1 hI).2
  have hp : p ∈ normalQuotientPatch h p := normalQuotientPatch_center h p
  have hL : ContMDiffAt IF 𝓘(ℝ,Q →L[ℝ] E) ∞ L p :=
    (chartActualMetricNormalOperator_smooth h G p).contMDiffAt ((normalQuotientPatch_open h p).mem_nhds hp)
  have hE : ∀ᶠ w : NB in 𝓝 z, w.proj ∈ normalQuotientPatch h p :=
    hP.continuousAt.preimage_mem_nhds ((normalQuotientPatch_open h p).mem_nhds hp)
  have hCoord : (fun w : NB => (D (normalMetricToTangent h G w)).2) =ᶠ[𝓝 z]
      (fun w => L w.proj (η w)) := by
    filter_upwards [hE] with w hw
    let T := actualNormalFiberChart h p w.proj hw
    have heta : η w = T w.snd := normalPretrivialization_fiber h p w.proj hw w.snd
    have hV := actual_metricNormalLift_in_original_quotient_chart h G p w.proj hw (η w)
    change (D (⟨i w.proj,nativeMetricNormalLift h G w.proj w.snd⟩ : TangentBundle IE M)).2 = L w.proj (η w)
    rw [actualTangentChart_bundle (i p) (i w.proj) hw.1.2]
    rw [show T.symm (η w) = w.snd from by rw [heta,ContinuousLinearEquiv.symm_apply_apply]] at hV
    exact hV
  apply Bundle.contMDiffAt_totalSpace.2
  refine ⟨h.smooth.contMDiffAt.comp z hP,?_⟩
  have hNum : ContMDiffAt IN 𝓘(ℝ,E) ∞ (fun w : NB => L (P w) (η w)) z :=
    (hL.comp z hP).clm_apply hη
  exact hNum.congr_of_eventuallyEq hCoord

#print axioms normalMetricToTangent_zero
#print axioms native_metricNormal_map_injective
#print axioms normalMetricToTangent_smooth
end CannasHarness.Smooth.Ch06RiemannianCoordinates
