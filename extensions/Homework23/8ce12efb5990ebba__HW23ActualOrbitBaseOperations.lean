import CannasHarness.HW23ActualBaseNativeForms
import CannasHarness.HW23ActualHaarCurvatureOnQuotient

/-! Operations on the actual quotient's homogeneous forms. Their
pullbacks use the same actual exterior d and genuine wedge upstairs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 24000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)
local notation "π" => hw23ActualCircleOrbitClass (M:=M)

def hw23ActualBasePure_d
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (b : HW23ActualBasePure act free n) : HW23ActualBasePure act free (n+1) := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  exact ⟨nativeExteriorDerivative Q n b.val,
    nativeExteriorDerivative_germ Q n b.val b.property.1,
    fun q => nativeExteriorDerivativeAtChart_degree Q n q q b.val⟩

def hw23ActualBasePure_wedge
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {m n : ℕ} (a : HW23ActualBasePure act free m) (b : HW23ActualBasePure act free n) :
    HW23ActualBasePure act free (m+n) := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  exact ⟨a.val*b.val,fun q => (germAlgebra IB Q q).mul_mem (a.property.1 q) (b.property.1 q),
    fun q => fibre_wedge (a.property.2 q) (b.property.2 q)⟩

theorem hw23ActualBasePure_pull_d
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (b : HW23ActualBasePure act free n) :
    actualCartanOrdinary M (hw23StockCircle_time_smooth act) (hw23ActualBasePure_pull act free b).val =
      (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free b)).val := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  let h := hw23StockCircle_time_smooth act
  let A := hw23ActualBasePure_pull act free b
  let r := circleRotation_C2_of_nativeTime M h
  change nativeOrdinaryD M r A.val = _
  rw [nativeOrdinaryD_eq_sameDegree M r n A.val A.property]
  apply Subtype.ext
  exact hw23NativeExteriorDerivative_truePullback n π
    (hw23ActualCircleOrbitProjectionSmooth act free) b.val b.property.1

theorem hw23ActualBasePure_pull_wedge
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {m n : ℕ} (a : HW23ActualBasePure act free m) (b : HW23ActualBasePure act free n) :
    (hw23ActualBasePure_pull act free (hw23ActualBasePure_wedge act free a b)).val =
      (hw23ActualBasePure_pull act free a).val * (hw23ActualBasePure_pull act free b).val :=
  Subtype.ext (hw23ActualOrbitPullback_wedge act free a.val b.val)

def hw23ActualHaarBaseCurvature
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    HW23ActualBasePure act free 2 :=
  ⟨hw23ActualHaarCurvature act G free,hw23ActualHaarCurvature_germ act G free,
    hw23ActualHaarCurvature_degree act G free⟩

theorem hw23ActualHaarBaseCurvature_pull
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    (hw23ActualBasePure_pull act free (hw23ActualHaarBaseCurvature act G free)).val =
      actualCartanOrdinary M (hw23StockCircle_time_smooth act)
        (hw23ActualHaarNativeOne act G free).val :=
  Subtype.ext (hw23ActualHaarCurvature_pullback act G free)

#print axioms hw23ActualBasePure_pull_d
#print axioms hw23ActualBasePure_pull_wedge
#print axioms hw23ActualHaarBaseCurvature_pull

end CannasHarness.HW23
