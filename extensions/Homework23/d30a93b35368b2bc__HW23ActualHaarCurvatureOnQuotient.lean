import CannasHarness.HW23ActualHaarNativeCurvatureUpstairs
import CannasHarness.HW23ActualBasicExteriorSmoothPullback
import CannasHarness.HW23NativeCrossExteriorPullbackD

/-! The curvature of the actual normalized Haar connection on the
same free action is a genuine closed two-form on the literal orbit
quotient, not an independently supplied curvature representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 26000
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

def hw23ActualHaarCurvature
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    Q → EA (Module.Dual ℝ B) :=
  hw23OriginalBasicFibre_descend act free (hw23ActualHaarCurvatureUpstairs act G free)
    (hw23ActualHaarCurvatureUpstairs_horizontal act G free)

theorem hw23ActualHaarCurvature_germ
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (q : Q) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    letI := hw23ActualFreeCircleOrbitIsManifold act free
    hw23ActualHaarCurvature act G free ∈ germAlgebra IB Q q :=
  hw23OriginalBasicFibre_descend_germ act free _ _ q

theorem hw23ActualHaarCurvature_degree
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (q : Q) :
    hw23ActualHaarCurvature act G free q ∈ ⋀[ℝ]^2 (Module.Dual ℝ B) :=
  hw23OriginalBasicFibre_descend_degree act free _ _ q

theorem hw23ActualHaarCurvature_pullback
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    hw23ActualOrbitPullback act free (hw23ActualHaarCurvature act G free) =
      (hw23ActualHaarCurvatureUpstairs act G free).val.val :=
  funext (hw23OriginalBasicFibre_descend_pull act free _ _)

theorem hw23ActualHaarCurvature_pullback_eq_d
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    hw23ActualOrbitPullback act free (hw23ActualHaarCurvature act G free) =
      nativeExteriorDerivative M 1 (hw23ActualHaarNativeOne act G free).val.val :=
  (hw23ActualHaarCurvature_pullback act G free).trans (hw23ActualHaarCurvatureUpstairs_eq_d act G free)

theorem hw23ActualHaarCurvature_closed
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    letI := hw23ActualFreeCircleOrbitIsManifold act free
    nativeExteriorDerivative Q 2 (hw23ActualHaarCurvature act G free) = 0 := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  let b := hw23ActualHaarCurvature act G free
  let dB := nativeExteriorDerivative Q 2 b
  have hNat := hw23NativeExteriorDerivative_truePullback 2 π
    (hw23ActualCircleOrbitProjectionSmooth act free) b (hw23ActualHaarCurvature_germ act G free)
  change nativeExteriorDerivative M 2 (hw23ActualOrbitPullback act free b) =
    hw23ActualOrbitPullback act free dB at hNat
  have hPB : hw23ActualOrbitPullback act free dB = 0 :=
    hNat.symm.trans (by
      rw [hw23ActualHaarCurvature_pullback act G free]
      exact hw23ActualHaarCurvatureUpstairs_closed act G free)
  change dB = 0
  funext q
  obtain ⟨p,rfl⟩ := Quotient.exists_rep q
  let d := hw23OriginalOrbitD act free p
  have hdeg : dB (π p) ∈ ⋀[ℝ]^3 (Module.Dual ℝ B) :=
    nativeExteriorDerivativeAtChart_degree Q 2 (π p) (π p) b
  change dB (π p) = 0
  apply hw23ExteriorFibrePull_injective d (hw23OriginalOrbitD_surjective act free p)
    hdeg (Submodule.zero_mem _)
  rw [map_zero]
  exact congrFun hPB p

#print axioms hw23ActualHaarCurvature_germ
#print axioms hw23ActualHaarCurvature_degree
#print axioms hw23ActualHaarCurvature_pullback
#print axioms hw23ActualHaarCurvature_pullback_eq_d
#print axioms hw23ActualHaarCurvature_closed

end CannasHarness.HW23
