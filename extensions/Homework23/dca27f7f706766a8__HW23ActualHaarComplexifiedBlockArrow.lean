import CannasHarness.HW23ActualHaarComplexifiedOrbitBlocks
import CannasHarness.HW23ActualHaarCartanCoordinateD

/-! The fixed-exponent complex coefficient pair follows actual d and
closed quotient β on both components. The original −X moves the one-degree
lower true coefficient to j+1, with its real and imaginary parts unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Cartan" => equivariant IM M

def hw23ActualHaarComplexHorizontal
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (j : ℕ) (a : hw23ActualBaseHomogeneous act free n × hw23ActualBaseHomogeneous act free n) : Cartan :=
  hw23ActualHaarBaseMonomial act free a.1 j 1 + hw23ActualHaarBaseMonomial act free a.2 j Complex.I

def hw23ActualHaarComplexVertical
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (j : ℕ) (b : hw23ActualBaseHomogeneous act free n × hw23ActualBaseHomogeneous act free n) : Cartan :=
  hw23ActualHaarVerticalMonomial act G free b.1 j 1 + hw23ActualHaarVerticalMonomial act G free b.2 j Complex.I

theorem hw23ActualHaarComplexBlock_d_beta_minusX
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n j : ℕ)
    (t : hw23ActualHaarCoordBlock act G free (n+1+2*j) j) :
    let c := hw23ActualHaarBlockComplexifiedPositive act G free n j t
    let dA : hw23ActualBaseHomogeneous act free (n+2) × hw23ActualBaseHomogeneous act free (n+2) :=
      (hw23ActualBasePure_d act free c.1.1,hw23ActualBasePure_d act free c.1.2)
    let dB : hw23ActualBaseHomogeneous act free (n+1) × hw23ActualBaseHomogeneous act free (n+1) :=
      (hw23ActualBasePure_d act free c.2.1,hw23ActualBasePure_d act free c.2.2)
    let β := hw23ActualHaarBaseCurvature act G free
    let kB : hw23ActualBaseHomogeneous act free (2+n) × hw23ActualBaseHomogeneous act free (2+n) :=
      (hw23ActualBasePure_wedge act free β c.2.1,hw23ActualBasePure_wedge act free β c.2.2)
    actualCartanDifferential M (hw23StockCircle_time_smooth act) t.val =
      hw23ActualHaarComplexHorizontal act free j dA + hw23ActualHaarComplexHorizontal act free j kB -
      hw23ActualHaarComplexVertical act G free j dB - hw23ActualHaarComplexHorizontal act free (j+1) c.2 := by
  dsimp only
  let c := hw23ActualHaarBlockComplexifiedPositive act G free n j t
  have hc := hw23ActualHaarBlockComplexifiedPositive_reconstruct act G free n j t
  change t.val = _ at hc
  conv_lhs => rw [hc]
  simp only [map_add,hw23ActualHaarCartanD_horizontalCoordinate,hw23ActualHaarCartanD_verticalCoordinate,
    hw23ActualHaarComplexHorizontal,hw23ActualHaarComplexVertical]
  abel

theorem hw23ActualHaarComplexBlock_geometricZero_d
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (j : ℕ)
    (t : hw23ActualHaarCoordBlock act G free (0+2*j) j) :
    let c := hw23ActualHaarBlockComplexifiedZero act G free j t
    actualCartanDifferential M (hw23StockCircle_time_smooth act) t.val =
      hw23ActualHaarComplexHorizontal act free j
        (hw23ActualBasePure_d act free c.1,hw23ActualBasePure_d act free c.2) := by
  dsimp only
  have hc := hw23ActualHaarBlockComplexifiedZero_reconstruct act G free j t
  change t.val = _ at hc
  conv_lhs => rw [hc]
  simp only [map_add,hw23ActualHaarCartanD_horizontalCoordinate,hw23ActualHaarComplexHorizontal]

#print axioms hw23ActualHaarComplexBlock_d_beta_minusX
#print axioms hw23ActualHaarComplexBlock_geometricZero_d
end CannasHarness.HW23
