import CannasHarness.HW23ActualHaarMonomialColumnValues
import CannasHarness.HW23ActualHaarGradedIsoReduction

/-! The original cochain inclusion of each true monomial has exactly a
single horizontal or vertical coefficient in the existing finite model. -/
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
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "Coeff" => ((Q → EA (Module.Dual ℝ B)) × (Q → EA (Module.Dual ℝ B)))

def hw23ActualHaarHorizontalCochain
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    totalDegree IM M (i+2*j) :=
  hw23ActualHaarExponentIncl act G free (i+2*j) j (hw23ActualHaarHorizontalBlock act G free i j a)

def hw23ActualHaarVerticalCochain
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    totalDegree IM M (i+1+2*j) :=
  hw23ActualHaarExponentIncl act G free (i+1+2*j) j (hw23ActualHaarVerticalBlock act G free i j b)

theorem hw23ActualHaarHorizontalCochain_columns
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    (hw23ActualHaarTotalToFiniteColumns act G free (i+2*j)
      (hw23ActualHaarHorizontalCochain act G free i j a)).val =
      (Finsupp.single j (a.1.val,a.2.val),0) := by
  cases i with
  | zero =>
    let x := hw23ActualHaarHorizontalBlock act G free 0 j a
    have h := hw23ActualHaarFiniteColumns_single act G free (0+2*j) ⟨j,by omega⟩ x
    dsimp only at h
    rw [hw23ActualHaarBlockGradedIso_zero] at h
    have he := hw23ActualHaarBlockGradedZero_values act G free j x
    dsimp only at he
    have ex : hw23ActualHaarBlockComplexifiedZero act G free j x = a :=
      hw23ActualHaarComplexifiedZero_horizontal_value act G free j a
    rw [ex] at he
    rw [he.1,he.2,Finsupp.single_zero] at h
    exact h
  | succ i =>
    let x := hw23ActualHaarHorizontalBlock act G free (i+1) j a
    have h := hw23ActualHaarFiniteColumns_single act G free (i+1+2*j) ⟨j,by omega⟩ x
    dsimp only at h
    rw [hw23ActualHaarBlockGradedIso_positive] at h
    have he := hw23ActualHaarBlockGradedPositive_values act G free i j x
    dsimp only at he
    have ex : hw23ActualHaarBlockComplexifiedPositive act G free i j x = (a,0) :=
      hw23ActualHaarComplexifiedPositive_horizontal_value act G free i j a
    rw [ex] at he
    have hz : (hw23ActualHaarBlockGradedPositive act G free i j x).2.val = (0 : Coeff) := he.2
    have h' := congrArg₂ (fun (u v : Coeff) => (Finsupp.single j u,Finsupp.single j v)) he.1 hz
    exact h.trans (h'.trans (by rw [Finsupp.single_zero]))

theorem hw23ActualHaarVerticalCochain_columns
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    (hw23ActualHaarTotalToFiniteColumns act G free (i+1+2*j)
      (hw23ActualHaarVerticalCochain act G free i j b)).val =
      (0,Finsupp.single j (b.1.val,b.2.val)) := by
  let x := hw23ActualHaarVerticalBlock act G free i j b
  have h := hw23ActualHaarFiniteColumns_single act G free (i+1+2*j) ⟨j,by omega⟩ x
  dsimp only at h
  rw [hw23ActualHaarBlockGradedIso_positive] at h
  have he := hw23ActualHaarBlockGradedPositive_values act G free i j x
  dsimp only at he
  have ex : hw23ActualHaarBlockComplexifiedPositive act G free i j x = (0,b) :=
    hw23ActualHaarComplexifiedPositive_vertical_value act G free i j b
  rw [ex] at he
  have hz : (hw23ActualHaarBlockGradedPositive act G free i j x).1.val = (0 : Coeff) := he.1
  rw [hz,he.2,Finsupp.single_zero] at h
  exact h

#print axioms hw23ActualHaarHorizontalCochain_columns
#print axioms hw23ActualHaarVerticalCochain_columns
end CannasHarness.HW23
