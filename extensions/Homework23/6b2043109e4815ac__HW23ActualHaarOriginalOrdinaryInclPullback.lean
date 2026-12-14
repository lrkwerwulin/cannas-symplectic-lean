import CannasHarness.HW23ActualHaarDEvalChain
import CannasHarness.HW23ActualHaarCartanFiniteArrowConjugacy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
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
local notation "IB" => 𝓘(ℝ,B)
local notation "Forms" => invariantForms IM M

/-- The established cochain coordinate map takes the book's actual
constant-polynomial pullback to the ordinary inclusion, in all degrees. -/
theorem hw23ActualHaarOrdinaryIncl_original_pullback
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℕ) (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    let q := hw23ActualQuotientPairGrade_ofNatEquiv act free i a
    let I0 := hw23ActualHaarOrdinaryIncl act free i q
    ((hw23ActualHaarTotalToFiniteColumns act G free i).symm I0).val =
      (hw23ActualBasePure_pull act free a.1).val ⊗ₜ[ℝ] (1 : Polynomial ℂ) +
        (hw23ActualBasePure_pull act free a.2).val ⊗ₜ[ℝ] Polynomial.C Complex.I := by
  dsimp only
  let e := hw23ActualHaarTotalToFiniteColumns act G free i
  let q := hw23ActualQuotientPairGrade_ofNatEquiv act free i a
  let t := hw23ActualHaarHorizontalCochain act G free i 0 a
  let I0 := hw23ActualHaarOrdinaryIncl act free i q
  have hE : e t = I0 := by
    apply Subtype.ext
    have ht := hw23ActualHaarHorizontalCochain_columns act G free i 0 a
    rw [hw23ActualHaarOrdinaryIncl_values,
      hw23ActualQuotientPairGrade_ofNatEquiv_value]
    exact ht
  have ht : e.symm I0 = t :=
    (congrArg e.symm hE).symm.trans (e.symm_apply_apply t)
  change (e.symm I0).val = _
  rw [ht]
  change hw23ActualHaarComplexHorizontal act free 0 a = _
  simp only [hw23ActualHaarComplexHorizontal,hw23ActualHaarBaseMonomial,
    Polynomial.monomial_zero_left,map_one]

/-- The literal inclusion, transported along the frozen equivalence, commutes
with the original Cartan differential on the actual total degree. -/
theorem hw23ActualHaarOrdinaryIncl_original_chain
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (u : hw23ActualQuotientPairGrade act free n) :
    let h := hw23StockCircle_time_smooth act
    let C := hw23ActualQuotientSplitGrade act free
    let I0 := hw23ActualHaarOrdinaryIncl act free
    let φ := hw23ActualHaarTotalToFiniteColumns act G free
    let retag := LinearEquiv.ofEq _ _ (congrArg C (by omega : (n:ℤ)+1=((n+1:ℕ):ℤ)))
    hw23ActualOriginalCartanArrow h n ((φ n).symm (I0 n u)) =
      (φ (n+1)).symm (retag (I0 ((n:ℤ)+1) (hw23ActualPairDAtInteger act free n u))) := by
  dsimp only
  let I0 := hw23ActualHaarOrdinaryIncl act free
  let C := hw23ActualQuotientSplitGrade act free
  let φ := hw23ActualHaarTotalToFiniteColumns act G free
  let retag := LinearEquiv.ofEq _ _ (congrArg C (by omega : (n:ℤ)+1=((n+1:ℕ):ℤ)))
  have he : hw23ActualFinitePairArrow act G free n (I0 n u) =
      retag (I0 ((n:ℤ)+1) (hw23ActualPairDAtInteger act free n u)) := by
    apply Subtype.ext
    exact congrArg Subtype.val (hw23ActualHaarOrdinaryIncl_chain act G free n u)
  exact (hw23ActualHaarTotalArrow_inverse act G free n (I0 n u)).symm.trans
    (congrArg (φ (n+1)).symm he)

#print axioms hw23ActualHaarOrdinaryIncl_original_pullback
#print axioms hw23ActualHaarOrdinaryIncl_original_chain
end CannasHarness.HW23
