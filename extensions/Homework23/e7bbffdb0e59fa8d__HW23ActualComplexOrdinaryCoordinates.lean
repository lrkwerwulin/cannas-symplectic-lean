import CannasHarness.HW23ActualComplexOrdinaryInclusion
import CannasHarness.HW23ActualHaarDChainHomotopy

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

open scoped CannasHarness.HW23ComplexScalar

/-- Merely view the same element of the original complex coefficient
total degree as an element of the identical real submodule. -/
def hw23ActualRealCartanView (n : ℕ) (v : actualCartanCochainDegree (E:=E) M n) :
    totalDegree IM M n :=
  ⟨v.val,(mem_actualCartanCochainDegree_iff (E:=E) M n _).mp v.property⟩

def hw23ActualComplexCartanView (n : ℕ) (v : totalDegree IM M n) :
    actualCartanCochainDegree (E:=E) M n :=
  ⟨v.val,(mem_actualCartanCochainDegree_iff (E:=E) M n _).mpr v.property⟩

omit [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23ActualRealCartanView_D
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (n : ℕ) (v : actualCartanCochainDegree (E:=E) M n) :
    let h := hw23StockCircle_time_smooth act
    hw23ActualRealCartanView (n+1) (actualCartanDegreeD (E:=E) M h n v) =
      hw23ActualOriginalCartanArrow h n (hw23ActualRealCartanView n v) :=
  Subtype.ext rfl

theorem hw23ActualComplexOrdinaryInclusion_split_coordinates
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (t : HW23ActualComplexBaseCochain act free n) :
    hw23ActualHaarTotalToFiniteColumns act G free n
      (hw23ActualRealCartanView n (hw23ActualComplexOrdinaryInclusion act free n t)) =
    hw23ActualHaarOrdinaryIncl act free n (hw23ActualComplexBaseCochain_coords act free n t) := by
  let Φ := hw23ActualHaarTotalToFiniteColumns act G free n
  let I0 := hw23ActualComplexOrdinaryInclusion act free n
  let y := hw23ActualComplexBaseCochain_parts act free n t
  let p := hw23ActualQuotientPairGrade_ofNatEquiv act free n y
  let j := hw23ActualHaarOrdinaryIncl act free n p
  change Φ (hw23ActualRealCartanView n (I0 t)) = j
  apply Φ.symm.injective
  rw [Φ.symm_apply_apply]
  apply Subtype.ext
  change (I0 t).val = (Φ.symm j).val
  have ht : OrdinaryComplex.realImagToTensor y = t := by
    change OrdinaryComplex.realImagToTensor (OrdinaryComplex.tensorRealImag t) = t
    exact OrdinaryComplex.realImagToTensor_inverse t
  have hI : (I0 t).val =
      (hw23ActualBasePure_pull act free y.1).val ⊗ₜ[ℝ] (1:Polynomial ℂ) +
        (hw23ActualBasePure_pull act free y.2).val ⊗ₜ[ℝ] Polynomial.C Complex.I := by
    rw [←ht,OrdinaryComplex.realImagToTensor_apply,I0.map_add]
    change (I0 ((1:ℂ) ⊗ₜ[ℝ] y.1)).val + (I0 (Complex.I ⊗ₜ[ℝ] y.2)).val = _
    rw [hw23ActualComplexOrdinaryInclusion_tmul,hw23ActualComplexOrdinaryInclusion_tmul,map_one]
  exact hI.trans (hw23ActualHaarOrdinaryIncl_original_pullback act G free n y).symm

#print axioms hw23ActualRealCartanView_D
#print axioms hw23ActualComplexOrdinaryInclusion_split_coordinates
end CannasHarness.HW23
