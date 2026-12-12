import CannasHarness.Chapter28ActualStockAmbientHaarAverage
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
namespace CannasHarness.Chapter28ActualStockHaarFixedComplement
open CannasHarness.Chapter28ActualStockAmbientHaarAverage

variable {K E:Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "T" => (K→Circle)
local instance stockMeasure : MeasurableSpace T := borel T
local instance stockBorel : BorelSpace T := ⟨rfl⟩

private theorem actualFixedHaarProjection_integrable
    (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (Y:Submodule ℝ E) (P:E→L[ℝ]Y) (x:E) :
    Integrable (fun g:T↦P (ρ g⁻¹ x)) (actualStockAmbientProbabilityHaar K) := by
  have hγ : Continuous (fun g:T↦ρ g⁻¹) := hρ.comp continuous_inv
  have h : Continuous (fun g:T↦P (ρ g⁻¹ x)) :=
    P.continuous.comp (hγ.clm_apply continuous_const)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Average an actual real projection on the original stock group.
The image remains in its literal passive subspace. -/
def actualStockFixedHaarProjection
    (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (Y:Submodule ℝ E) (P:E→L[ℝ]Y) : E→ₗ[ℝ]Y where
  toFun x := ∫g:T,P (ρ g⁻¹ x) ∂actualStockAmbientProbabilityHaar K
  map_add' x y := by
    simp_rw [map_add]
    exact integral_add (actualFixedHaarProjection_integrable ρ hρ Y P x)
      (actualFixedHaarProjection_integrable ρ hρ Y P y)
  map_smul' t x := by
    simp_rw [RingHom.id_apply,map_smul]
    exact integral_smul t (fun g:T↦P (ρ g⁻¹ x))

theorem actualStockFixedHaarProjection_invariant
    (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (Y:Submodule ℝ E) (P:E→L[ℝ]Y) (h:T) (x:E) :
    actualStockFixedHaarProjection ρ hρ Y P (ρ h x)=actualStockFixedHaarProjection ρ hρ Y P x := by
  change (∫g:T,P (ρ g⁻¹ (ρ h x)) ∂actualStockAmbientProbabilityHaar K)=
    ∫g:T,P (ρ g⁻¹ x) ∂actualStockAmbientProbabilityHaar K
  rw [←actualStockAmbientHaar_integral_mul_left (fun g:T↦P (ρ g⁻¹ (ρ h x))) h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  have he : ρ ((h*g)⁻¹)*ρ h=ρ g⁻¹ := by
    rw [←map_mul]
    simp [mul_inv_rev,mul_assoc]
  exact congrArg (fun A:E→L[ℝ]E↦P (A x)) he

theorem actualStockFixedHaarProjection_retracts
    (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (Y:Submodule ℝ E) [CompleteSpace Y] (P:E→L[ℝ]Y)
    (hP:∀y:Y,P y.val=y) (hFix:∀g:T,∀y:Y,ρ g y.val=y.val) (y:Y) :
    actualStockFixedHaarProjection ρ hρ Y P y.val=y := by
  change (∫g:T,P (ρ g⁻¹ y.val) ∂actualStockAmbientProbabilityHaar K)=y
  simp_rw [hFix,hP,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

/-- Actual invariant complement without any supplied invariant
metric or complement. The kernel of the average is a complement
to the literal pointwise fixed subspace, preserving the complete
stock representation instead of modifying or linearizing it. -/
theorem exists_actualStockInvariantComplement_of_fixedSubspace [FiniteDimensional ℝ E]
    (ρ:T→*(E→L[ℝ]E)) (hρ:Continuous (fun g:T↦ρ g))
    (Y:Submodule ℝ E) (hFix:∀g:T,∀y:Y,ρ g y.val=y.val) :
    ∃ W:Submodule ℝ E,IsCompl Y W ∧ ∀(g:T)(w:W),ρ g w.val∈W := by
  obtain ⟨V,hV⟩ := Y.exists_isCompl
  let P:E→L[ℝ]Y := (Y.projectionOnto V hV).toContinuousLinearMap
  have hP (y:Y) : P y.val=y := Submodule.projectionOnto_apply_left hV y
  let A := actualStockFixedHaarProjection ρ hρ Y P
  refine ⟨A.ker,LinearMap.isCompl_of_proj (actualStockFixedHaarProjection_retracts ρ hρ Y P hP hFix),?_⟩
  intro g w
  change A (ρ g w.val)=0
  rw [show A (ρ g w.val)=A w.val from actualStockFixedHaarProjection_invariant ρ hρ Y P g w.val]
  exact w.property

#print axioms actualStockFixedHaarProjection_invariant
#print axioms actualStockFixedHaarProjection_retracts
#print axioms exists_actualStockInvariantComplement_of_fixedSubspace
end CannasHarness.Chapter28ActualStockHaarFixedComplement
