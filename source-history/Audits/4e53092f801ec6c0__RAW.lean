import CannasHarness.HW23ActualBookMovingOriginalComplexTopExact

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "Fms[" act "]" => invariantForms IM (OpenM[act])
local notation "PureU[" act "]" => formDegree IM (OpenM[act]) (Fms[act])
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)

theorem raw_hw23_four_a_original_complex_top_exterior_native_exact
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (n : ℕ)
    (hdim : Module.finrank ℝ E = 2*(n+1)) (q : equivariant IM M)
    (hq : actualCartanDifferential M (hw23StockCircle_time_smooth h) q = 0) :
    let W := (PureU[h]) (2*n+1)
    let d := actualCartanOrdinary (OpenM[h]) (TimeU[h])
    let P := TensorProduct.map (hw23ActualFormGrade (2*(n+1)))
      ((Polynomial.lcoeff ℂ 0).restrictScalars ℝ)
    ∃ (b : W ⊗[ℝ] ℂ),
      TensorProduct.map (d.comp W.subtype) LinearMap.id b =
        TensorProduct.map (hw23ActualBookMovingRestrictForms h).toLinearMap LinearMap.id (P q) :=
  hw23ActualBookMoving_originalComplexTop_exact h q hq n hdim

omit [SecondCountableTopology M] in
theorem raw_hw23_four_a_dim_zero_original_top_vanishes_on_literal_nonfixed_domain
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (hdim : Module.finrank ℝ E = 0) (q : equivariant IM M) :
    let P := TensorProduct.map (hw23ActualFormGrade 0)
      ((Polynomial.lcoeff ℂ 0).restrictScalars ℝ)
    TensorProduct.map (hw23ActualBookMovingRestrictForms h).toLinearMap LinearMap.id (P q) = 0 :=
  hw23ActualBookMoving_originalComplexTop_dim_zero h q hdim

theorem raw_hw23_four_a_named_real_top_restricts_to_actual_exact
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (n : ℕ)
    (hdim : Module.finrank ℝ E = 2*(n+1)) (q : equivariant IM M)
    (hq : actualCartanDifferential M (hw23StockCircle_time_smooth h) q = 0)
    (a : formDegree IM M (invariantForms IM M) (2*(n+1)))
    (ha : TensorProduct.map (hw23ActualFormGrade (2*(n+1)))
      ((Polynomial.lcoeff ℂ 0).restrictScalars ℝ) q = a.val ⊗ₜ[ℝ] (1:ℂ)) :
    ∃ b : (PureU[h]) (2*n+1),
      actualCartanOrdinary (OpenM[h]) (TimeU[h]) b.val =
        hw23ActualBookMovingRestrictForms h a.val :=
  hw23ActualBookMoving_originalNamedRealTop_exact h q hq n hdim a ha

#print axioms raw_hw23_four_a_original_complex_top_exterior_native_exact
#print axioms raw_hw23_four_a_dim_zero_original_top_vanishes_on_literal_nonfixed_domain
#print axioms raw_hw23_four_a_named_real_top_restricts_to_actual_exact
end CannasHarness.HW23
