import CannasHarness.HW23OriginalClosedExponentRealParts
import CannasHarness.HW23ActualCartanExponentDegreeParts

/-! Every scalar-part coefficient of the original homogeneous tensor has
the exact ordinary degree; exponents beyond the total degree give zero.
The last coefficient of an even tensor has degree zero, so its ordinary
radian insertion is zero, including the κ = 0 endpoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
open Set Function ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M
local notation "Pure" => formDegree IM M Forms

omit [FiniteDimensional ℝ E] in
theorem hw23ActualCartan_realCoeff_of_exponent_outside {n j : ℕ} (r : ℂ →ₗ[ℝ] ℝ)
    {t : Cartan} (ht : t ∈ totalDegree IM M n) (h : n < 2*j) :
    hw23ActualCoeffWith j r t = 0 := by
  change t ∈ pure Pure n at ht
  unfold pure at ht
  refine Submodule.span_induction (p:=fun t _ =>
    hw23ActualCoeffWith j r t = 0) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨i,k,a,c,hk,_,rfl⟩
    have hn : k ≠ j := by omega
    rw [hw23ActualCoeffWith_tmul,Polynomial.coeff_monomial,if_neg hn,map_zero,zero_smul]
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add,ha,hb,add_zero]
  · intro c a _ ha
    rw [map_smul,ha,smul_zero]

omit [FiniteDimensional ℝ E] in
theorem hw23ActualCartan_realCoeff_ordinary_degree {n j : ℕ} (r : ℂ →ₗ[ℝ] ℝ)
    {t : Cartan} (ht : t ∈ totalDegree IM M n) :
    hw23ActualCoeffWith j r t ∈ Pure (n-2*j) := by
  by_cases hj : 2*j ≤ n
  · apply hw23ActualCoeffWith_geometricDegree r
    simpa only [Nat.sub_add_cancel hj] using ht
  · rw [hw23ActualCartan_realCoeff_of_exponent_outside r ht (Nat.lt_of_not_ge hj)]
    exact Submodule.zero_mem _

omit [FiniteDimensional ℝ E] in
theorem hw23ActualCartan_even_last_realCoeff_insert_zero
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (k : ℕ)
    (r : ℂ →ₗ[ℝ] ℝ) {t : Cartan} (ht : t ∈ totalDegree IM M (2*k)) :
    actualCartanContraction M h (hw23ActualCoeffWith k r t) = 0 := by
  let u : Forms := hw23ActualCoeffWith k r t
  have hdeg : u ∈ Pure 0 := by
    have he := hw23ActualCartan_realCoeff_ordinary_degree (j:=k) r ht
    simpa only [Nat.sub_self] using he
  apply Subtype.ext
  funext p
  exact fibreInsert_zero_degree (evalVector (E:=E) (circleOrbitField IM M p)) (hdeg p)

#print axioms hw23ActualCartan_realCoeff_ordinary_degree
#print axioms hw23ActualCartan_realCoeff_of_exponent_outside
#print axioms hw23ActualCartan_even_last_realCoeff_insert_zero
end CannasHarness.HW23
