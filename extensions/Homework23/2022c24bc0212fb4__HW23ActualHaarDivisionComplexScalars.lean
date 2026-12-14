import CannasHarness.HW23ActualHaarFiniteDivision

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

local notation "RForms" => (Q → EA (Module.Dual ℝ B))
local notation "V" => (RForms × RForms)
local notation "Poly" => (ℕ →₀ V)

/-- Exactly the original complex scalar matrix, as previously verified
on the real/imaginary components of the original tensor. -/
def hw23ActualQuotientScalar (z : ℂ) : Module.End ℝ V :=
  let f := LinearMap.fst ℝ RForms RForms
  let g := LinearMap.snd ℝ RForms RForms
  (z.re • f + (-z.im) • g).prod (z.re • g + z.im • f)

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem hw23ActualQuotientScalar_values (z : ℂ) (u : V) :
    hw23ActualQuotientScalar z u =
      (z.re • u.1 + (-z.im) • u.2, z.re • u.2 + z.im • u.1) := rfl

theorem hw23ActualHaarCurvatureSections_complex_commute
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (z : ℂ) (u : V) :
    hw23ActualHaarCurvatureSections act G free (hw23ActualQuotientScalar z u) =
      hw23ActualQuotientScalar z (hw23ActualHaarCurvatureSections act G free u) := by
  let β := (hw23ActualHaarBaseCurvature act G free).val
  have h (r s : ℝ) (a b : RForms) :
      β * (r • a + s • b) = r • (β * a) + s • (β * b) := by
    funext q
    change β q * (r • a q + s • b q) = r • (β q * a q) + s • (β q * b q)
    rw [mul_add,mul_smul_comm,mul_smul_comm]
  simp only [hw23ActualQuotientScalar_values,hw23ActualHaarCurvatureSections_apply]
  exact Prod.ext (h z.re (-z.im) u.1 u.2) (h z.re z.im u.2 u.1)

theorem hw23ActualHaarCurvatureSections_power_complex_commute
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (z : ℂ) (j : ℕ) (u : V) :
    (hw23ActualHaarCurvatureSections act G free ^ j) (hw23ActualQuotientScalar z u) =
      hw23ActualQuotientScalar z ((hw23ActualHaarCurvatureSections act G free ^ j) u) := by
  induction j with
  | zero => simp only [pow_zero,Module.End.one_apply]
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    exact hw23ActualHaarCurvatureSections_complex_commute act G free z _

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem hw23ActualQuotientScalar_column_single (z : ℂ) (j : ℕ) (u : V) :
    Finsupp.mapRange.linearMap (hw23ActualQuotientScalar z) (Finsupp.single j u) =
      Finsupp.single j (hw23ActualQuotientScalar z u) :=
  Finsupp.mapRange_single (hf := (hw23ActualQuotientScalar (E:=E) (M:=M) z).map_zero)

theorem hw23ActualHaarEval_complex_commute
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (z : ℂ) (p : Poly) :
    Finsupp.lsum ℝ (fun j : ℕ => hw23ActualHaarCurvatureSections act G free ^ j)
      (Finsupp.mapRange.linearMap (hw23ActualQuotientScalar z) p) =
      hw23ActualQuotientScalar z (Finsupp.lsum ℝ
        (fun j : ℕ => hw23ActualHaarCurvatureSections act G free ^ j) p) := by
  let m : V →ₗ[ℝ] V := hw23ActualQuotientScalar z
  let mP : Poly →ₗ[ℝ] Poly := Finsupp.mapRange.linearMap m
  let K := hw23ActualHaarCurvatureSections act G free
  let ev : Poly →ₗ[ℝ] V := Finsupp.lsum ℝ fun j : ℕ => K^j
  change ev (mP p) = m (ev p)
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | single j u =>
    rw [hw23ActualQuotientScalar_column_single]
    change Finsupp.lsum ℝ (fun k : ℕ => K^k) (Finsupp.single j (m u)) =
      m (Finsupp.lsum ℝ (fun k : ℕ => K^k) (Finsupp.single j u))
    rw [Finsupp.lsum_single,Finsupp.lsum_single]
    exact hw23ActualHaarCurvatureSections_power_complex_commute act G free z j u

theorem hw23ActualHaarDivisionOnMonomial_complex_commute
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (z : ℂ) (j : ℕ) (u : V) :
    hw23ActualHaarDivisionOnMonomial act G free j (hw23ActualQuotientScalar z u) =
      Finsupp.mapRange.linearMap (hw23ActualQuotientScalar z)
        (hw23ActualHaarDivisionOnMonomial act G free j u) := by
  let m : Module.End ℝ V := hw23ActualQuotientScalar z
  let mP : Poly →ₗ[ℝ] Poly := Finsupp.mapRange.linearMap m
  let K := hw23ActualHaarCurvatureSections act G free
  let U := hw23ActualHaarDivisionOnMonomial act G free
  change U j (m u) = mP (U j u)
  induction j generalizing u with
  | zero => simp only [U,hw23ActualHaarDivisionOnMonomial,LinearMap.zero_apply,map_zero]
  | succ j ih =>
    change Finsupp.single j (m u) + U j (K (m u)) =
      mP (Finsupp.single j u + U j (K u))
    rw [hw23ActualHaarCurvatureSections_complex_commute,ih,map_add,
      hw23ActualQuotientScalar_column_single]

theorem hw23ActualHaarDivision_complex_commute
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (z : ℂ) (p : Poly) :
    hw23ActualHaarDivision act G free (Finsupp.mapRange.linearMap (hw23ActualQuotientScalar z) p) =
      Finsupp.mapRange.linearMap (hw23ActualQuotientScalar z) (hw23ActualHaarDivision act G free p) := by
  let d := hw23ActualHaarDivision act G free
  let mP : Poly →ₗ[ℝ] Poly := Finsupp.mapRange.linearMap (hw23ActualQuotientScalar z)
  change d (mP p) = mP (d p)
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | single j u =>
    rw [hw23ActualQuotientScalar_column_single,hw23ActualHaarDivision_single,hw23ActualHaarDivision_single]
    exact hw23ActualHaarDivisionOnMonomial_complex_commute act G free z j u

#print axioms hw23ActualQuotientScalar_values
#print axioms hw23ActualHaarCurvatureSections_complex_commute
#print axioms hw23ActualHaarCurvatureSections_power_complex_commute
#print axioms hw23ActualQuotientScalar_column_single
#print axioms hw23ActualHaarEval_complex_commute
#print axioms hw23ActualHaarDivisionOnMonomial_complex_commute
#print axioms hw23ActualHaarDivision_complex_commute
end CannasHarness.HW23
