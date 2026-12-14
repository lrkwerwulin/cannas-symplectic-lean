import CannasHarness.HW23ActualCartanExponentComplexParts

/-! The real and imaginary coefficient of an actual exponent j at total
degree i+2j are both actual invariant i-forms, not unrestricted forms. -/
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
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M
local notation "Pure" => formDegree IM M Forms

omit [FiniteDimensional ℝ E] [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23ActualCoeffWith_geometricDegree
    {i j : ℕ} (f : ℂ →ₗ[ℝ] ℝ) {t : Cartan} (ht : t ∈ totalDegree IM M (i+2*j)) :
    hw23ActualCoeffWith j f t ∈ Pure i := by
  change t ∈ pure Pure (i+2*j) at ht
  unfold pure at ht
  refine Submodule.span_induction (p:=fun t _ => hw23ActualCoeffWith j f t ∈ Pure i) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨n,k,a,c,h,ha,rfl⟩
    rw [hw23ActualCoeffWith_tmul,Polynomial.coeff_monomial]
    by_cases e : k=j
    · subst k
      rw [if_pos rfl]
      have hn : n=i := by omega
      subst n
      exact Submodule.smul_mem _ _ ha
    · rw [if_neg e,map_zero,zero_smul]
      exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

def hw23ActualHaarBlockRealImag
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) :
    hw23ActualHaarCoordBlock act G free (i+2*j) j ≃ₗ[ℝ] (Pure i × Pure i) where
  toFun t := (
    ⟨hw23ActualCoeffWith j Complex.reLm t.val,hw23ActualCoeffWith_geometricDegree _
      (hw23ActualHaarCoordBlock_le_degree act G free _ _ t.property)⟩,
    ⟨hw23ActualCoeffWith j Complex.imLm t.val,hw23ActualCoeffWith_geometricDegree _
      (hw23ActualHaarCoordBlock_le_degree act G free _ _ t.property)⟩)
  invFun f := ⟨hw23ActualCoeffEmbed j 1 f.1.val + hw23ActualCoeffEmbed j Complex.I f.2.val,by
    apply Submodule.add_mem
    · exact hw23ActualHaarCoordBlock_contains_monomial act G free rfl f.1 1
    · exact hw23ActualHaarCoordBlock_contains_monomial act G free rfl f.2 Complex.I⟩
  left_inv t := by
    apply Subtype.ext
    exact (hw23ActualCoeffParts_reconstruct j t.val).trans
      ((hw23ActualHaarExponentProj_block_exact act G free j t.property).trans (if_pos rfl))
  right_inv f := by
    apply Prod.ext
    · exact Subtype.ext (hw23ActualCoeffParts_real j f.1.val f.2.val)
    · exact Subtype.ext (hw23ActualCoeffParts_imag j f.1.val f.2.val)
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (hw23ActualCoeffWith j Complex.reLm).map_add x.val y.val
    · exact (hw23ActualCoeffWith j Complex.imLm).map_add x.val y.val
  map_smul' r t := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (hw23ActualCoeffWith j Complex.reLm).map_smul r t.val
    · exact (hw23ActualCoeffWith j Complex.imLm).map_smul r t.val

theorem hw23ActualHaarBlockRealImag_values
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (t : hw23ActualHaarCoordBlock act G free (i+2*j) j) :
    let f := hw23ActualHaarBlockRealImag act G free i j t
    f.1.val = hw23ActualCoeffWith j Complex.reLm t.val ∧
    f.2.val = hw23ActualCoeffWith j Complex.imLm t.val :=
  ⟨rfl,rfl⟩

#print axioms hw23ActualCoeffWith_geometricDegree
#print axioms hw23ActualHaarBlockRealImag_values
end CannasHarness.HW23
