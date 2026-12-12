import CannasHarness.Chapter30ActualCouplingVerticalDegree
import CannasHarness.Chapter30ActualNativeVectorCouplingForm
import CannasHarness.Chapter30NativeCouplingContraction

/-! Exact bilinear affine geometry and pure-vertical vanishings of
the actual native vector coupling form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Topology Manifold Module
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

section Bilin
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bookNativeCouplingTensorBilin (A : E [⋀^Fin 2]→L[ℝ]ℝ) : LinearMap.BilinForm ℝ E :=
  (ContinuousLinearMap.coeLM ℝ (M:=E) (N₃:=ℝ)).comp (nativePairContraction A)

theorem book_native_coupling_tensor_bilin_eval (A : E [⋀^Fin 2]→L[ℝ]ℝ) (u v : E) :
    bookNativeCouplingTensorBilin A u v=A ![u,v] :=
  nativePairContraction_eval A u v

theorem book_native_coupling_tensor_bilin_skew (A : E [⋀^Fin 2]→L[ℝ]ℝ) (u v : E) :
    bookNativeCouplingTensorBilin A u v= -bookNativeCouplingTensorBilin A v u :=
  nativePairContraction_swap A u v
end Bilin

variable {I F Z : Type*} [Fintype I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {c : ℝ}
local notation "Y" => I→ℝ
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB
local notation "H" => F×Y

def bookVectorHorizontalCurvatureBilin (α : I→Form F Z 1)
    (i : I) (z : Z) : LinearMap.BilinForm ℝ H :=
  bookNativeCouplingTensorBilin ((Form.exteriorDerivative (α i) z).compContinuousLinearMap
    (ContinuousLinearMap.fst ℝ F Y))

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem book_vector_horizontal_curvature_bilin_eval (α : I→Form F Z 1)
    (i : I) (z : Z) (u v : H) :
    bookVectorHorizontalCurvatureBilin α i z u v=
      Form.eval₂ (Form.exteriorDerivative (α i)) z u.1 v.1 := by
  rw [bookVectorHorizontalCurvatureBilin,book_native_coupling_tensor_bilin_eval,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change (Form.exteriorDerivative (α i) z) (fun j : Fin 2 => (![u,v] j).1)=
    (Form.exteriorDerivative (α i) z) ![u.1,v.1]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem book_actual_model_bilin_affine
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth)
    (hc : 0<c) (z : Z) (t : VB) :
    let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
    let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
    bookNativeCouplingTensorBilin (Ω (z,t))=
      bookVectorAffineBilin (bookNativeCouplingTensorBilin (Ω (z,t₀)))
        (fun i => bookVectorHorizontalCurvatureBilin α i z) (t:Y) := by
  let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
  let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change bookNativeCouplingTensorBilin (Ω (z,t)) u v=
    bookVectorAffineBilin (bookNativeCouplingTensorBilin (Ω (z,t₀)))
      (fun i => bookVectorHorizontalCurvatureBilin α i z) (t:Y) u v
  simp only [bookVectorAffineBilin,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    book_native_coupling_tensor_bilin_eval,book_vector_horizontal_curvature_bilin_eval]
  change Form.eval₂ Ω (z,t) u v=
    Form.eval₂ Ω (z,t₀) u v-∑ i,(t:Y) i*Form.eval₂ (Form.exteriorDerivative (α i)) z u.1 v.1
  rw [actual_native_vector_coupling_form_eval β α hα,actual_native_vector_coupling_form_eval β α hα]
  have ht₀ (i : I) : (t₀:Y) i=0 := rfl
  simp only [ht₀,zero_mul,sub_zero]
  rw [Finset.sum_sub_distrib]
  ring

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z] in
private theorem book_vector_coupling_one_zero (a : Form F Z 1) (z : Z) :
    Form.eval₁ a z 0=0 := by
  let T : F [⋀^Fin 1]→L[ℝ]ℝ := a z
  change T ![(0:F)]=0
  exact (nativeOneCovector_eval T 0).symm.trans (map_zero _)

omit [FiniteDimensional ℝ F] in
private theorem book_vector_curvature_two_eq_zero
    (A : F [⋀^Fin 2]→L[ℝ]ℝ) (u v : F) (h : u=0 ∨ v=0) : A ![u,v]=0 := by
  rcases h with h|h
  · exact A.toAlternatingMap.map_coord_zero 0 (by simpa using h)
  · exact A.toAlternatingMap.map_coord_zero 1 (by simpa using h)

/-- Actual isotropy of the pure moment-coordinate directions. -/
theorem book_actual_vector_coupling_vertical_pair_zero
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth)
    (z : Z) (t : VB) (u v : H) (hu : u.1=0) (hv : v.1=0) :
    bookNativeCouplingTensorBilin (actualNativeVectorCouplingForm (A:=VB) β α (z,t)) u v=0 := by
  let Ω : Form H N 2 := actualNativeVectorCouplingForm (A:=VB) β α
  let R : F [⋀^Fin 2]→L[ℝ]ℝ := β z
  have hβ : Form.eval₂ β z (0:F) 0=0 :=
    book_vector_curvature_two_eq_zero (F:=F) R 0 0 (Or.inl rfl)
  have hC (i : I) : Form.eval₂ (Form.exteriorDerivative (α i)) z (0:F) 0=0 := by
    let Q : F [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative (α i) z
    exact book_vector_curvature_two_eq_zero (F:=F) Q 0 0 (Or.inl rfl)
  rw [book_native_coupling_tensor_bilin_eval]
  change Form.eval₂ Ω (z,t) u v=0
  rw [actual_native_vector_coupling_form_eval β α hα,hu,hv,hβ]
  simp only [book_vector_coupling_one_zero,zero_mul,mul_zero,hC,sub_zero,Finset.sum_const_zero,add_zero]

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem book_actual_vector_horizontal_curvature_zero
    (α : I→Form F Z 1) (i : I) (z : Z) (u v : H) (h : u.1=0 ∨ v.1=0) :
    bookVectorHorizontalCurvatureBilin α i z u v=0 := by
  rw [book_vector_horizontal_curvature_bilin_eval]
  let T : F [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative (α i) z
  exact book_vector_curvature_two_eq_zero (F:=F) T u.1 v.1 h

section NativeND
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

theorem book_actual_coupling_tensor_nondegenerate
    (A : Form E M 2) (hA : A.IsNondegenerate) (p : M) (u : E)
    (hu : ∀ v : E,bookNativeCouplingTensorBilin (E:=E) (A p) u v=0) : u=0 := by
  have h (v : E) : Form.eval₂ A p u v=0 := by
    let T : E [⋀^Fin 2]→L[ℝ]ℝ := A p
    exact (book_native_coupling_tensor_bilin_eval T u v).symm.trans (hu v)
  exact hA p u h
end NativeND

#print axioms book_native_coupling_tensor_bilin_eval
#print axioms book_actual_model_bilin_affine
#print axioms book_actual_vector_coupling_vertical_pair_zero
#print axioms book_actual_vector_horizontal_curvature_zero
#print axioms book_actual_coupling_tensor_nondegenerate
end CannasHarness.Smooth.Ch30BookCircle
