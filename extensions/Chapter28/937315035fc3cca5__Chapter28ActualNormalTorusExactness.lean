import CannasHarness.Chapter28SelectedIntegralSurjectivity
import CannasHarness.Chapter28IntegerTorusKernel

/-! A raw finite-H entry: selected basis containment, integral
surjectivity, actual monomial torus surjectivity, and actual connected
kernel from one genuine integral orthant germ. No realization or
unique symplectic quotient is assumed or claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28OrthantSelectedSupports
open CannasHarness.Chapter28SelectedIntegralKernel
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28IntegerTorusKernel
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D]
  [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (B : Basis J ℤ Gamma)
  (s : Finset I)

/-- Original selected normals in the actual integral basis, with no
replacement of their ambient covectors. -/
def actualSelectedNormalCoordinates : s→J→ℤ :=
  fun i j ↦ B.repr (normal i.val) j

omit [FiniteDimensional ℝ D] [NormedSpace ℝ D] [DecidableEq J] in
theorem actualSelectedNormalCoordinates_map (z : s→ℤ) :
    literalIntegerNormalMap (actualSelectedNormalCoordinates Gamma normal B s) z=
      B.equivFun (actualSelectedIntegralNormalMap Gamma normal s z) := by
  classical
  ext j
  simp only [literalIntegerNormalMap,actualSelectedNormalCoordinates,
    actualSelectedIntegralNormalMap,LinearMap.coe_mk,AddHom.coe_mk,Basis.equivFun_apply,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

omit [FiniteDimensional ℝ D] [NormedSpace ℝ D] [DecidableEq J] in
theorem actualSelectedNormalCoordinates_surjective
    (hOnto : Function.Surjective (actualSelectedIntegralNormalMap Gamma normal s)) :
    Function.Surjective (literalIntegerNormalMap (actualSelectedNormalCoordinates Gamma normal B s)) := by
  intro a
  obtain ⟨z,hz⟩ := hOnto (B.equivFun.symm a)
  refine ⟨z,?_⟩
  rw [actualSelectedNormalCoordinates_map,hz,B.equivFun.apply_symm_apply]

variable (c : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P)
  (C : (D→L[ℝ]ℝ)≃L[ℝ](J→ℝ)) (hC : ∀j x,x (B j).val=C x j)
  (p : D→L[ℝ]ℝ) (U : Set (D→L[ℝ]ℝ)) (hU : IsOpen U) (hpU : p∈U)
  (hGerm : ∀x∈U,x∈P ↔ ∀j,C (x-p) j≤0)
  (hPrimitive : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)

include hC hU hpU hGerm hPrimitive in
/-- The unchanged selected normal torus has a genuine surjective
homomorphism and genuine path-connected kernel in standard Circle
coordinates. The integer-onto step is internally proved geometrically. -/
theorem actual_selected_normal_torus_exactness :
    Function.Surjective (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)) ∧
    PathConnectedSpace (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker := by
  have hz := actual_selected_integral_normal_surjective Gamma normal c P S B C hC p U
    hU hpU hGerm hPrimitive
  have hA := actualSelectedNormalCoordinates_surjective Gamma normal B S.indices hz
  exact ⟨actual_integer_onto_implies_torus_onto _ hA,
    actual_integer_torus_kernel_pathConnectedSpace _ hA⟩

include hC hU hpU hGerm in
/-- Raw entry from the finite-H carrier. Zero/redundant original
supports are permitted; only NONZERO original lattice normals must be
primitive. The irredundant selection is constructed, not supplied. -/
theorem actual_finite_halfspace_orthant_integral_torus_exactness [Fintype I]
    (hP : P={x | ∀i,x (normal i).val≤c i})
    (hPrim : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P hP
    (∀j,∃i∈S0.indices,normal i=B j) ∧
    Function.Surjective (actualSelectedIntegralNormalMap Gamma normal S0.indices) ∧
    Function.Surjective (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S0.indices)) ∧
    PathConnectedSpace (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S0.indices)).ker := by
  let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P hP
  have hpP := orthant_vertex_feasible P C p U hpU hGerm
  have hpLe : ∀i∈S0.indices,p (normal i).val≤c i := by
    simpa only [S0.carrier,selectedHalfspaceCarrier,mem_setOf_eq,
      actualOriginalNormalEvaluation,ContinuousLinearMap.apply_apply] using hpP
  have hPrim0 : ∀i∈S0.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k := by
    intro i hi
    apply hPrim i
    intro h0
    obtain ⟨w,_,hw⟩ := S0.independent_violation i hi
    have hpp := hpLe i hi
    change c i<w (normal i).val at hw
    rw [h0] at hpp hw
    change p (0 : D)≤c i at hpp
    change c i<w (0 : D) at hw
    rw [map_zero] at hpp hw
    exact (not_lt_of_ge hpp) hw
  exact ⟨actual_selected_normals_contain_integral_basis Gamma normal c P S0 B C hC p U
      hU hpU hGerm hPrim0,
    actual_selected_integral_normal_surjective Gamma normal c P S0 B C hC p U
      hU hpU hGerm hPrim0,
    actual_selected_normal_torus_exactness Gamma normal B c P S0 C hC p U hU hpU hGerm hPrim0⟩

end CannasHarness.Chapter28ActualNormalTorusExactness
