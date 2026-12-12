import CannasHarness.Chapter28ActualNormalTorusExactness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Module Topology
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28OrthantSelectedSupports
open CannasHarness.Chapter28SelectedIntegralKernel
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness

namespace CannasHarness.NormalTorusRawAudit.Geometry
variable {V I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype J] [DecidableEq J]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
  (S : ActualIrredundantHalfspaceSelection L c P) (C : V≃L[ℝ](J→ℝ))
  (p : V) (U : Set V) (hU : IsOpen U) (hpU : p∈U)
  (hGerm : ∀x∈U,x∈P ↔ ∀j,C (x-p) j≤0)
include hpU hGerm in
example : p∈P := orthant_vertex_feasible P C p U hpU hGerm
include hU hpU hGerm in
example (i : I) (hi : i∈S.indices) (ha : L i p=c i) (j : J) :
    0≤L i (C.symm (Pi.single j 1)) :=
  actual_active_support_coeff_nonnegative L c P S C p U hU hpU hGerm i hi ha j
include hU hpU hGerm in
example (j : J) : ∃i∈S.indices,L i p=c i ∧ ∃a : ℝ,0<a ∧ ∀x : V,L i x=a*C x j :=
  actual_coordinate_facet_has_selected_support L c P S C p U hU hpU hGerm j
end CannasHarness.NormalTorusRawAudit.Geometry

namespace CannasHarness.NormalTorusRawAudit.Selected
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D]
  [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (c : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P)
  (B : Basis J ℤ Gamma) (C : (D→L[ℝ]ℝ)≃L[ℝ](J→ℝ))
  (hC : ∀j x,x (B j).val=C x j) (p : D→L[ℝ]ℝ) (U : Set (D→L[ℝ]ℝ)) (hU : IsOpen U) (hpU : p∈U)
  (hGerm : ∀x∈U,x∈P ↔ ∀j,C (x-p) j≤0)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
omit [FiniteDimensional ℝ D] in
include hC in
example (a : Gamma) (j : J) : (C.symm (Pi.single j 1)) a.val=(B.repr a j : ℝ) :=
  actual_lattice_normal_coordinate Gamma B C hC a j
include hC hU hpU hGerm hPrim
example (j : J) : ∃i∈S.indices,normal i=B j :=
  actual_selected_normals_contain_integral_basis Gamma normal c P S B C hC p U hU hpU hGerm hPrim j
example (j : J) : normal (actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U
    hU hpU hGerm hPrim j).val=B j :=
  actualSelectedIntegralBasisIndex_value Gamma normal c P S B C hC p U hU hpU hGerm hPrim j
example : Function.Injective (actualSelectedIntegralBasisIndex Gamma normal c P S B C hC p U
    hU hpU hGerm hPrim) :=
  actualSelectedIntegralBasisIndex_injective Gamma normal c P S B C hC p U hU hpU hGerm hPrim
example : (actualSelectedIntegralNormalMap Gamma normal S.indices).comp
    (actualSelectedIntegralNormalRightInverse Gamma normal c P S B C hC p U hU hpU hGerm hPrim)=LinearMap.id :=
  actual_selected_integral_normal_right_inverse Gamma normal c P S B C hC p U hU hpU hGerm hPrim
example : Function.Surjective (actualSelectedIntegralNormalMap Gamma normal S.indices) :=
  actual_selected_integral_normal_surjective Gamma normal c P S B C hC p U hU hpU hGerm hPrim
example : Function.Surjective (literalIntegerNormalMap (actualSelectedNormalCoordinates Gamma normal B S.indices)) :=
  actualSelectedNormalCoordinates_surjective Gamma normal B S.indices
    (actual_selected_integral_normal_surjective Gamma normal c P S B C hC p U hU hpU hGerm hPrim)
example : Function.Surjective (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)) :=
  (actual_selected_normal_torus_exactness Gamma normal B c P S C hC p U hU hpU hGerm hPrim).1
example : PathConnectedSpace (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker :=
  (actual_selected_normal_torus_exactness Gamma normal B c P S C hC p U hU hpU hGerm hPrim).2
example : ConnectedSpace (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker := by
  letI := (actual_selected_normal_torus_exactness Gamma normal B c P S C hC p U hU hpU hGerm hPrim).2
  infer_instance
end CannasHarness.NormalTorusRawAudit.Selected

namespace CannasHarness.NormalTorusRawAudit.RawFiniteH
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D]
  [Fintype I] [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (B : Basis J ℤ Gamma)
  (c : I→ℝ) (P : Set (D→L[ℝ]ℝ)) (C : (D→L[ℝ]ℝ)≃L[ℝ](J→ℝ))
  (hC : ∀j x,x (B j).val=C x j) (p : D→L[ℝ]ℝ) (U : Set (D→L[ℝ]ℝ)) (hU : IsOpen U) (hpU : p∈U)
  (hGerm : ∀x∈U,x∈P ↔ ∀j,C (x-p) j≤0)
  (hP : P={x | ∀i,x (normal i).val≤c i})
  (hPrim : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
include hC hU hpU hGerm hPrim
example : ∀j,∃i∈(actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P hP).indices,normal i=B j :=
  (actual_finite_halfspace_orthant_integral_torus_exactness Gamma normal B c P C hC p U hU hpU hGerm hP hPrim).1
example : Function.Surjective (actualSelectedIntegralNormalMap Gamma normal (actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P hP).indices) :=
  (actual_finite_halfspace_orthant_integral_torus_exactness Gamma normal B c P C hC p U hU hpU hGerm hP hPrim).2.1
example : Function.Surjective (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B (actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P hP).indices)) :=
  (actual_finite_halfspace_orthant_integral_torus_exactness Gamma normal B c P C hC p U hU hpU hGerm hP hPrim).2.2.1
example : PathConnectedSpace (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B (actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P hP).indices)).ker :=
  (actual_finite_halfspace_orthant_integral_torus_exactness Gamma normal B c P C hC p U hU hpU hGerm hP hPrim).2.2.2
end CannasHarness.NormalTorusRawAudit.RawFiniteH

namespace CannasHarness.NormalTorusRawAudit.Native
variable {J K : Type*} [Fintype J] [Fintype K]
  (A : J→K→ℤ) (hOnto : Function.Surjective (literalIntegerNormalMap A))
include hOnto
example : Function.Surjective (literalRealNormalMap A) := actual_integer_onto_implies_real_onto A hOnto
example : Function.Surjective (literalIntegerTorusMap A) := actual_integer_onto_implies_torus_onto A hOnto
example (z : (literalIntegerTorusMap A).ker) :
    ∃v : (literalRealNormalMap A).ker,nativeProductExp v.val=z.val := actual_torus_kernel_real_lift A hOnto z
example : Function.Surjective (actualKernelExponential A) := actualKernelExponential_surjective A hOnto
example (z : (literalIntegerTorusMap A).ker) : Nonempty (Path 1 z) := ⟨actualIntegerKernelPathFromOne A hOnto z⟩
example : PathConnectedSpace (literalIntegerTorusMap A).ker := actual_integer_torus_kernel_pathConnectedSpace A hOnto
example : ConnectedSpace (literalIntegerTorusMap A).ker := actual_integer_torus_kernel_connectedSpace A hOnto
end CannasHarness.NormalTorusRawAudit.Native

namespace CannasHarness.NormalTorusRawAudit.Calibration
/-- A genuine nontrivial standard kernel: z0*z1=1. -/
def SumNormals : Fin 2→Fin 1→ℤ := fun _ _ ↦ 1
theorem sum_normals_onto : Function.Surjective (literalIntegerNormalMap SumNormals) := by
  intro a
  refine ⟨fun j ↦ if j=0 then a 0 else 0,?_⟩
  ext k
  have hk : k=0 := Fin.eq_zero k
  subst k
  simp [literalIntegerNormalMap,SumNormals,Fin.sum_univ_two]
example : PathConnectedSpace (literalIntegerTorusMap SumNormals).ker :=
  actual_integer_torus_kernel_pathConnectedSpace SumNormals sum_normals_onto
example : Function.Surjective (literalIntegerTorusMap SumNormals) :=
  actual_integer_onto_implies_torus_onto SumNormals sum_normals_onto
example (z : Circle) : literalIntegerTorusMap SumNormals ![z,z⁻¹]=1 := by
  ext k
  simp [literalIntegerTorusMap,SumNormals,Fin.prod_univ_two]
example (z : (literalIntegerTorusMap SumNormals).ker) : Nonempty (Path 1 z) :=
  ⟨actualIntegerKernelPathFromOne SumNormals sum_normals_onto z⟩
/-- Neither column generates Z by itself, but 2 and 3 together do.
This checks the genuine winding correction rather than a hidden
coordinate-projection assumption. -/
def BezoutNormals : Fin 2→Fin 1→ℤ := fun j _ ↦ if j=0 then 2 else 3
theorem bezout_normals_onto : Function.Surjective (literalIntegerNormalMap BezoutNormals) := by
  intro a
  refine ⟨fun j ↦ if j=0 then -a 0 else a 0,?_⟩
  ext k
  have hk : k=0 := Fin.eq_zero k
  subst k
  simp [literalIntegerNormalMap,BezoutNormals,Fin.sum_univ_two]
  ring
example : PathConnectedSpace (literalIntegerTorusMap BezoutNormals).ker :=
  actual_integer_torus_kernel_pathConnectedSpace BezoutNormals bezout_normals_onto
example : Function.Surjective (literalIntegerTorusMap BezoutNormals) :=
  actual_integer_onto_implies_torus_onto BezoutNormals bezout_normals_onto
example (z : (literalIntegerTorusMap BezoutNormals).ker) :
    ∃v : (literalRealNormalMap BezoutNormals).ker,nativeProductExp v.val=z.val :=
  actual_torus_kernel_real_lift BezoutNormals bezout_normals_onto z
example : PathConnectedSpace (literalIntegerTorusMap (fun (_ : Fin 1) (k : Fin 0) ↦ Fin.elim0 k)).ker := by
  apply actual_integer_torus_kernel_pathConnectedSpace
  intro z
  refine ⟨0,?_⟩
  ext k
  exact Fin.elim0 k
end CannasHarness.NormalTorusRawAudit.Calibration
#print axioms CannasHarness.Chapter28ActualNormalTorusExactness.actualSelectedNormalCoordinates
#print axioms CannasHarness.Chapter28ActualNormalTorusExactness.actualSelectedNormalCoordinates_map
#print axioms CannasHarness.Chapter28ActualNormalTorusExactness.actualSelectedNormalCoordinates_surjective
#print axioms CannasHarness.Chapter28ActualNormalTorusExactness.actual_selected_normal_torus_exactness
#print axioms CannasHarness.Chapter28ActualNormalTorusExactness.actual_finite_halfspace_orthant_integral_torus_exactness
#print axioms CannasHarness.Chapter28IntegerTorusKernel.literalIntegerNormalMap
#print axioms CannasHarness.Chapter28IntegerTorusKernel.literalRealNormalMap
#print axioms CannasHarness.Chapter28IntegerTorusKernel.literalIntegerTorusMap
#print axioms CannasHarness.Chapter28IntegerTorusKernel.literalIntegerTorusMap_continuous
#print axioms CannasHarness.Chapter28IntegerTorusKernel.nativeProductExp
#print axioms CannasHarness.Chapter28IntegerTorusKernel.nativeProductExp_continuous
#print axioms CannasHarness.Chapter28IntegerTorusKernel.nativeProductExp_zero
#print axioms CannasHarness.Chapter28IntegerTorusKernel.nativeProductExp_sub
#print axioms CannasHarness.Chapter28IntegerTorusKernel.literalIntegerTorusMap_exp
#print axioms CannasHarness.Chapter28IntegerTorusKernel.literalRealNormalMap_integer_cast
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actual_integer_onto_implies_real_onto
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actual_integer_onto_implies_torus_onto
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actual_torus_kernel_real_lift
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actualKernelExponential
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actualKernelExponential_continuous
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actualKernelExponential_surjective
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actualIntegerKernelPathFromOne
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actual_integer_torus_kernel_pathConnectedSpace
#print axioms CannasHarness.Chapter28IntegerTorusKernel.actual_integer_torus_kernel_connectedSpace
#print axioms CannasHarness.Chapter28OrthantSelectedSupports.orthant_vertex_feasible
#print axioms CannasHarness.Chapter28OrthantSelectedSupports.actual_active_support_coeff_nonnegative
#print axioms CannasHarness.Chapter28OrthantSelectedSupports.actual_coordinate_facet_has_selected_support
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actualOriginalNormalEvaluation
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actual_lattice_normal_coordinate
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actual_selected_normals_contain_integral_basis
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actualSelectedIntegralBasisIndex
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actualSelectedIntegralBasisIndex_value
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actualSelectedIntegralBasisIndex_injective
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actualSelectedIntegralNormalRightInverse
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actual_selected_integral_normal_right_inverse
#print axioms CannasHarness.Chapter28SelectedIntegralSurjectivity.actual_selected_integral_normal_surjective
#print axioms CannasHarness.NormalTorusRawAudit.Calibration.SumNormals
#print axioms CannasHarness.NormalTorusRawAudit.Calibration.sum_normals_onto
#print axioms CannasHarness.NormalTorusRawAudit.Calibration.BezoutNormals
#print axioms CannasHarness.NormalTorusRawAudit.Calibration.bezout_normals_onto
