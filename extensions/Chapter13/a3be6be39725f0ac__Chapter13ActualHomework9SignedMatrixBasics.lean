import CannasHarness.Chapter13ActualHomework9PsiFixedBlocks
import CannasHarness.Chapter13ActualHomework9SymmetricMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.Prod

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]
variable (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
variable (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)

def bookDualLagrangianBasis : Basis ι ℝ L₀ :=
  b.dualBasis.map (bookLagrangianCrossPairingEquiv Ω R.1 L₀ hR h₀ R.2.disjoint.symm).symm

theorem bookDualLagrangianBasis_repr (a : L₀) (i : ι) :
    (bookDualLagrangianBasis Ω L₀ h₀ R hR b).repr a i=Ω (b i) a := by
  let e := bookLagrangianCrossPairingEquiv Ω R.1 L₀ hR h₀ R.2.disjoint.symm
  change b.dualBasis.repr (e.symm.symm a) i=_
  rw [LinearEquiv.symm_symm,b.dualBasis_repr]
  rfl

theorem bookDualLagrangianBasis_eval (r : R.1) (i : ι) :
    Ω r (bookDualLagrangianBasis Ω L₀ h₀ R hR b i)=b.repr r i := by
  let e := bookLagrangianCrossPairingEquiv Ω R.1 L₀ hR h₀ R.2.disjoint.symm
  change e (e.symm (b.dualBasis i)) r=_
  rw [e.apply_symm_apply,b.dualBasis_apply]


theorem bookActualSlope_plain_matrix (alt : Ω.IsAlt) (S : R.1→ₗ[ℝ] L₀) :
    LinearMap.toMatrix b (bookDualLagrangianBasis Ω L₀ h₀ R hR b) S =
      -bookSlopeMatrix Ω L₀ h₀ R hR b S := by
  ext i j
  rw [LinearMap.toMatrix_apply,bookDualLagrangianBasis_repr,Matrix.neg_apply,
    bookSlopeMatrix_apply Ω alt]
  exact (alt.neg_eq (S (b j) : V) (b i : V)).symm

theorem bookActualMetricBridge_plain_matrix (alt : Ω.IsAlt) (G : BookPositiveMetrics L₀) :
    let b₀ := bookDualLagrangianBasis Ω L₀ h₀ R hR b
    LinearMap.toMatrix b₀ b (bookReferenceMetricBridge Ω L₀ h₀ R hR G).toLinearMap =
      -LinearMap.toMatrix b₀ b₀.dualBasis G.1 := by
  let b₀ := bookDualLagrangianBasis Ω L₀ h₀ R hR b
  let C := bookReferenceMetricBridge Ω L₀ h₀ R hR G
  change LinearMap.toMatrix b₀ b C.toLinearMap = -LinearMap.toMatrix b₀ b₀.dualBasis G.1
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.neg_apply,bookFormMatrixEntry,G.2.1]
  rw [←bookReferenceMetricBridge_pair Ω L₀ h₀ R hR G]
  change b.repr (C (b₀ j)) i= -(Ω (b₀ i) (C (b₀ j)))
  rw [alt.neg_eq]
  exact (bookDualLagrangianBasis_eval Ω L₀ h₀ R hR b (C (b₀ j)) i).symm

theorem bookLinearEquiv_matrix_leftInverse {E F : Type u}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (x : Basis ι ℝ E) (y : Basis ι ℝ F) (C : E≃ₗ[ℝ]F) :
    LinearMap.toMatrix y x C.symm.toLinearMap * LinearMap.toMatrix x y C.toLinearMap=1 := by
  rw [←LinearMap.toMatrix_comp x y x]
  have h : C.symm.toLinearMap.comp C.toLinearMap=LinearMap.id := by
    apply LinearMap.ext
    exact C.symm_apply_apply
  rw [h,LinearMap.toMatrix_id]

theorem bookLinearEquiv_matrix_inv {E F : Type u}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (x : Basis ι ℝ E) (y : Basis ι ℝ F) (C : E≃ₗ[ℝ]F) :
    (LinearMap.toMatrix x y C.toLinearMap)⁻¹=LinearMap.toMatrix y x C.symm.toLinearMap :=
  Matrix.inv_eq_left_inv (bookLinearEquiv_matrix_leftInverse x y C)

theorem bookLinearEquiv_matrix_det_ne_zero {E F : Type u}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (x : Basis ι ℝ E) (y : Basis ι ℝ F) (C : E≃ₗ[ℝ]F) :
    (LinearMap.toMatrix x y C.toLinearMap).det≠0 :=
  (Matrix.isUnit_det_of_left_inverse (bookLinearEquiv_matrix_leftInverse x y C)).ne_zero

def bookFixedSymplecticOperatorBasis : Basis (ι ⊕ ι) ℝ V :=
  ((bookDualLagrangianBasis Ω L₀ h₀ R hR b).prod b).map
    (L₀.prodEquivOfIsCompl R.1 R.2)

#print axioms bookActualSlope_plain_matrix
#print axioms bookActualMetricBridge_plain_matrix
#print axioms bookLinearEquiv_matrix_inv
end CannasHarness.Smooth.HW09ActualPsi
