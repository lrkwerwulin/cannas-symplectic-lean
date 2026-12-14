import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-! The actual real 2×2 determinant-one orthogonal matrices, with the
standard complex circle parametrization in their own matrix coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix
open Matrix
namespace CannasHarness.Smooth.Ch26Orthogonal

abbrev ActualSO2 := Matrix.specialOrthogonalGroup (Fin 2) ℝ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Direct matrix representation of multiplication by the unit complex number. -/
def rotationMatrix (z : ℂ) : Mat2 := !![z.re,-z.im; z.im,z.re]

def rotationSO2 (z : Circle) : ActualSO2 :=
  ⟨rotationMatrix z, by
    unfold rotationMatrix
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl,rfl,?_⟩
    have h := Circle.normSq_coe z
    change (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 at h
    nlinarith⟩

theorem rotationSO2_coe (z : Circle) :
    (rotationSO2 z : Mat2) = !![(z : ℂ).re,-(z : ℂ).im; (z : ℂ).im,(z : ℂ).re] := rfl

/-- The inverse reads the first column of the original matrix. -/
def circleOfSO2 (A : ActualSO2) : Circle :=
  ⟨⟨(A : Mat2) 0 0,(A : Mat2) 1 0⟩, by
    obtain ⟨_,h01,hN⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.property
    let z : ℂ := ⟨(A : Mat2) 0 0,(A : Mat2) 1 0⟩
    have hz : Complex.normSq z = 1 := by
      change (A : Mat2) 0 0 * (A : Mat2) 0 0 + (A : Mat2) 1 0 * (A : Mat2) 1 0 = 1
      rw [h01] at hN
      nlinarith [hN]
    change z ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm,←sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ←Complex.normSq_eq_norm_sq,hz,one_pow]⟩

theorem circleOfSO2_coe (A : ActualSO2) :
    (circleOfSO2 A : ℂ) = ⟨(A : Mat2) 0 0,(A : Mat2) 1 0⟩ := rfl

theorem circleOfSO2_rotation (z : Circle) : circleOfSO2 (rotationSO2 z) = z := by
  apply Circle.ext
  apply Complex.ext <;> rfl

theorem rotation_circleOfSO2 (A : ActualSO2) : rotationSO2 (circleOfSO2 A) = A := by
  apply Subtype.ext
  obtain ⟨hD,hN,_⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp A.property
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact hN.symm
  · rfl
  · exact hD

theorem rotationMatrix_mul (z w : ℂ) : rotationMatrix (z*w) = rotationMatrix z * rotationMatrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

def actualCircleSO2MulEquiv : Circle ≃* ActualSO2 where
  toFun := rotationSO2
  invFun := circleOfSO2
  left_inv := circleOfSO2_rotation
  right_inv := rotation_circleOfSO2
  map_mul' z w := Subtype.ext (rotationMatrix_mul (z : ℂ) (w : ℂ))

theorem rotationMatrix_continuous : Continuous rotationMatrix := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_re
  · exact Complex.continuous_im.neg
  · exact Complex.continuous_im
  · exact Complex.continuous_re

theorem rotationSO2_continuous : Continuous rotationSO2 :=
  (rotationMatrix_continuous.comp continuous_subtype_val).subtype_mk _

theorem circleOfSO2_continuous : Continuous circleOfSO2 := by
  let f : ActualSO2 → Mat2 := (↑)
  have hf : Continuous f := continuous_subtype_val
  have hpair : Continuous (fun A : ActualSO2 => (f A 0 0,f A 1 0)) :=
    (hf.matrix_elem _ _).prodMk (hf.matrix_elem _ _)
  exact (Complex.equivRealProdCLM.symm.continuous.comp hpair).subtype_mk _

/-- The topological groups agree on the actual original matrix topology. -/
def actualSO2CircleHomeo : ActualSO2 ≃ₜ Circle where
  toEquiv := actualCircleSO2MulEquiv.symm.toEquiv
  continuous_toFun := circleOfSO2_continuous
  continuous_invFun := rotationSO2_continuous

theorem actualSO2_circleHomeo_mul (A B : ActualSO2) :
    actualSO2CircleHomeo (A*B) = actualSO2CircleHomeo A * actualSO2CircleHomeo B :=
  map_mul actualCircleSO2MulEquiv.symm A B

theorem actualSO2_circleHomeo_inv (A : ActualSO2) :
    actualSO2CircleHomeo A⁻¹ = (actualSO2CircleHomeo A)⁻¹ :=
  map_inv actualCircleSO2MulEquiv.symm A

theorem actualSO2_commutative (A B : ActualSO2) : A*B = B*A := by
  apply actualSO2CircleHomeo.injective
  rw [actualSO2_circleHomeo_mul,actualSO2_circleHomeo_mul,mul_comm]

#print axioms rotationSO2_coe
#print axioms actualCircleSO2MulEquiv
#print axioms actualSO2CircleHomeo
#print axioms actualSO2_commutative
end CannasHarness.Smooth.Ch26Orthogonal
