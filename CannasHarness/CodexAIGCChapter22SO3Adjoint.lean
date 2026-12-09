import CannasHarness.CodexAIGCChapter22SO3Exponential

/-! Cannas da Silva §22.4 PDF145:b003 (algebraic adjoint identification)
and 146:b001 (angular momentum). This uses actual matrix conjugation and
the dual of the skew-matrix axis model, not a derivative-defined coadjoint
representation of an installed SO(3) manifold. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix

namespace CannasHarness.Smooth.Ch22AngularMomentum
open Ch18Gradient Matrix
local notation "V" => Coordinates 3
local notation "P" => Phase 3
local notation "A" => Matrix (Fin 3) (Fin 3) ℝ

/-- Unbundled matrix conjugation on the actual SO(3) group. -/
def axisConjugate (g : SO3) (B : A) : A :=
  (g.val : A) * B * (g⁻¹).val

private theorem axis_eval (a x : V) :
    WithLp.toLp 2 (axisMatrix a *ᵥ x.ofLp) = cross a x := by
  ext i
  fin_cases i <;> simp [axisMatrix, cross, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem turn_inv_cancel (g : SO3) (x : V) :
    turn g (turn g⁻¹ x) = x := by
  change WithLp.toLp 2 ((g.val : A) *ᵥ ((g⁻¹).val *ᵥ x.ofLp)) = x
  rw [mulVec_mulVec, show (g.val : A) * (g⁻¹).val = 1 from
    congrArg Subtype.val (mul_inv_cancel g), one_mulVec]

/-- Under the actual skew-axis identification, genuine matrix conjugation
is exactly ordinary vector rotation, not its inverse. -/
theorem axis_conjugate (g : SO3) (a : V) :
    axisConjugate g (axisMatrix a) = axisMatrix (turn g a) := by
  apply ext_iff_mulVec.mpr
  intro v
  let x : V := WithLp.toLp 2 v
  have h := cross_turn g a (turn g⁻¹ x)
  rw [turn_inv_cancel] at h
  rw [← axis_eval, ← axis_eval] at h
  have hh := congrArg WithLp.ofLp h
  unfold axisConjugate
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact hh.symm

/-- All real skew-symmetric three-by-three matrices form the actual axis
submodule in which the algebraic conjugation acts. -/
def skew3 : Submodule ℝ A where
  carrier := {B | Bᵀ = -B}
  zero_mem' := by simp
  add_mem' := fun hB hC ↦ by
    change _ᵀ = -_ at hB hC ⊢
    rw [transpose_add, hB, hC, neg_add]
  smul_mem' t := fun hB ↦ by
    change _ᵀ = -_ at hB ⊢
    rw [transpose_smul, hB, smul_neg]

private theorem axis_skew (a : V) : axisMatrix a ∈ skew3 := by
  change (axisMatrix a)ᵀ = -axisMatrix a
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisMatrix]

/-- Inverse axis coordinates for the actual skew matrix, with signs fixed by
the cross-product orientation used in the book. -/
def matrixAxis (B : skew3) : V := WithLp.toLp 2 ![B.val 2 1, B.val 0 2, B.val 1 0]

private theorem matrixAxis_left (a : V) :
    matrixAxis ⟨axisMatrix a, axis_skew a⟩ = a := by
  ext i
  fin_cases i <;> rfl

private theorem matrixAxis_right (B : skew3) : axisMatrix (matrixAxis B) = B.val := by
  have h : B.valᵀ = -B.val := B.property
  have hs (i j : Fin 3) : B.val j i = -B.val i j :=
    congrArg (fun M : A ↦ M i j) h
  have hdiag (i : Fin 3) : B.val i i = 0 := by linarith only [hs i i]
  ext i j
  fin_cases i <;> fin_cases j
  · exact (hdiag 0).symm
  · exact (hs 1 0).symm
  · rfl
  · rfl
  · exact (hdiag 1).symm
  · exact (hs 2 1).symm
  · exact (hs 0 2).symm
  · rfl
  · exact (hdiag 2).symm

/-- Exact vector-space axis coordinates of skew matrices. -/
def axisEquiv : V ≃ₗ[ℝ] skew3 where
  toFun a := ⟨axisMatrix a, axis_skew a⟩
  invFun := matrixAxis
  left_inv := matrixAxis_left
  right_inv B := Subtype.ext (matrixAxis_right B)
  map_add' a b := by
    apply Subtype.ext
    change axisMatrix (a+b) = axisMatrix a + axisMatrix b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisMatrix, add_comm]
  map_smul' t a := by
    apply Subtype.ext
    change axisMatrix (t • a) = t • axisMatrix a
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisMatrix, smul_eq_mul]

/-- The usual rotating-vector action is the matrix adjoint on every skew
matrix: this also proves that conjugation preserves the actual submodule. -/
theorem skewAdjoint_value (g : SO3) (B : skew3) :
    axisConjugate g B.val = (axisEquiv (turn g (axisEquiv.symm B))).val := by
  change axisConjugate g B.val = axisMatrix (turn g (matrixAxis B))
  rw [← axis_conjugate, matrixAxis_right]

/-- The printed angular momentum is equivariant against the algebraic
inverse adjoint on the skew model, using the exact axis dual identification. -/
theorem angularMomentum_inverse_adjoint (g : SO3) (p : P) (B : skew3) :
    angularMomentum (phaseTurn g p) (matrixAxis B) =
      angularMomentum p (matrixAxis
        ⟨axisConjugate g⁻¹ B.val, by rw [skewAdjoint_value]; exact (axisEquiv _).property⟩) := by
  rw [angularMomentum_turn_dual]
  have hv := skewAdjoint_value g⁻¹ B
  change axisConjugate g⁻¹ B.val = axisMatrix (turn g⁻¹ (matrixAxis B)) at hv
  have he : (⟨axisConjugate g⁻¹ B.val, by rw [skewAdjoint_value]; exact (axisEquiv _).property⟩ : skew3) =
      ⟨axisMatrix (turn g⁻¹ (matrixAxis B)), axis_skew _⟩ := Subtype.ext hv
  rw [he, matrixAxis_left]

/-- The genuine matrix-conjugation group action on all skew matrices. -/
@[reducible] def skewConjugation : MulAction SO3 skew3 where
  smul g B := ⟨axisConjugate g B.val, by rw [skewAdjoint_value]; exact (axisEquiv _).property⟩
  one_smul B := by
    apply Subtype.ext
    change axisConjugate 1 B.val = B.val
    simp [axisConjugate]
  mul_smul g h B := by
    apply Subtype.ext
    change axisConjugate (g * h) B.val = axisConjugate g (axisConjugate h B.val)
    simp [axisConjugate, mul_assoc]

#print axioms skewConjugation

#print axioms axisEquiv
#print axioms axis_conjugate
#print axioms skewAdjoint_value
#print axioms angularMomentum_inverse_adjoint
end CannasHarness.Smooth.Ch22AngularMomentum
