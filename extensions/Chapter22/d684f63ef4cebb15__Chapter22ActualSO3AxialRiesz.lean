import CannasHarness.Chapter22ActualSO3CoadjointAngular

/-! Cannas da Silva §22.4 b003. The actual adjoint and coadjoint
of the real Gram SO(3) manifold are the usual rotations under
explicit continuous linear identifications of its true skew and dual. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology
namespace CannasHarness.Chapter22ActualSO3AxialRiesz

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAdjoint
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentJoint
  Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3NativeAngular

local notation "G" => Chapter22ActualSO3GramIdentityChart.SO3

private theorem orientedAxisMatrix_val (a : Position) :
    (bookAxialSkew a).val = !![0,-a 2,a 1; a 2,0,-a 0; -a 1,a 0,0] := rfl

private theorem bookAxialSkew_injective : Injective bookAxialSkew := by
  intro a b hab
  have h := congrArg Subtype.val hab
  have h0 : a 0 = b 0 := congrFun (congrFun h (2:Fin 3)) (1:Fin 3)
  have h1 : a 1 = b 1 := congrFun (congrFun h (0:Fin 3)) (2:Fin 3)
  have h2 : a 2 = b 2 := congrFun (congrFun h (1:Fin 3)) (0:Fin 3)
  ext i
  fin_cases i <;> assumption

private def bookAxialLinear : Position →ₗ[ℝ] Skew where
  toFun := bookAxialSkew
  map_add' a b := by
    apply Subtype.ext
    change (bookAxialSkew (a+b)).val = (bookAxialSkew a).val+(bookAxialSkew b).val
    rw [orientedAxisMatrix_val,orientedAxisMatrix_val,orientedAxisMatrix_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply] <;> ring
  map_smul' c a := by
    apply Subtype.ext
    change (bookAxialSkew (c • a)).val = c • (bookAxialSkew a).val
    rw [orientedAxisMatrix_val,orientedAxisMatrix_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,smul_eq_mul,mul_neg]

/-- Exactly the oriented axial matrix in the book, on the genuine skew
tangent of the verified Gram chart with no scalar rescaling. -/
def actualAxialIdentification : Position ≃L[ℝ] Skew :=
  (LinearEquiv.ofBijective bookAxialLinear
    ⟨bookAxialSkew_injective,bookAxialSkew_surjective⟩).toContinuousLinearEquiv

theorem actualAxialIdentification_apply (a : Position) :
    actualAxialIdentification a = bookAxialSkew a := rfl

private theorem inverseRotationL (g : G) (x : Position) :
    rotationCLM g⁻¹ (rotationCLM g x) = x :=
  (rotationDiffeomorph g).left_inv x

private theorem inverseRotationR (g : G) (x : Position) :
    rotationCLM g (rotationCLM g⁻¹ x) = x :=
  (rotationDiffeomorph g).right_inv x

private theorem riesz_pair_rotation_inverse (g : G) (x z : Position) :
    rieszCovector x (rotationCLM g⁻¹ z) =
      rieszCovector (rotationCLM g x) z := by
  have h := riesz_rotates_as_inverse_derivative g 0 x
  change (rieszCovector x).comp (mfderiv (𝓘(ℝ,Position)) (𝓘(ℝ,Position))
    (rotationCLM g⁻¹) (rotationCLM g 0)) = rieszCovector (rotationCLM g x) at h
  rw [(rotationCLM g⁻¹).mfderiv_eq] at h
  exact congrArg (fun ξ : Cov ↦ ξ z) h

private theorem rotation_inner_preserved (g : G) (x y : Position) :
    inner ℝ (rotationCLM g x) (rotationCLM g y) = inner ℝ x y := by
  have h := riesz_pair_rotation_inverse g x (rotationCLM g y)
  rw [inverseRotationL] at h
  exact h.symm

private def momentColumns (a b c : Position) : Mat :=
  fun i j ↦ ![a i,b i,c i] j

private theorem momentColumns_rotate (g : G) (a b c : Position) :
    momentColumns (rotationCLM g a) (rotationCLM g b) (rotationCLM g c) =
      g.val * momentColumns a b c := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases j <;> rfl

private theorem oriented_triple (a b c : Position) :
    inner ℝ (bookCross a b) c = (momentColumns a b c).det := by
  rw [Matrix.det_fin_three]
  simp only [momentColumns,PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    Fin.sum_univ_three,bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

/-- The positive determinant of the original rotation preserves the
oriented triple product for the literal signed book cross product. -/
theorem bookCross_rotation (g : G) (x y : Position) :
    bookCross (rotationCLM g x) (rotationCLM g y) = rotationCLM g (bookCross x y) := by
  apply ext_inner_right ℝ
  intro z
  let u := rotationCLM g⁻¹ z
  have hz : rotationCLM g u = z := inverseRotationR g z
  rw [← hz,rotation_inner_preserved,oriented_triple,oriented_triple,momentColumns_rotate,
    Matrix.det_mul,(Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2,one_mul]

private theorem adjoint_tangent_evaluation (g : G) (B : Skew) (v : Position) :
    gramSkewAt v (actualSO3Adjoint g B) =
      rotationCLM g (gramSkewAt (rotationCLM g⁻¹ v) B) := by
  rw [gramSkewAt_coordinates,actualSO3Adjoint_matrix,gramSkewAt_coordinates]
  change WithLp.toLp 2 (((g.val*B.val)*(g⁻¹).val) *ᵥ v.ofLp) =
    WithLp.toLp 2 (g.val *ᵥ (B.val *ᵥ ((g⁻¹).val *ᵥ v.ofLp)))
  simp only [Matrix.mulVec_mulVec,mul_assoc]

/-- The actual Gram-manifold derivative of conjugation, in the literal
axial identification, really is the usual vector rotation. -/
theorem actualAdjoint_is_original_rotation (g : G) (a : Position) :
    actualSO3Adjoint g (actualAxialIdentification a) =
      actualAxialIdentification (rotationCLM g a) := by
  rw [actualAxialIdentification_apply,actualAxialIdentification_apply]
  apply Subtype.ext
  apply (Matrix.toEuclideanLin : Mat ≃ₗ[ℝ] (Position →ₗ[ℝ] Position)).injective
  apply LinearMap.ext
  intro x
  change gramSkewAt x (actualSO3Adjoint g (bookAxialSkew a)) =
    gramSkewAt x (bookAxialSkew (rotationCLM g a))
  rw [adjoint_tangent_evaluation,gramSkewAt_bookAxial,gramSkewAt_bookAxial,
    ← bookCross_rotation,inverseRotationR]

private def covectorToMetricVector : Cov →L[ℝ] Position :=
  ({ toFun := rieszVector
     map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (funext fun _ ↦ rfl)
     map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (funext fun _ ↦ rfl) } :
    Cov →ₗ[ℝ] Position).toContinuousLinearMap

private def bookDualRieszCLM : Position →L[ℝ] NativeSkewDual :=
  ((ContinuousLinearMap.compL ℝ Skew Position ℝ).flip
    actualAxialIdentification.symm.toContinuousLinearMap).comp (innerSL ℝ : Position →L[ℝ] Cov)

private def bookDualRieszInverseCLM : NativeSkewDual →L[ℝ] Position :=
  covectorToMetricVector.comp
    ((ContinuousLinearMap.compL ℝ Position Skew ℝ).flip
      actualAxialIdentification.toContinuousLinearMap)

private theorem bookDualRiesz_left_inv :
    LeftInverse bookDualRieszInverseCLM bookDualRieszCLM := by
  intro x
  change rieszVector (((rieszCovector x).comp actualAxialIdentification.symm.toContinuousLinearMap).comp
      actualAxialIdentification.toContinuousLinearMap) = x
  have h : ((rieszCovector x).comp actualAxialIdentification.symm.toContinuousLinearMap).comp
      actualAxialIdentification.toContinuousLinearMap = rieszCovector x := by
    apply ContinuousLinearMap.ext
    intro a
    change rieszCovector x (actualAxialIdentification.symm (actualAxialIdentification a)) =
      rieszCovector x a
    rw [actualAxialIdentification.symm_apply_apply]
  rw [h,rieszVector_covector]

private theorem bookDualRiesz_right_inv :
    RightInverse bookDualRieszInverseCLM bookDualRieszCLM := by
  intro ξ
  apply ContinuousLinearMap.ext
  intro A
  change (rieszCovector (rieszVector (ξ.comp actualAxialIdentification.toContinuousLinearMap)))
    (actualAxialIdentification.symm A) = ξ A
  rw [rieszCovector_vector]
  change ξ (actualAxialIdentification (actualAxialIdentification.symm A)) = ξ A
  rw [actualAxialIdentification.apply_symm_apply]

/-- The standard real Riesz pairing, transported to the actual dual
of the true Gram tangent by the exact same axial equivalence. -/
def actualDualAxialIdentification : Position ≃L[ℝ] NativeSkewDual :=
  ContinuousLinearEquiv.equivOfInverse bookDualRieszCLM bookDualRieszInverseCLM
    bookDualRiesz_left_inv bookDualRiesz_right_inv

theorem actualDualAxialIdentification_eval (x a : Position) :
    actualDualAxialIdentification x (actualAxialIdentification a) = rieszCovector x a := by
  change rieszCovector x (actualAxialIdentification.symm (actualAxialIdentification a)) =
    rieszCovector x a
  rw [actualAxialIdentification.symm_apply_apply]

/-- The actual inverse-differential coadjoint action, expressed under
the true Riesz identification, is the original ordinary rotation. -/
theorem actualCoadjoint_is_original_rotation (g : G) (x : Position) :
    actualSO3Coadjoint g (actualDualAxialIdentification x) =
      actualDualAxialIdentification (rotationCLM g x) := by
  apply ContinuousLinearMap.ext
  intro A
  obtain ⟨a,rfl⟩ := actualAxialIdentification.surjective A
  change actualDualAxialIdentification x (actualSO3Adjoint g⁻¹ (actualAxialIdentification a)) =
    actualDualAxialIdentification (rotationCLM g x) (actualAxialIdentification a)
  rw [actualAdjoint_is_original_rotation,actualDualAxialIdentification_eval,
    actualDualAxialIdentification_eval]
  exact riesz_pair_rotation_inverse g x a

/-- The true dual-valued angular momentum becomes exactly the
book's x×y under this very same continuous Riesz identification. -/
theorem actualAngularDual_in_axial_Riesz (q : NativeCotangent) :
    actualSO3AngularDual q = actualDualAxialIdentification (actualNativeAngularMomentum q) := by
  apply ContinuousLinearMap.ext
  intro A
  obtain ⟨a,rfl⟩ := actualAxialIdentification.surjective A
  calc
    _ = actualNativeAngularMomentumComponent a q := by
      rw [actualAxialIdentification_apply,actualSO3AngularDual_axial_component]
    _ = _ := (actualDualAxialIdentification_eval _ a).symm

theorem actualPrintedAngularMomentum_rotation (g : G) (q : NativeCotangent) :
    actualNativeAngularMomentum (nativeCotangentRotation g q) =
      rotationCLM g (actualNativeAngularMomentum q) := by
  apply actualDualAxialIdentification.injective
  calc
    _ = actualSO3AngularDual (nativeCotangentRotation g q) :=
      (actualAngularDual_in_axial_Riesz _).symm
    _ = actualSO3Coadjoint g (actualSO3AngularDual q) :=
      actualSO3AngularDual_equivariant g q
    _ = _ := by
      rw [actualAngularDual_in_axial_Riesz,actualCoadjoint_is_original_rotation]

#print axioms actualAxialIdentification
#print axioms bookCross_rotation
#print axioms actualAdjoint_is_original_rotation
#print axioms actualDualAxialIdentification
#print axioms actualCoadjoint_is_original_rotation
#print axioms actualAngularDual_in_axial_Riesz
#print axioms actualPrintedAngularMomentum_rotation
end CannasHarness.Chapter22ActualSO3AxialRiesz
