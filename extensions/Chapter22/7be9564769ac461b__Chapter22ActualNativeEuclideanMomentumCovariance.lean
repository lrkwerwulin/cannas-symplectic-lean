import CannasHarness.Chapter22ActualSO3AxialRiesz
import CannasHarness.Chapter22ActualNativeCotangentTranslation

/-!
Supplement to Cannas §22.4 p145 b006–b009 and p146 b001.
The text supplies translation and rotation separately. This file
compares their already verified actual cotangent maps, and separates
active displacement from a passive change of origin. It adds no
numbered textbook result, construction of SE(3), or reduction.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Matrix
open scoped ContDiff Manifold Topology Matrix BigOperators
namespace CannasHarness.Chapter22ActualNativeEuclideanMomentumCovariance

open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3AxialRiesz
  Chapter22ActualNativeCotangentTranslation

def actualMetricLinearMomentum (q : NativeCotangent) : Position :=
  rieszVector (nativeLinearMomentum q)

/-- Rotate first and actively translate second, on the unchanged
cotangent total space. No extra group or manifold structure. -/
def actualAffineCotangentMotion
    (a : Position) (g : SO3) (q : NativeCotangent) : NativeCotangent :=
  nativeCotTranslate a (nativeCotangentRotation g q)

theorem actualAffineCotangentMotion_Riesz (a : Position) (g : SO3) (p : Phase) :
    actualAffineCotangentMotion a g (phaseRieszPack p) =
      phaseRieszPack (rotationCLM g p.1 + a,rotationCLM g p.2) := by
  rw [actualAffineCotangentMotion,nativeCotangentRotation_Riesz_square,nativeCotTranslate_Riesz]

theorem actualRotateAfterTranslate (g : SO3) (a : Position) (q : NativeCotangent) :
    nativeCotangentRotation g (nativeCotTranslate a q) =
      nativeCotTranslate (rotationCLM g a) (nativeCotangentRotation g q) := by
  obtain ⟨⟨x,y⟩,h⟩ := phaseRieszEquiv.surjective q
  change phaseRieszPack (x,y) = q at h
  rw [← h,nativeCotTranslate_Riesz,nativeCotangentRotation_Riesz_square,
    nativeCotangentRotation_Riesz_square,nativeCotTranslate_Riesz,map_add]

private theorem cross_add_left (x a y : Position) :
    bookCross (x+a) y = bookCross x y + bookCross a y := by
  ext i
  fin_cases i <;> simp [bookCross, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecTail,Matrix.vecHead,PiLp.add_apply] <;> ring

private theorem cross_sub_left (x a y : Position) :
    bookCross (x-a) y = bookCross x y - bookCross a y := by
  apply eq_sub_of_add_eq
  rw [← cross_add_left,sub_add_cancel]

theorem actualMetricLinearMomentum_translation (a : Position) (q : NativeCotangent) :
    actualMetricLinearMomentum (nativeCotTranslate a q) = actualMetricLinearMomentum q := by
  rfl

theorem actualMetricLinearMomentum_rotation (g : SO3) (q : NativeCotangent) :
    actualMetricLinearMomentum (nativeCotangentRotation g q) =
      rotationCLM g (actualMetricLinearMomentum q) := by
  obtain ⟨⟨x,y⟩,h⟩ := phaseRieszEquiv.surjective q
  change phaseRieszPack (x,y) = q at h
  rw [← h,nativeCotangentRotation_Riesz_square,actualMetricLinearMomentum,actualMetricLinearMomentum,
    nativeLinearMomentum_Riesz,nativeLinearMomentum_Riesz,rieszVector_covector,rieszVector_covector]

theorem actualAffine_linearMomentum (a : Position) (g : SO3) (q : NativeCotangent) :
    actualMetricLinearMomentum (actualAffineCotangentMotion a g q) =
      rotationCLM g (actualMetricLinearMomentum q) := by
  rw [actualAffineCotangentMotion,actualMetricLinearMomentum_translation,actualMetricLinearMomentum_rotation]

/-- Active translation at the fixed origin carries the plus sign. -/
theorem actualAngularMomentum_active_translation (a : Position) (q : NativeCotangent) :
    actualNativeAngularMomentum (nativeCotTranslate a q) =
      actualNativeAngularMomentum q + bookCross a (actualMetricLinearMomentum q) := by
  change bookCross (q.proj+a) (rieszVector q.snd) =
    bookCross q.proj (rieszVector q.snd) + bookCross a (rieszVector q.snd)
  exact cross_add_left _ _ _

theorem actualAffine_angularMomentum (a : Position) (g : SO3) (q : NativeCotangent) :
    actualNativeAngularMomentum (actualAffineCotangentMotion a g q) =
      rotationCLM g (actualNativeAngularMomentum q) +
        bookCross a (rotationCLM g (actualMetricLinearMomentum q)) := by
  rw [actualAffineCotangentMotion,actualAngularMomentum_active_translation,
    actualPrintedAngularMomentum_rotation,actualMetricLinearMomentum_rotation]

/-- Passive origin a: first measure displacement from a, then use the
same original cross product and actual momentum vector. -/
def actualAngularMomentumAbout (a : Position) (q : NativeCotangent) : Position :=
  bookCross (q.proj-a) (actualMetricLinearMomentum q)

theorem actualAngularMomentum_passive_origin (a : Position) (q : NativeCotangent) :
    actualAngularMomentumAbout a q =
      actualNativeAngularMomentum q - bookCross a (actualMetricLinearMomentum q) := by
  exact cross_sub_left _ _ _

theorem actualAngularMomentum_moved_origin (a : Position) (g : SO3) (q : NativeCotangent) :
    actualAngularMomentumAbout a (actualAffineCotangentMotion a g q) =
      rotationCLM g (actualNativeAngularMomentum q) := by
  rw [actualAngularMomentum_passive_origin,actualAffine_angularMomentum,actualAffine_linearMomentum,
    add_sub_cancel_right]

private theorem rotation_pairing (g : SO3) (x z : Position) :
    rieszCovector (rotationCLM g x) z = rieszCovector x (rotationCLM g⁻¹ z) := by
  have h := riesz_rotates_as_inverse_derivative g 0 x
  change (rieszCovector x).comp (mfderiv 𝓘(ℝ,Position) 𝓘(ℝ,Position)
    (rotationCLM g⁻¹) (rotationCLM g 0)) = rieszCovector (rotationCLM g x) at h
  rw [(rotationCLM g⁻¹).mfderiv_eq] at h
  exact (congrArg (fun p : Cov => p z) h).symm

private theorem cyclic_pair (a p z : Position) :
    rieszCovector (bookCross a p) z = rieszCovector p (bookCross z a) := by
  change inner ℝ (bookCross a p) z = inner ℝ p (bookCross z a)
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,Fin.sum_univ_three,
    bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

/-- The already verified angular Hamiltonian component gains the
linear Hamiltonian for the direction z×a, not a×z. -/
theorem actualAffine_angular_component (a z : Position) (g : SO3) (q : NativeCotangent) :
    actualNativeAngularMomentumComponent z (actualAffineCotangentMotion a g q) =
      actualNativeAngularMomentumComponent (rotationCLM g⁻¹ z) q +
        nativeLinearHamiltonian (bookCross z a) (actualAffineCotangentMotion a g q) := by
  change rieszCovector (actualNativeAngularMomentum (actualAffineCotangentMotion a g q)) z =
    rieszCovector (actualNativeAngularMomentum q) (rotationCLM g⁻¹ z) +
    nativeLinearHamiltonian (bookCross z a) (actualAffineCotangentMotion a g q)
  rw [actualAffine_angularMomentum]
  change inner ℝ (rotationCLM g (actualNativeAngularMomentum q) +
      bookCross a (rotationCLM g (actualMetricLinearMomentum q))) z = _
  rw [inner_add_left]
  change rieszCovector (rotationCLM g (actualNativeAngularMomentum q)) z +
    rieszCovector (bookCross a (rotationCLM g (actualMetricLinearMomentum q))) z = _
  rw [rotation_pairing,cyclic_pair,← actualAffine_linearMomentum]
  change _ + rieszCovector (rieszVector (nativeLinearMomentum (actualAffineCotangentMotion a g q)))
      (bookCross z a) = _
  rw [rieszCovector_vector]
  rfl

#print axioms actualAffineCotangentMotion_Riesz
#print axioms actualRotateAfterTranslate
#print axioms actualAffine_linearMomentum
#print axioms actualAngularMomentum_active_translation
#print axioms actualAffine_angularMomentum
#print axioms actualAngularMomentum_passive_origin
#print axioms actualAngularMomentum_moved_origin
#print axioms actualAffine_angular_component
end CannasHarness.Chapter22ActualNativeEuclideanMomentumCovariance
