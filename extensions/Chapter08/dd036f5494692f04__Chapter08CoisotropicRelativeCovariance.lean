import CannasHarness.Chapter08CoisotropicRelativeOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08CoisotropicRelativeCovariance
open Ch08CoisotropicRelativeAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dualPull (e : E≃L[ℝ]E) : StrongDual ℝ E≃L[ℝ]StrongDual ℝ E :=
  e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

def pull (A : Pairing E) (e : E≃L[ℝ]E) : Pairing E :=
  (dualPre e.toContinuousLinearMap).comp (A.comp e.toContinuousLinearMap)

def conjugate (P : E→L[ℝ]E) (e : E≃L[ℝ]E) : E→L[ℝ]E :=
  e.symm.toContinuousLinearMap.comp (P.comp e.toContinuousLinearMap)

theorem pull_apply (A : Pairing E) (e : E≃L[ℝ]E) (u v : E) :
    pull A e u v=A (e u) (e v) := rfl

theorem conjugate_mapped (P : E→L[ℝ]E) (e : E≃L[ℝ]E) (u : E) :
    e (conjugate P e u)=P (e u) := e.apply_symm_apply _

theorem pull_isInvertible (A : Pairing E) (hA : A.IsInvertible) (e : E≃L[ℝ]E) :
    (pull A e).IsInvertible := by
  have hd : (dualPre e.toContinuousLinearMap).IsInvertible := ⟨dualPull e,rfl⟩
  exact hd.comp (hA.comp (ContinuousLinearMap.isInvertible_equiv (f := e)))

/-- Native inverse contraction obeys the TRUE covector pullback law. -/
theorem inverse_pull_covariance (A : Pairing E) (hA : A.IsInvertible) (e : E≃L[ℝ]E)
    (ξ : StrongDual ℝ E) :
    e ((pull A e).inverse ξ)=A.inverse (dualPre e.symm.toContinuousLinearMap ξ) := by
  apply hA.injective
  rw [hA.self_apply_inverse]
  ext v
  have h := congrArg (fun η : StrongDual ℝ E => η (e.symm v))
    ((pull_isInvertible A hA e).self_apply_inverse ξ)
  change A (e ((pull A e).inverse ξ)) (e (e.symm v))=ξ (e.symm v) at h
  rw [e.apply_symm_apply] at h
  exact h

theorem crossAdjust_covariance (A B : Pairing E) (P : E→L[ℝ]E)
    (hB : B.IsInvertible) (e : E≃L[ℝ]E) (x : E) :
    e (crossAdjust (pull A e) (pull B e) (conjugate P e) x)=crossAdjust A B P (e x) := by
  have hξ : dualPre e.symm.toContinuousLinearMap
      (((pull A e-pull B e) (x-conjugate P e x)).comp (conjugate P e))=
        ((A-B) (e x-P (e x))).comp P := by
    ext v
    change pull A e (x-conjugate P e x) (conjugate P e (e.symm v)) -
      pull B e (x-conjugate P e x) (conjugate P e (e.symm v)) =
        A (e x-P (e x)) (P v)-B (e x-P (e x)) (P v)
    simp only [map_sub,sub_apply,pull_apply,conjugate_mapped,e.apply_symm_apply]
  change e (x+(pull B e).inverse
    (((pull A e-pull B e) (x-conjugate P e x)).comp (conjugate P e)))=
      e x+B.inverse (((A-B) (e x-P (e x))).comp P)
  rw [map_add,inverse_pull_covariance B hB e,hξ]

/-- The residual alternating defect is natural under an arbitrary
actual ambient frame; no inner-isometry restriction is imposed. -/
theorem residual_covariance (A B : Pairing E) (P : E→L[ℝ]E)
    (hB : B.IsInvertible) (e : E≃L[ℝ]E) (x y : E) :
    residual (pull A e) (pull B e) (conjugate P e) x y=residual A B P (e x) (e y) := by
  change pull A e x y-pull B e
    (crossAdjust (pull A e) (pull B e) (conjugate P e) x)
    (crossAdjust (pull A e) (pull B e) (conjugate P e) y)=
      A (e x) (e y)-B (crossAdjust A B P (e x)) (crossAdjust A B P (e y))
  rw [pull_apply,pull_apply,crossAdjust_covariance A B P hB e x,
    crossAdjust_covariance A B P hB e y]

theorem halfCorrection_covariance (A B : Pairing E) (P : E→L[ℝ]E)
    (hA : A.IsInvertible) (hB : B.IsInvertible) (e : E≃L[ℝ]E) (x : E) :
    e (halfCorrection (pull A e) (pull B e) (conjugate P e) x)=halfCorrection A B P (e x) := by
  change e ((1/2:ℝ) • (pull A e).inverse
    (residual (pull A e) (pull B e) (conjugate P e) x))=
      (1/2:ℝ) • A.inverse (residual A B P (e x))
  rw [map_smul,inverse_pull_covariance A hA e]
  congr 1
  apply congrArg A.inverse
  ext v
  change residual (pull A e) (pull B e) (conjugate P e) x (e.symm v)=residual A B P (e x) v
  rw [residual_covariance A B P hB e,e.apply_symm_apply]

/-- Full canonical relative extension is frame-natural, so an actual
chart construction glues to a genuine native Hom(TM,TM) section. -/
theorem relativeMap_covariance (A B : Pairing E) (P : E→L[ℝ]E)
    (hA : A.IsInvertible) (hB : B.IsInvertible) (e : E≃L[ℝ]E) (x : E) :
    e (relativeMap (pull A e) (pull B e) (conjugate P e) x)=relativeMap A B P (e x) := by
  change e (crossAdjust (pull A e) (pull B e) (conjugate P e) x+
    halfCorrection (pull A e) (pull B e) (conjugate P e) x)=
      crossAdjust A B P (e x)+halfCorrection A B P (e x)
  rw [map_add,crossAdjust_covariance A B P hB e x,halfCorrection_covariance A B P hA hB e x]

#print axioms pull_isInvertible
#print axioms inverse_pull_covariance
#print axioms crossAdjust_covariance
#print axioms residual_covariance
#print axioms halfCorrection_covariance
#print axioms relativeMap_covariance
end CannasHarness.Smooth.Ch08CoisotropicRelativeCovariance
