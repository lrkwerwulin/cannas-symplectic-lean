import CannasHarness.Chapter11HoferNativeBishopActualThirdLinearizedRows

/-! Partition the same verified true source into four third-jet
terms, three quadratic Hessian terms, six linear Hessian terms and
one pure first-jet term. No coefficient or ordered native slot is
changed in this finite-sum bookkeeping. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18800000
set_option synthInstance.maxHeartbeats 1190000
set_option synthInstance.maxSize 768
noncomputable section
open Set Filter Function Metric Manifold Topology
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRThirdForceSummands (A : F→F→L[ℝ]F) (f : P→F) (e v w z : P) : Fin 14→F :=
  let B := fderiv ℝ A (f z)
  let C := fderiv ℝ (fderiv ℝ A) (f z)
  let D := fderiv ℝ (fderiv ℝ (fderiv ℝ A)) (f z)
  let q := fun d=>nativeBishopCRJet f d z
  let H := fun d d'=>nativeBishopCRSecondJet f d d' z
  let T := fun d d' d''=>nativeBishopCRThirdJet f d d' d'' z
  ![B (q w) (T e v domainS), B (q v) (T e domainS w),
    B (T e v w) (q domainS), B (q e) (T domainS v w),
    B (H v w) (H e domainS), B (H e v) (H domainS w), B (H e w) (H domainS v),
    C (q w) (q v) (H e domainS), C (H v w) (q e) (q domainS),
    C (q v) (H e w) (q domainS), C (q v) (q e) (H domainS w),
    C (q w) (H e v) (q domainS), C (q w) (q e) (H domainS v),
    D (q w) (q v) (q e) (q domainS)]

theorem native_bishop_CR_actual_third_force_eq_sum
    (A : F→F→L[ℝ]F) (f : P→F) (e v w z : P) :
    nativeBishopCRThriceLinearizedForce A f e v w z=
      ∑ i,nativeBishopCRThirdForceSummands A f e v w z i := by
  simp [nativeBishopCRThriceLinearizedForce,nativeBishopCRTwiceForceVariation,
    nativeBishopCRThirdForceSummands,Fin.sum_univ_succ]
  abel

def nativeBishopCRThirdForceTermCaps (B C D E : ℝ) : Fin 14→ℝ :=
  ![B,B,B,B,C,C,C,D,D,D,D,D,D,E]

theorem native_bishop_CR_third_force_term_caps_sum (B C D E : ℝ) :
    (∑ i,nativeBishopCRThirdForceTermCaps B C D E i)=4*B+3*C+6*D+E := by
  simp [nativeBishopCRThirdForceTermCaps,Fin.sum_univ_succ]
  ring

#print axioms native_bishop_CR_actual_third_force_eq_sum
#print axioms native_bishop_CR_third_force_term_caps_sum
end CannasHarness.Smooth.Ch11HoferNativeBubble
