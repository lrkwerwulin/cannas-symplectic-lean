import CannasHarness.CodexAIGCChapter29NativeHirzebruchTorusDifferential

/-! Covector-valued moment map for the original compact rank-two
action, with the actual native manifold Hamiltonian identity. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

abbrev HirzLieDual := HirzLieModel →L[ℝ] ℝ

local notation "I𝕋" => 𝓘(ℝ,HirzLieModel)
local notation "I𝔸" => 𝓘(ℝ,HirzAmbient)

private def hirzLieCoord1 : HirzLieDual :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp hirzTorusAngleEquiv.symm.toContinuousLinearMap
private def hirzLieCoord2 : HirzLieDual :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp hirzTorusAngleEquiv.symm.toContinuousLinearMap

def hirzLieCovectorCLM : (ℝ × ℝ) →L[ℝ] HirzLieDual :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight hirzLieCoord1 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight hirzLieCoord2

theorem hirzLieCovector_angle (p : ℝ × ℝ) (a b : ℝ) :
    hirzLieCovectorCLM p (hirzTorusAngleEquiv (a,b)) = p.1*a+p.2*b := by
  change p.1*(hirzTorusAngleEquiv.symm (hirzTorusAngleEquiv (a,b))).1+
    p.2*(hirzTorusAngleEquiv.symm (hirzTorusAngleEquiv (a,b))).2 = _
  rw [hirzTorusAngleEquiv.symm_apply_apply]

theorem hirzLieCovector_injective : Function.Injective hirzLieCovectorCLM := by
  intro p q h
  have h₁ := congrArg (fun f : HirzLieDual ↦ f (hirzTorusAngleEquiv (1,0))) h
  have h₂ := congrArg (fun f : HirzLieDual ↦ f (hirzTorusAngleEquiv (0,1))) h
  change hirzLieCovectorCLM p (hirzTorusAngleEquiv (1,0)) =
    hirzLieCovectorCLM q (hirzTorusAngleEquiv (1,0)) at h₁
  change hirzLieCovectorCLM p (hirzTorusAngleEquiv (0,1)) =
    hirzLieCovectorCLM q (hirzTorusAngleEquiv (0,1)) at h₂
  simp only [hirzLieCovector_angle,mul_one,mul_zero,add_zero] at h₁
  simp only [hirzLieCovector_angle,mul_zero,mul_one,zero_add] at h₂
  exact Prod.ext h₁ h₂

theorem hirzLieCovector_surjective : Function.Surjective hirzLieCovectorCLM := by
  intro L
  let A := hirzTorusAngleEquiv (1,0)
  let B := hirzTorusAngleEquiv (0,1)
  refine ⟨(L A,L B),?_⟩
  apply ContinuousLinearMap.ext
  intro X
  obtain ⟨⟨a,b⟩,rfl⟩ := hirzTorusAngleEquiv.surjective X
  rw [hirzLieCovector_angle]
  have h : (a,b) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) := by
    apply Prod.ext
    · change a = a*1+b*0
      ring
    · change b = a*0+b*1
      ring
  rw [h,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  change L A*a+L B*b = a*L A+b*L B
  ring

def hirzNativeMoment (n : ℕ) (z : HirzAmbient) : HirzLieDual :=
  hirzLieCovectorCLM (hirzJointMoment n z)

theorem hirzNativeMoment_zero_iff (n : ℕ) (z : HirzAmbient) :
    hirzNativeMoment n z = 0 ↔ hirzConstraint n z = 0 := by
  rw [← hirzJointMoment_eq_zero_iff]
  constructor
  · intro h
    apply hirzLieCovector_injective
    exact h.trans (map_zero hirzLieCovectorCLM).symm
  · intro h
    unfold hirzNativeMoment
    rw [h,map_zero]

theorem hirzNativeMoment_contDiff (n : ℕ) : ContDiff ℝ ∞ (hirzNativeMoment n) :=
  hirzLieCovectorCLM.contDiff.comp (hirzJointMoment_contDiff n)

theorem hirzNativeMoment_comp_angle (n : ℕ) (a b : ℝ) (z : HirzAmbient) :
    hirzNativeMoment n z (hirzTorusAngleEquiv (a,b)) = hirzMomentComponent n a b z := by
  unfold hirzNativeMoment
  rw [hirzLieCovector_angle]
  unfold hirzMomentComponent
  change (hirzJointMoment n z).1*a+(hirzJointMoment n z).2*b =
    a*(hirzJointMoment n z).1+b*(hirzJointMoment n z).2
  ring

theorem hirzTorus_adjoint_trivial (g : HirzTorus)
    (X : TangentSpace I𝕋 (1:HirzTorus)) : adjointAtOne g X = X := by
  have h : (fun h : HirzTorus ↦ g*h*g⁻¹) = id := by
    funext h
    rw [mul_comm g h,mul_assoc,mul_inv_cancel,mul_one]
    rfl
  unfold adjointAtOne
  rw [h,mfderiv_id]
  rfl

/-- The original two-torus data as the actual IsMomentMap witness
required by the native regular quotient API. -/
theorem hirzNative_isMomentMap (n : ℕ) :
    IsMomentMap (hirzNativeAction n) hirzAmbientSymplectic (hirzNativeMoment n) where
  smooth := (hirzNativeMoment_contDiff n).contMDiff
  hamiltonian := by
    intro X z w
    obtain ⟨⟨a,b⟩,rfl⟩ := hirzTorusAngleEquiv.surjective X
    have h : (fun p ↦ hirzNativeMoment n p (hirzTorusAngleEquiv (a,b))) =
        hirzMomentComponent n a b :=
      funext (hirzNativeMoment_comp_angle n a b)
    rw [h,mfderiv_eq_fderiv,hirzNativeFundamental_angle]
    have hw := hirzMomentComponent_hamiltonian n a b z (show HirzAmbient from w)
    rw [hirzOrbit_deriv_zero] at hw
    exact hw.trans (hirzAmbientForm_eval z _ _).symm
  equivariant := by
    intro g p X
    rw [hirzTorus_adjoint_trivial]
    change hirzLieCovectorCLM (hirzJointMoment n (hirzScale n g p)) X =
      hirzLieCovectorCLM (hirzJointMoment n p) X
    rw [hirzJointMoment_invariant]

end CannasHarness.Delzant.Ch29Hirzebruch
