import CannasHarness.CodexAIGCChapter29NativeHirzebruchAmbientForm
import CannasHarness.CodexAIGCChapter29NativeHirzebruchHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Exact linear kernel of the restricted symplectic pairing at
the actual regular moment level: precisely the actual infinitesimal
two-torus orbits. No quotient smooth structure is posited here. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace CannasHarness.Delzant.Ch29Hirzebruch

/-- The actual ambient derivative used in the moment-level kernel. -/
abbrev hirzMomentD (n : ℕ) (z : HirzAmbient) : HirzAmbient →L[ℝ] (ℝ × ℝ) :=
  fderiv ℝ (hirzJointMoment n) z

abbrev hirzMomentKernel (n : ℕ) (z : HirzAmbient) : Submodule ℝ HirzAmbient :=
  (hirzMomentD n z).ker

theorem hirzPairingDual_apply (a b : ℝ) (p : ℝ × ℝ) :
    hirzPairingDual a b p = a*p.1+b*p.2 := rfl

theorem hirzPairingInfinitesimal_eq_momentD (n : ℕ) (a b : ℝ) (z w : HirzAmbient) :
    hirzStandardPairing (hirzInfinitesimal n a b z) w =
      hirzPairingDual a b (hirzMomentD n z w) := by
  rw [← hirzOrbit_deriv_zero,← hirzMomentComponent_hamiltonian]
  have h := (hirzPairingDual a b).hasFDerivAt.comp z (hirzJointMoment_hasFDerivAt n z)
  have hh : HasFDerivAt (hirzMomentComponent n a b)
      ((hirzPairingDual a b).comp ((-1/2:ℝ) • hirzConstraintLinear n z)) z := h
  rw [hh.fderiv]
  change (hirzPairingDual a b).comp ((-1/2:ℝ) • hirzConstraintLinear n z) w =
    hirzPairingDual a b (fderiv ℝ (hirzJointMoment n) z w)
  rw [(hirzJointMoment_hasFDerivAt n z).fderiv]
  rfl

theorem hirzInfinitesimal_mem_momentKernel (n : ℕ) (a b : ℝ) (z : HirzAmbient) :
    hirzInfinitesimal n a b z ∈ hirzMomentKernel n z := by
  change fderiv ℝ (hirzJointMoment n) z (hirzInfinitesimal n a b z) = 0
  let c : ℝ → HirzAmbient := fun t ↦ hirzScale n (hirzTorusCurve a b t) z
  have hc : HasDerivAt c (hirzInfinitesimal n a b z) 0 := hirzOrbit_hasDerivAt_zero n a b z
  have hc0 : c 0 = z := by
    change hirzScale n (Circle.exp (a*0),Circle.exp (b*0)) z = z
    rw [mul_zero,mul_zero,Circle.exp_zero]
    exact hirzScale_one n z
  have hm : HasFDerivAt (hirzJointMoment n) (hirzMomentD n z) z := by
    change HasFDerivAt (hirzJointMoment n) (fderiv ℝ (hirzJointMoment n) z) z
    rw [(hirzJointMoment_hasFDerivAt n z).fderiv]
    exact hirzJointMoment_hasFDerivAt n z
  have hd := hm.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have he : hirzJointMoment n ∘ c = Function.const ℝ (hirzJointMoment n z) :=
    funext (fun t ↦ hirzJointMoment_invariant n (hirzTorusCurve a b t) z)
  rw [he] at hd
  exact hd.deriv.symm.trans (deriv_const _ _)

theorem hirzPairing_horizontal (n : ℕ) (a b : ℝ) (z w : HirzAmbient)
    (hw : w ∈ hirzMomentKernel n z) :
    hirzStandardPairing (hirzInfinitesimal n a b z) w = 0 := by
  change hirzMomentD n z w = 0 at hw
  rw [hirzPairingInfinitesimal_eq_momentD,hw,map_zero]

private theorem hirzPairing_sub_left (v₁ v₂ w : HirzAmbient) :
    hirzStandardPairing (v₁-v₂) w = hirzStandardPairing v₁ w - hirzStandardPairing v₂ w := by
  simp only [hirzStandardPairing,hirzComplexPairing,Prod.fst_sub,Prod.snd_sub,
    Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  ring

private theorem hirzPairing_sub_right (v w₁ w₂ : HirzAmbient) :
    hirzStandardPairing v (w₁-w₂) = hirzStandardPairing v w₁ - hirzStandardPairing v w₂ := by
  simp only [hirzStandardPairing,hirzComplexPairing,Prod.fst_sub,Prod.snd_sub,
    Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem hirzPairing_add_right (v w₁ w₂ : HirzAmbient) :
    hirzStandardPairing v (w₁+w₂) = hirzStandardPairing v w₁ + hirzStandardPairing v w₂ := by
  simp only [hirzStandardPairing,hirzComplexPairing,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,Complex.add_re,Complex.add_im]
  ring

theorem hirzPairing_smul_right (a : ℝ) (v w : HirzAmbient) :
    hirzStandardPairing v (a • w) = a * hirzStandardPairing v w := by
  have h : a • w = ((fun i ↦ a • w.1 i),(fun i ↦ a • w.2 i)) := rfl
  rw [h]
  simp only [hirzStandardPairing,hirzComplexPairing,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

/-- On the true kernel of the derivative, the radical of the
actual two-form is exactly the actual infinitesimal orbit plane.
The proof factors the vanishing-on-kernel functional through the
surjective moment derivative; it does not assume a descended form. -/
theorem hirzPairing_kernel_radical_iff (n : ℕ) (z : HirzLevel n) (u : HirzAmbient) :
    (u ∈ hirzMomentKernel n z.val ∧
      ∀ w ∈ hirzMomentKernel n z.val, hirzStandardPairing u w = 0) ↔
    ∃ a b : ℝ, u = hirzInfinitesimal n a b z.val := by
  constructor
  · rintro ⟨_,hu⟩
    let D := hirzMomentD n z.val
    have hs : Function.Surjective D := hirzJointMoment_regular n z
    obtain ⟨s₁,hs₁⟩ := hs (1,0)
    obtain ⟨s₂,hs₂⟩ := hs (0,1)
    let a := hirzStandardPairing u s₁
    let b := hirzStandardPairing u s₂
    let q := hirzInfinitesimal n a b z.val
    refine ⟨a,b,?_⟩
    have hdiff : u-q = 0 := by
      apply hirzStandardPairing_nondegenerate
      intro w
      let x := (D w).1
      let y := (D w).2
      let r := x • s₁ + y • s₂
      have hD : D r = D w := by
        change D (x • s₁ + y • s₂) = D w
        rw [map_add,map_smul,map_smul,hs₁,hs₂]
        apply Prod.ext
        · change x*1+y*0 = x
          ring
        · change x*0+y*1 = y
          ring
      have hk : w-r ∈ hirzMomentKernel n z.val := by
        change D (w-r) = 0
        rw [map_sub,hD,sub_self]
      have h := hu _ hk
      rw [hirzPairing_sub_right,sub_eq_zero] at h
      have hr : hirzStandardPairing u r = a*x+b*y := by
        change hirzStandardPairing u (x • s₁ + y • s₂) = _
        rw [hirzPairing_add_right,hirzPairing_smul_right,hirzPairing_smul_right]
        change x*a+y*b = a*x+b*y
        ring
      have hq : hirzStandardPairing q w = a*x+b*y :=
        (hirzPairingInfinitesimal_eq_momentD n a b z.val w).trans (hirzPairingDual_apply a b (D w))
      rw [hirzPairing_sub_left,h,hr,hq,sub_self]
    exact sub_eq_zero.mp hdiff
  · rintro ⟨a,b,rfl⟩
    exact ⟨hirzInfinitesimal_mem_momentKernel n a b z.val,
      fun w hw ↦ hirzPairing_horizontal n a b z.val w hw⟩

end CannasHarness.Delzant.Ch29Hirzebruch
