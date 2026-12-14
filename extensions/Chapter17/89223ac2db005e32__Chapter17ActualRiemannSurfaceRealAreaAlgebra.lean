import CannasHarness.Chapter17ActualKahlerNativeProductForm

/-! Real two-forms on the actual model of a Riemann surface.
The signed coordinate exterior formula vanishes because there are only
two independent real directions. No closedness is imposed as an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Ch17RiemannSurface

open Ch17ActualKahlerProduct
open ContinuousLinearMap

/-- Evaluation of the oriented standard area of two complex numbers. -/
def complexAreaDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem complex_real_basis_expansion (z : ℂ) :
    z.re • (1 : ℂ) + z.im • Complex.I = z := by
  apply Complex.ext <;> simp

theorem complex_real_covector_basis (l : ℂ →L[ℝ] ℝ) (u : ℂ) :
    l u = u.re * l 1 + u.im * l Complex.I := by
  calc
    l u = l (u.re • (1 : ℂ) + u.im • Complex.I) := congrArg l (complex_real_basis_expansion u).symm
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

theorem complexAreaDet_one_I : complexAreaDet 1 Complex.I = 1 := by
  simp [complexAreaDet]

theorem complexAreaDet_mul (k u v : ℂ) :
    complexAreaDet (u * k) (v * k) =
      (k.re ^ 2 + k.im ^ 2) * complexAreaDet u v := by
  simp only [complexAreaDet,Complex.mul_re,Complex.mul_im]
  ring

theorem complexAreaDet_J_J (u v : ℂ) :
    complexAreaDet (Complex.I * u) (Complex.I * v) = complexAreaDet u v := by
  simp only [complexAreaDet,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem complexAreaDet_self_J (u : ℂ) :
    complexAreaDet u (Complex.I * u) = u.re ^ 2 + u.im ^ 2 := by
  simp only [complexAreaDet,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem complexAreaSumSquares_pos {u : ℂ} (hu : u ≠ 0) :
    0 < u.re ^ 2 + u.im ^ 2 := by
  by_cases hr : u.re = 0
  · have hi : u.im ≠ 0 := by
      intro hi
      exact hu (Complex.ext hr hi)
    rw [hr,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add]
    exact sq_pos_of_ne_zero hi
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg u.im)

theorem complexAreaPairing_coordinate (B : RealPairing ℂ)
    (hs : ∀ u v, B u v = -B v u) (u v : ℂ) :
    B u v = B 1 Complex.I * complexAreaDet u v := by
  have h₁ : B 1 1 = 0 := by linarith [hs 1 1]
  have hi : B Complex.I Complex.I = 0 := by linarith [hs Complex.I Complex.I]
  calc
    B u v = B (u.re • (1 : ℂ) + u.im • Complex.I) (v.re • (1 : ℂ) + v.im • Complex.I) :=
      congrArg₂ (fun x y : ℂ => B x y) (complex_real_basis_expansion u).symm
        (complex_real_basis_expansion v).symm
    _ = _ := by
      simp only [map_add,map_smul,add_apply,smul_apply,
        h₁,hi,hs Complex.I 1,smul_eq_mul,complexAreaDet]
      ring

theorem complexAreaPairing_nondegenerate (B : RealPairing ℂ)
    (hs : ∀ u v, B u v = -B v u) (hB : B 1 Complex.I ≠ 0)
    (u : ℂ) (hu : ∀ v, B u v = 0) : u = 0 := by
  by_contra h
  have hω := hu (Complex.I * u)
  rw [complexAreaPairing_coordinate B hs,complexAreaDet_self_J] at hω
  exact (mul_ne_zero hB (ne_of_gt (complexAreaSumSquares_pos h))) hω

/-- Two successive evaluations are continuous linear on the coefficient space. -/
def complexAreaEvaluation (v w : ℂ) : RealPairing ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) v)

theorem complexAreaEvaluation_apply (B : RealPairing ℂ) (v w : ℂ) :
    complexAreaEvaluation v w B = B v w := rfl

theorem complexAreaPairing_fderiv_coordinate (B : ℂ → RealPairing ℂ)
    (hs : ∀ y u v, B y u v = -B y v u) (x u v w : ℂ)
    (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ B x u v w =
      complexAreaDet v w * ((complexAreaEvaluation 1 Complex.I).comp (fderiv ℝ B x)) u := by
  let Q := complexAreaEvaluation v w
  let P := complexAreaEvaluation 1 Complex.I
  let D := fderiv ℝ B x
  have hD : HasFDerivAt B D x := hB.hasFDerivAt
  have hQ : HasFDerivAt (Q : RealPairing ℂ → ℝ) Q (B x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=RealPairing ℂ) (F:=ℝ) Q
  have hP : HasFDerivAt (P : RealPairing ℂ → ℝ) P (B x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=RealPairing ℂ) (F:=ℝ) P
  have hf : HasFDerivAt (Q ∘ B) (Q.comp D) x :=
    HasFDerivAt.comp (𝕜:=ℝ) (E:=ℂ) (F:=RealPairing ℂ) (G:=ℝ)
      (f:=B) (f':=D) (g:=(Q : RealPairing ℂ → ℝ)) (g':=Q) x hQ hD
  have hL : HasFDerivAt (P ∘ B) (P.comp D) x :=
    HasFDerivAt.comp (𝕜:=ℝ) (E:=ℂ) (F:=RealPairing ℂ) (G:=ℝ)
      (f:=B) (f':=D) (g:=(P : RealPairing ℂ → ℝ)) (g':=P) x hP hD
  have hg := hL.mul_const (complexAreaDet v w)
  have heq : Q ∘ B = fun y => (P ∘ B) y * complexAreaDet v w :=
    funext fun y => complexAreaPairing_coordinate (B y) (hs y) v w
  rw [heq] at hf
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u) (hf.unique hg)

theorem complexSurface_top_exterior_zero (B : ℂ → RealPairing ℂ)
    (hs : ∀ y u v, B y u v = -B y v u) (x u v w : ℂ)
    (hB : DifferentiableAt ℝ B x) :
    chartCyclicExterior B x u v w = 0 := by
  let D := (complexAreaEvaluation 1 Complex.I).comp (fderiv ℝ B x)
  rw [chartCyclicExterior,complexAreaPairing_fderiv_coordinate B hs x u v w hB,
    complexAreaPairing_fderiv_coordinate B hs x v u w hB,
    complexAreaPairing_fderiv_coordinate B hs x w u v hB]
  change complexAreaDet v w * D u - complexAreaDet u w * D v + complexAreaDet u v * D w = 0
  rw [complex_real_covector_basis D u,complex_real_covector_basis D v,
    complex_real_covector_basis D w]
  unfold complexAreaDet
  ring

#print axioms complex_real_basis_expansion
#print axioms complex_real_covector_basis
#print axioms complexAreaDet_one_I
#print axioms complexAreaDet_mul
#print axioms complexAreaDet_J_J
#print axioms complexAreaDet_self_J
#print axioms complexAreaSumSquares_pos
#print axioms complexAreaPairing_coordinate
#print axioms complexAreaPairing_nondegenerate
#print axioms complexAreaEvaluation_apply
#print axioms complexAreaPairing_fderiv_coordinate
#print axioms complexSurface_top_exterior_zero

end CannasHarness.Ch17RiemannSurface
