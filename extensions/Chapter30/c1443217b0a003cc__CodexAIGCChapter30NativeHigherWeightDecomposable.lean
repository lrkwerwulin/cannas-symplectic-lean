import CannasHarness.CodexAIGCChapter30NativeHigherWeightSphereCurvature

/-! Compatibility of the existing normalized wedge by a two-form
with the literal ordered wedge of two continuous covectors. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeHigherWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smulWedgeCovector {k : ℕ} (r : ℝ) (a : E →L[ℝ] ℝ) (B : NativeAlt E k) :
    wedgeCovector (r • a) B = r • wedgeCovector a B := by
  ext v
  rw [wedgeCovector_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,wedgeCovector_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

private theorem constExtDeriv {k : ℕ} (B : NativeAlt E k) (z : E) :
    extDeriv (fun _ : E => B) z = 0 := by
  rw [extDeriv, fderiv_const_apply]
  change alternatizeUncurryFinCLM ℝ E ℝ 0 = 0
  exact _root_.map_zero _

theorem covectorVolume_two_eval (a b : E →L[ℝ] ℝ) (u v : E) :
    covectorVolume 2 ![a,b] ![u,v] = a u * b v - a v * b u := by
  rw [covectorVolume_apply_det, Matrix.det_fin_two]
  rfl

/-- No factor of two is lost: the normalized two-form wedge by a
decomposable 2-form is the two ordered one-covector wedges. -/
theorem wedgeTwo_covectorVolume_two {k : ℕ} (a b : E →L[ℝ] ℝ) (B : NativeAlt E k) :
    wedgeTwo (covectorVolume 2 ![a,b]) B = wedgeCovector a (wedgeCovector b B) := by
  let C := a.smulRight b
  have hC : DifferentiableAt ℝ C (0:E) := C.differentiableAt
  have hD (y : E) : fderiv ℝ C y = C := C.fderiv
  have hΩ : extDeriv (fun y => nativeOneTensor (C y)) 0 = covectorVolume 2 ![a,b] := by
    ext v
    have hv : (![v 0,v 1] : Fin 2 → E) = v := by
      funext i
      fin_cases i <;> rfl
    rw [← hv,coordinate_d_one_eval C hC,hD,covectorVolume_two_eval]
    change a (v 0) * b (v 1) - a (v 1)*b (v 0) = _
    rfl
  have h := coordinateWedgeCovector_leibniz (C := C) (β := fun _ : E => B)
    hC (differentiableAt_const B)
  have hEq : (fun z => wedgeCovector (C z) B) =
      fun z => a z • wedgeCovector b B := by
    funext z
    exact smulWedgeCovector (a z) b B
  have hWeight := coordinateWeight_exteriorDerivative (χ := a)
    (β := fun _ : E => wedgeCovector b B) a.differentiableAt (differentiableAt_const (wedgeCovector b B)) (y := (0:E))
  change extDeriv (fun z => a z • wedgeCovector b B) 0 =
    wedgeCovector (fderiv ℝ a 0) (wedgeCovector b B) +
      a 0 • extDeriv (fun _ => wedgeCovector b B) 0 at hWeight
  rw [a.fderiv,constExtDeriv,smul_zero,add_zero] at hWeight
  rw [hEq,hΩ,constExtDeriv] at h
  have hz : wedgeCovector (C 0) (0 : NativeAlt E (k+1)) = 0 := by
    ext v
    simp [wedgeCovector_apply]
  rw [hz,sub_zero] at h
  exact h.symm.trans hWeight

/-- Appending two continuous covectors to the front is literally the
same normalized geometric 2-form wedge. -/
theorem wedgeTwo_covectorVolume_cons {k : ℕ} (a b : E →L[ℝ] ℝ) (c : Fin k → E →L[ℝ] ℝ) :
    wedgeTwo (covectorVolume 2 ![a,b]) (covectorVolume k c) =
      covectorVolume (k+2) (Fin.cons a (Fin.cons b c)) := by
  rw [wedgeTwo_covectorVolume_two]
  rfl

variable {n : ℕ}

def blockArea (i : Fin n) : NativeAlt (Model n) 2 :=
  covectorVolume 2 ![coord i 0,coord i 1]

theorem sigma_curvature_weight_sum (w : Fin n → ℤ) (z : Model n) :
    (show NativeAlt (Model n) 2 from (sigma w).exteriorDerivative z) =
      ∑ i, (2/(w i : ℝ)) • blockArea i := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (![v 0,v 1] : Fin 2 → Model n) = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, ContinuousAlternatingMap.sum_apply]
  change Form.eval₂ (sigma w).exteriorDerivative z (v 0) (v 1) = _
  rw [sigma_d_eval,sigmaCovector_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul,blockArea,covectorVolume_two_eval,div_eq_mul_inv]
  simp only [coord_apply]
  ring

end CannasHarness.Smooth.NativeHigherWeight
