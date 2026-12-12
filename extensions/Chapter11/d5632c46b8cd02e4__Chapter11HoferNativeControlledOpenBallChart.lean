import CannasHarness.Chapter11HoferNativeUniformFrozenChartRemainder
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! A genuinely open nonlinear coordinate image of an entire
controlled ball, with smooth inverse, definite target ball, and
explicit inverse derivative and lower Lipschitz estimates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9700000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Function Metric
open scoped ContDiff Topology NNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure NativeHoferControlledOpenBallChart (f : X→Y) (A : X→L[ℝ]Y) (r b : ℝ) where
  chart : OpenPartialHomeomorph X Y
  map_eq : (chart : X→Y)=f
  source_eq : chart.source=ball 0 r
  target_eq : chart.target=f '' ball 0 r
  smooth_forward : ContDiffOn ℝ ∞ chart chart.source
  smooth_inverse : ContDiffOn ℝ ∞ chart.symm chart.target
  derivative_close : ∀ x∈chart.source,‖fderiv ℝ f x-A‖≤b/2
  inverse_derivative_bound : ∀ y∈chart.target,‖fderiv ℝ chart.symm y‖≤(b/2)⁻¹
  lower_distance : ∀ x∈chart.source,∀ y∈chart.source,(b/2)*‖x-y‖≤‖f x-f y‖
  definite_target : closedBall (f 0) ((b/2)*(r/2))⊆chart.target

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem native_hofer_perturbed_operator_inverse_bound
    (hdim : Module.finrank ℝ X=Module.finrank ℝ Y) (A B : X→L[ℝ]Y) {b : ℝ} (hb : 0<b)
    (hA : ∀ v,b*‖v‖≤‖A v‖) (hB : ‖B-A‖≤b/2) :
    ∃ d : X≃L[ℝ]Y,d.toContinuousLinearMap=B ∧ ‖d.symm.toContinuousLinearMap‖≤(b/2)⁻¹ := by
  have hLower (v : X) : (b/2)*‖v‖≤‖B v‖ := by
    have hSub := ((B-A).le_opNorm v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
    have hTri := norm_sub_le (B v) ((B-A) v)
    change ‖B v-A v‖≤b/2*‖v‖ at hSub
    change ‖B v-(B v-A v)‖≤‖B v‖+‖B v-A v‖ at hTri
    rw [sub_sub_cancel] at hTri
    linarith [hA v,hSub,hTri]
  have hInj : Injective B := by
    intro v w he
    have h := hLower (v-w)
    rw [map_sub,he,sub_self,norm_zero] at h
    have hz : ‖v-w‖=0 := le_antisymm (nonpos_of_mul_nonpos_right h (half_pos hb)) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  let d := (B.toLinearMap.linearEquivOfInjective hInj hdim).toContinuousLinearEquiv
  exact ⟨d,rfl,native_inverse_operator_norm_le_of_coercivity d (half_pos hb) hLower⟩

variable [Nontrivial X]

/-- Quantitative inverse theorem on a genuine common ball, without
requiring an already chosen inverse chart or a target neighborhood. -/
noncomputable def native_hofer_controlled_nonlinear_ball_chart
    (hdim : Module.finrank ℝ X=Module.finrank ℝ Y)
    (f : X→Y) (e₀ : X≃L[ℝ]Y) {r b : ℝ} (hr : 0<r) (hb : 0<b)
    (hLower : ∀ x,b*‖x‖≤‖e₀ x‖) (h0 : ‖e₀.symm.toContinuousLinearMap‖≤b⁻¹)
    (hSmooth : ∀ x∈ball (0:X) r,ContDiffAt ℝ ∞ f x)
    (hDerivative : ∀ x∈ball (0:X) r,‖fderiv ℝ f x-e₀.toContinuousLinearMap‖≤b/2) :
    NativeHoferControlledOpenBallChart f e₀.toContinuousLinearMap r b := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  let s := ball (0:X) r
  let ε : NNReal := ⟨b/2,(half_pos hb).le⟩
  have hApprox : ApproximatesLinearOn f e₀.toContinuousLinearMap s ε :=
    fun x hx y hy=>(convex_ball (0:X) r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz=>(hSmooth z hz).differentiableAt (by simp)) hDerivative hy hx
  have hN : 0<‖e₀.symm.toContinuousLinearMap‖ := norm_pos_iff.mpr (fun h=>by
    obtain ⟨v,hv⟩ := exists_ne (0:X)
    have hz := congrArg (fun L : Y→L[ℝ]X=>L (e₀ v)) h
    exact hv (by simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,zero_apply] using hz))
  have hInv : b≤‖e₀.symm.toContinuousLinearMap‖⁻¹ := by
    have h := (inv_le_inv₀ (inv_pos.mpr hb) hN).mpr h0
    simpa only [inv_inv] using h
  have hε : ε<‖e₀.symm.toContinuousLinearMap‖₊⁻¹ := by
    have h : (ε:ℝ)<((‖e₀.symm.toContinuousLinearMap‖₊⁻¹ : NNReal):ℝ) := by
      rw [NNReal.coe_inv,coe_nnnorm]
      exact (half_lt_self hb).trans_le hInv
    exact_mod_cast h
  let e := hApprox.toOpenPartialHomeomorph f s (Or.inr hε) isOpen_ball
  have he : (e : X→Y)=f := rfl
  have heS : e.source=s := rfl
  have heT : e.target=f '' s := rfl
  have hinverse (y : Y) (hy : y∈e.target) :
      ContDiffAt ℝ ∞ e.symm y ∧ ‖fderiv ℝ e.symm y‖≤(b/2)⁻¹ := by
    let x := e.symm y
    have hx : x∈s := heS ▸ e.map_target hy
    obtain ⟨d,hd,hdBound⟩ := native_hofer_perturbed_operator_inverse_bound hdim
      e₀.toContinuousLinearMap (fderiv ℝ f x) hb hLower (hDerivative x hx)
    have hdAt : HasFDerivAt e d.toContinuousLinearMap x := by
      rw [he,hd]
      exact ((hSmooth x hx).differentiableAt (by simp)).hasFDerivAt
    have hsAt : ContDiffAt ℝ ∞ e x := he.symm ▸ hSmooth x hx
    exact ⟨e.contDiffAt_symm hy hdAt hsAt,by rw [(e.hasFDerivAt_symm hy hdAt).fderiv]; exact hdBound⟩
  have hTarget : closedBall (f 0) ((b/2)*(r/2))⊆e.target := by
    have h1 : closedBall (0:X) (r/2)⊆s := closedBall_subset_ball (half_lt_self hr)
    have h2 := hApprox.closedBall_subset_target (Or.inr hε) isOpen_ball (b:=(0:X))
      (le_of_lt (half_pos hr)) h1
    have hRadius : (b/2)*(r/2)≤(‖e₀.symm.toContinuousLinearMap‖⁻¹-b/2)*(r/2) :=
      mul_le_mul_of_nonneg_right (by linarith) (half_pos hr).le
    exact (closedBall_subset_closedBall hRadius).trans h2
  refine ⟨e,he,heS,heT,?_,fun y hy=>(hinverse y hy).1.contDiffWithinAt,
    ?_,fun y hy=>(hinverse y hy).2,?_,hTarget⟩
  · rw [he,heS]
    exact fun x hx=>(hSmooth x hx).contDiffWithinAt
  · rw [heS]
    exact hDerivative
  · rw [heS]
    intro x hx y hy
    have h := hApprox x hx y hy
    have hTri := norm_sub_le (f x-f y) (f x-f y-e₀ (x-y))
    rw [sub_sub_cancel] at hTri
    change ‖f x-f y-e₀ (x-y)‖≤(b/2)*‖x-y‖ at h
    linarith [hLower (x-y),h,hTri]

#print axioms native_hofer_perturbed_operator_inverse_bound
#print axioms native_hofer_controlled_nonlinear_ball_chart
end CannasHarness.Smooth.Ch11HoferNativeBoundary
