import CannasHarness.Chapter29IntervalDarbouxRadial

/-!
# Native standard-form identity for the singular disk coordinates

The real Fréchet derivative of the constructed radial map is computed.
The inverse form identity follows from its actual inverse chain rule,
not from an assumed symplectic chart.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Filter
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29IntervalDarbouxRadialForm
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalDarbouxRadial

theorem flatten_fderiv {a b : ℝ} (hab : a < b) (w h : ℂ) :
    fderiv ℝ (flatten a b) w h =
      (fderiv ℝ (scale a b) w h : ℂ)*w+(scale a b w : ℂ)*h := by
  have hs := (((contDiff_scale hab).differentiable (by norm_num)) w).hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp w hs
  have H := hc.mul (hasFDerivAt_id w)
  have hh := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L h) H.fderiv
  convert! hh using 1
  simp only [Function.comp_apply,id_eq,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  ring

theorem radial_area (r : ℝ) (w h k : ℂ) :
    planeArea
      ((-(r/denominator w)*radialDot w h : ℝ)*w+(r : ℂ)*h)
      ((-(r/denominator w)*radialDot w k : ℝ)*w+(r : ℂ)*k) =
        r^2/denominator w*planeArea h k := by
  simp only [planeArea,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im]
  dsimp [denominator,radialDot]
  have hd : (1+w.re^2+w.im^2) ≠ 0 := (denominator_pos w).ne'
  field_simp [hd]
  ring

/-- The constructed actual radial change pulls the standard plane form
back to the already frozen affine quotient coefficient. -/
theorem flatten_standardForm {a b : ℝ} (hab : a < b) (w h k : ℂ) :
    planeArea (fderiv ℝ (flatten a b) w h) (fderiv ℝ (flatten a b) w k) =
      localForm a b w h k := by
  rw [flatten_fderiv hab,flatten_fderiv hab,scale_fderiv_apply hab,scale_fderiv_apply hab]
  rw [radial_area,localCoefficient_eq hab]
  rfl

theorem flatten_unflatten_fderiv {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∈ diskDomain a b) :
    (fderiv ℝ (flatten a b) (unflatten a b z)).comp (fderiv ℝ (unflatten a b) z) =
      ContinuousLinearMap.id ℝ ℂ := by
  have hi : DifferentiableAt ℝ (unflatten a b) z :=
    (((contDiffOn_unflatten a b) z hz).contDiffAt
      ((diskDomain_isOpen a b).mem_nhds hz)).differentiableAt (by simp)
  have heq : (flatten a b ∘ unflatten a b) =ᶠ[𝓝 z] id := by
    filter_upwards [(diskDomain_isOpen a b).mem_nhds hz] with y hy
    exact flatten_unflatten hy
  have hchain := fderiv_comp z ((contDiff_flatten hab).differentiable (by simp) _) hi
  rw [heq.fderiv_eq,fderiv_id] at hchain
  exact hchain.symm

/-- Actual native inverse pullback equals the standard form at EVERY
point of the full disk, in particular the singular endpoint at zero. -/
theorem unflatten_localForm {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∈ diskDomain a b) (h k : ℂ) :
    localForm a b (unflatten a b z)
      (fderiv ℝ (unflatten a b) z h) (fderiv ℝ (unflatten a b) z k) = planeArea h k := by
  rw [← flatten_standardForm hab]
  have he (v : ℂ) : fderiv ℝ (flatten a b) (unflatten a b z)
      (fderiv ℝ (unflatten a b) z v) = v := by
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) (flatten_unflatten_fderiv hab hz)
  rw [he h,he k]

end CannasHarness.Chapter29IntervalDarbouxRadialForm
