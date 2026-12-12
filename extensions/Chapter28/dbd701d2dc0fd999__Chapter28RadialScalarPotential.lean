import CannasHarness.Chapter28NativeOneFormCoefficient
import NativeDHSmoothParameterHigher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! TRUE radial scalar integral. Smoothness uses the exact checked closed-
interval parameter-integration provider; the derivative is proved by native
parameter differentiation and FTC, with closedness used in the integrand. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28RadialScalarPotential
open NativeDHSmoothParameterIntegral NativeDHSmoothParameterHigher
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialPath (p x : E) (t : ℝ) : E := p+t•(x-p)
def scalarIntegrand (A : E → E →L[ℝ] ℝ) (p : E) (q : E × ℝ) : ℝ := A (radialPath p q.1 q.2) (q.1-p)
def coefficientPotential (A : E → E →L[ℝ] ℝ) (p x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, scalarIntegrand A p (x,t)

@[simp] theorem coefficientPotential_center (A : E → E →L[ℝ] ℝ) (p : E) : coefficientPotential A p p = 0 := by
  simp [coefficientPotential,scalarIntegrand,radialPath]

theorem radialPath_mem_ball {p x : E} {r t : ℝ} (hx : x ∈ ball p r) (ht : t ∈ Icc (0 : ℝ) 1) :
    radialPath p x t ∈ ball p r := by
  have he : radialPath p x t - p = t•(x-p) := by unfold radialPath; abel
  rw [mem_ball,dist_eq_norm]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (x-p))).trans_lt (by simpa [dist_eq_norm] using hx)

theorem scalarIntegrand_contDiffOn (A : E → E →L[ℝ] ℝ) (p : E) (r : ℝ)
    (hA : ContDiffOn ℝ ∞ A (ball p r)) :
    ContDiffOn ℝ ∞ (scalarIntegrand A p) (ball p r ×ˢ I) := by
  have hP : ContDiff ℝ ∞ (fun q : E × ℝ ↦ radialPath p q.1 q.2) :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  have hAP : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ A (radialPath p q.1 q.2)) (ball p r ×ˢ I) :=
    hA.comp hP.contDiffOn (fun _ hq ↦ radialPath_mem_ball hq.1 hq.2)
  exact hAP.clm_apply (contDiff_fst.sub contDiff_const).contDiffOn

theorem coefficientPotential_contDiffOn (A : E → E →L[ℝ] ℝ) (p : E) (r : ℝ)
    (hA : ContDiffOn ℝ ∞ A (ball p r)) :
    ContDiffOn ℝ ∞ (coefficientPotential A p) (ball p r) :=
  contDiffOn_parameter_integral isOpen_ball (scalarIntegrand A p) (scalarIntegrand_contDiffOn A p r hA)

/-- Identify the genuine relative spatial derivative used by the checked
closed-interval integral, including t=0 and t=1. -/
theorem scalarIntegrand_spatialDerivative (A : E → E →L[ℝ] ℝ) (p : E) (r : ℝ)
    (hA : ContDiffOn ℝ ∞ A (ball p r)) {x : E} (hx : x ∈ ball p r)
    {t : ℝ} (ht : t ∈ I) (a : E) :
    spatialDerivative (scalarIntegrand A p) (ball p r) (x,t) a =
      A (radialPath p x t) a + fderiv ℝ A (radialPath p x t) (t•a) (x-p) := by
  have hF := (scalarIntegrand_contDiffOn A p r hA).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hq : HasFDerivAt (fun y : E ↦ (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have H₁ : HasFDerivAt (fun y : E ↦ scalarIntegrand A p (y,t))
      (spatialDerivative (scalarIntegrand A p) (ball p r) (x,t)) x := by
    have H := (hF.differentiableOn one_ne_zero (x,t) ⟨hx,ht⟩).hasFDerivWithinAt
    have hMap : MapsTo (fun y : E ↦ (y,t)) (ball p r) (ball p r ×ˢ I) := fun _ hy ↦ ⟨hy,ht⟩
    exact (H.comp x hq.hasFDerivWithinAt hMap).hasFDerivAt (isOpen_ball.mem_nhds hx)
  have hP : HasFDerivAt (fun y : E ↦ radialPath p y t) (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p
  have hp := radialPath_mem_ball hx ht
  have hAt : DifferentiableAt ℝ A (radialPath p x t) :=
    ((hA _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have H₂ := (hAt.hasFDerivAt.comp x hP).clm_apply ((hasFDerivAt_id x).sub_const p)
  have H := congrArg (fun L : E →L[ℝ] ℝ ↦ L a) (H₁.unique H₂)
  exact H

/-- The closedness symmetry converts the actual spatial derivative to an
actual time derivative, rather than postulating differentiation of the integral. -/
theorem hasDerivAt_timePrimitive (A : E → E →L[ℝ] ℝ) (p : E) (r : ℝ)
    (hA : ContDiffOn ℝ ∞ A (ball p r))
    (hs : ∀ y ∈ ball p r, ∀ a b, fderiv ℝ A y a b = fderiv ℝ A y b a)
    {x : E} (hx : x ∈ ball p r) {t : ℝ} (ht : t ∈ I) (a : E) :
    HasDerivAt (fun s : ℝ ↦ s * A (radialPath p x s) a)
      (spatialDerivative (scalarIntegrand A p) (ball p r) (x,t) a) t := by
  have hp := radialPath_mem_ball hx ht
  have hAt : DifferentiableAt ℝ A (radialPath p x t) :=
    ((hA _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have hP : HasDerivAt (fun s : ℝ ↦ radialPath p x s) (x-p) t := by
    simpa only [one_smul,radialPath,id_eq] using ((hasDerivAt_id t).smul_const (x-p)).const_add p
  have hEval : HasDerivAt (fun s : ℝ ↦ A (radialPath p x s) a)
      (fderiv ℝ A (radialPath p x t) (x-p) a) t :=
    (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp_hasDerivAt t (hAt.hasFDerivAt.comp_hasDerivAt t hP)
  have hval : spatialDerivative (scalarIntegrand A p) (ball p r) (x,t) a =
      A (radialPath p x t) a + t * fderiv ℝ A (radialPath p x t) (x-p) a := by
    rw [scalarIntegrand_spatialDerivative A p r hA hx ht a]
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [hs _ hp a (x-p)]
  rw [hval]
  convert! (hasDerivAt_id t).mul hEval using 1
  all_goals first | rfl | simp only [id_eq,one_mul]

/-- The TRUE radial scalar integral differentiates to the ACTUAL covector
coefficient on the SAME open convex ball. -/
theorem hasFDerivAt_coefficientPotential (A : E → E →L[ℝ] ℝ) (p : E) (r : ℝ)
    (hA : ContDiffOn ℝ ∞ A (ball p r))
    (hs : ∀ y ∈ ball p r, ∀ a b, fderiv ℝ A y a b = fderiv ℝ A y b a)
    {x : E} (hx : x ∈ ball p r) : HasFDerivAt (coefficientPotential A p) (A x) x := by
  let F := scalarIntegrand A p
  let U := ball p r
  have hF : ContDiffOn ℝ 1 F (U ×ˢ I) :=
    (scalarIntegrand_contDiffOn A p r hA).of_le (by simp)
  have hD : ContinuousOn (spatialDerivative F U) (U ×ˢ I) :=
    (hF.continuousOn_fderivWithin (isOpen_ball.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one) le_rfl).clm_comp continuousOn_const
  have hDx : ContinuousOn (fun t : ℝ ↦ spatialDerivative F U (x,t)) I :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hx,ht⟩)
  have hDI : IntervalIntegrable (fun t : ℝ ↦ spatialDerivative F U (x,t)) volume 0 1 :=
    hDx.intervalIntegrable_of_Icc zero_le_one
  have he : (∫ t in (0 : ℝ)..1, spatialDerivative F U (x,t)) = A x := by
    apply ContinuousLinearMap.ext
    intro a
    rw [ContinuousLinearMap.intervalIntegral_apply hDI a]
    have hIa : IntervalIntegrable (fun t : ℝ ↦ spatialDerivative F U (x,t) a) volume 0 1 :=
      ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_continuousOn hDx).intervalIntegrable_of_Icc zero_le_one
    have hFTC (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ s * A (radialPath p x s) a) (spatialDerivative F U (x,t) a) t := by
      have ht' : t ∈ I := by
        simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one),I] using ht
      exact hasDerivAt_timePrimitive A p r hA hs hx ht' a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC hIa]
    simp [radialPath]
  have H := hasFDerivAt_parameter_integral isOpen_ball F hF x hx
  rw [he] at H
  exact H

end CannasHarness.Chapter28RadialScalarPotential
