import CannasHarness.Chapter11HoferNativeShrinkingLogPolarAction
import CannasHarness.Chapter11HoferNativeLongitudinalMeanCurvature

/-! Actual exp-weighted signed flux on a given native CR plane.
It is the derivative of the exponential height mean on the outer
end, and tends to zero as the circles shrink into the smooth
Cartesian center. The weight need not be an admissible cutoff:
these are genuine smooth one-form identities. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "k" => nativeHoferTurn

/-- A monotone flux starting at zero cannot have positive value if
its actual primitive stays bounded on the outer ray. -/
theorem native_nondecreasing_zero_initial_flux_bounded_outer_primitive
    (W b : ℝ→ℝ) (hW : Monotone W) (h0 : Tendsto W atBot (𝓝 0))
    (hD : ∀ s≥1,HasDerivAt b (W s) s)
    (C : ℝ) (hC : ∀ s≥1,b s≤C) :
    ∀ x,W x=0 := by
  intro x
  have hN : 0≤W x := le_of_tendsto h0 ((eventually_le_atBot x).mono (fun y hy=>hW hy))
  apply le_antisymm _ hN
  by_contra! hx
  let r := max (1:ℝ) x
  have hr1 : 1≤r := le_max_left _ _
  have hR : 0<W r := hx.trans_le (hW (le_max_right _ _))
  have hB : b r≤C := hC r hr1
  let s := r+(C-b r+1)/W r
  have hrs : r≤s := le_add_of_nonneg_right (div_nonneg (by linarith) hR.le)
  have hI : IntervalIntegrable W volume r s := hW.intervalIntegrable
  have hFTC : (∫ t in r..s,W t)=b s-b r := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hI
    intro t ht
    rw [uIcc_of_le hrs] at ht
    exact hD t (hr1.trans ht.1)
  have hG := intervalIntegral.integral_mono_on (μ:=volume) hrs
    (intervalIntegrable_const (c:=W r)) hI (fun t ht=>hW ht.1)
  rw [hFTC,intervalIntegral.integral_const,smul_eq_mul] at hG
  have he : (s-r)*W r=C-b r+1 := by
    dsimp [s]
    rw [add_sub_cancel_left,div_mul_cancel₀ _ hR.ne']
  rw [he] at hG
  linarith [hC s (hr1.trans hrs)]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_exp_mean_has_derivative_weighted_flux
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (s : ℝ) (hs : 0<s) :
    HasDerivAt (nativeHalfLongitudinalMean (Real.exp∘F.a))
      (nativeCutoffEndFlux α F.u F.a Real.exp s) s := by
  let b := Real.exp∘F.a
  have hb : ContDiffOn ℝ ∞ b hoferOpenHalfPlane := Real.contDiff_exp.comp_contDiffOn F.smooth_a
  have hd := actual_open_halfPlane_differentiate_longitudinal_mean b hb s hs
  have he :
      (∫ t in (0:ℝ)..1,nativeCylinderPartial b domainS (s,t))=
        nativeCutoffEndFlux α F.u F.a Real.exp s := by
    unfold nativeCutoffEndFlux
    apply intervalIntegral.integral_congr
    intro t _
    let z : P := (s,t)
    have hz : z∈hoferOpenHalfPlane := ⟨hs,mem_univ _⟩
    have ha := ((F.smooth_a z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
    have hExp : fderiv ℝ b z=Real.exp (F.a z) • fderiv ℝ F.a z := ha.hasFDerivAt.exp.fderiv
    change fderiv ℝ b z domainS=nativePlaneCoefficient (actualCutoffPullback α F.u F.a Real.exp) domainT z
    rw [hExp,smul_apply,smul_eq_mul,actual_cutoff_plane_coefficient_eval]
    exact congrArg (fun q : ℝ=>Real.exp (F.a z)*q) (F.equations z hz).real_s
  rw [←he]
  exact hd

theorem actual_native_log_polar_exp_flux_eq_radial
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ p (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v)) (s : ℝ) :
    nativeCutoffEndFlux α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) Real.exp s=
      nativePlaneRadialActionExpression (Real.exp∘F.a) (Real.exp (k*s)) := by
  unfold nativeCutoffEndFlux nativePlaneRadialActionExpression
  apply intervalIntegral.integral_congr
  intro t _
  let z : P := (s,t)
  let U := F.u∘nativeHoferLogPolar
  let a := F.a∘nativeHoferLogPolar
  let b := Real.exp∘F.a
  let q := nativeHoferLogPolar z
  let v := k • q
  have hCR := actual_native_whole_plane_log_polar_equations α R hR J hJ2 F z
  have hDA := (actual_native_whole_plane_log_polar_derivatives α R (fun p v=>J p v) F z).2
  have hS := (native_hofer_log_polar_columns z).1
  have hExp : fderiv ℝ b q=Real.exp (F.a q) • fderiv ℝ F.a q :=
    (F.smooth_a.differentiable (by simp) q).hasFDerivAt.exp.fderiv
  change nativePlaneCoefficient (actualCutoffPullback α U a Real.exp) domainT z=fderiv ℝ b q v
  rw [actual_cutoff_plane_coefficient_eval,hExp,smul_apply,smul_eq_mul]
  have hDA' : fderiv ℝ a z domainS=fderiv ℝ F.a q v := by
    change fderiv ℝ (F.a∘nativeHoferLogPolar) z domainS=_
    rw [hDA,ContinuousLinearMap.comp_apply,hS]
  exact congrArg (fun u : ℝ=>Real.exp (a z)*u) (hCR.real_s.symm.trans hDA')

theorem actual_native_log_polar_shrinking_exp_contact_flux
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ p (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v)) :
    Tendsto (nativeCutoffEndFlux α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) Real.exp)
      atBot (𝓝 0) := by
  have hR0 : Tendsto (fun s : ℝ=>Real.exp (k*s)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot native_hofer_turn_pos)
  have hC := ((native_plane_radial_action_expression_continuous (Real.exp∘F.a)
    (Real.contDiff_exp.comp F.smooth_a)).continuousAt (x:=0)).tendsto.comp hR0
  rw [native_plane_radial_action_expression_zero] at hC
  exact hC.congr (fun s=>(actual_native_log_polar_exp_flux_eq_radial α R hR J hJ2 F s).symm)

#print axioms native_nondecreasing_zero_initial_flux_bounded_outer_primitive
#print axioms actual_native_exp_mean_has_derivative_weighted_flux
#print axioms actual_native_log_polar_exp_flux_eq_radial
#print axioms actual_native_log_polar_shrinking_exp_contact_flux
end CannasHarness.Smooth.Ch11HoferEnergy
