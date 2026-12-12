import CannasHarness.Chapter11HoferNativeLongitudinalPoisson
import CannasHarness.Chapter11HoferNativePositiveEndAction
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The actual longitudinal mean has derivative the true contact
action, and its second derivative is the actual horizontal slice
area. The angular boundary cancels by the true u-seam and the
cylindrical equations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

/-- Differentiate the actual real slice mean using local dominated
parametric differentiation. A compact rectangle supplies the
uniform domination; no assumed interchange of limits. -/
theorem actual_open_halfPlane_differentiate_longitudinal_mean (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s : ℝ) (hs : 0<s) :
    HasDerivAt (nativeHalfLongitudinalMean f)
      (∫ t in (0:ℝ)..1,nativeCylinderPartial f domainS (s,t)) s := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let U := Ioo (s/2) (s+s/2)
  let K := Icc (s/2) (s+s/2) ×ˢ Icc (0:ℝ) 1
  let g := nativeCylinderPartial f domainS
  have hl : s/2<s := half_lt_self hs
  have hr : s<s+s/2 := by linarith
  have hsh : U∈𝓝 s := Ioo_mem_nhds hl hr
  have hComp : K⊆hoferOpenHalfPlane := fun z hz=>⟨(half_pos hs).trans_le hz.1.1,mem_univ z.2⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(s,0),⟨⟨hl.le,hr.le⟩,by simp⟩⟩
  have hgC := (nativeCylinderPartial_smoothOn_halfPlane f hf domainS).continuousOn
  obtain ⟨p,_,hMax⟩ := hK.exists_isMaxOn hKne ((hgC.mono hComp).norm)
  have hfc (r : ℝ) (hr : 0<r) : Continuous (fun t : ℝ=>f (r,t)) :=
    hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t=>⟨hr,mem_univ t⟩)
  have hgc (r : ℝ) (hr : 0<r) : Continuous (fun t : ℝ=>g (r,t)) :=
    hgC.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t=>⟨hr,mem_univ t⟩)
  have hFMeas : ∀ᶠ r in 𝓝 s,AEStronglyMeasurable (fun t : ℝ=>f (r,t)) μ :=
    mem_of_superset (Ioi_mem_nhds hs) (fun r hr=>(hfc r hr).aestronglyMeasurable)
  have hFi : Integrable (fun t : ℝ=>f (s,t)) μ := ((hfc s hs).intervalIntegrable (μ:=volume) 0 1).1
  have hGmeas : AEStronglyMeasurable (fun t : ℝ=>g (s,t)) μ := (hgc s hs).aestronglyMeasurable
  have hDom : ∀ᵐ t ∂μ, ∀ r∈U,‖g (r,t)‖≤‖g p‖ := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun t ht r hr=>
      hMax (show (r,t)∈K from ⟨Ioo_subset_Icc_self hr,Ioc_subset_Icc_self ht⟩))
  have hDint : Integrable (fun _ : ℝ=>‖g p‖) μ :=
    (intervalIntegrable_const (μ:=volume) (a:=(0:ℝ)) (b:=1) (c:=‖g p‖)).1
  have hFD : ∀ᵐ t ∂μ, ∀ r∈U,HasDerivAt (fun x : ℝ=>f (x,t)) (g (r,t)) r := by
    refine Eventually.of_forall (fun t r hr=>?_ )
    have hz : (r,t)∈hoferOpenHalfPlane := ⟨(half_pos hs).trans hr.1,mem_univ t⟩
    have hfa := ((hf (r,t) hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
    exact hfa.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    hsh hFMeas hFi hGmeas hDom hDint hFD
  change HasDerivAt (fun r : ℝ=>∫ t in (0:ℝ)..1,f (r,t)) (∫ t in (0:ℝ)..1,g (s,t)) s
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h.2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_hofer_mean_has_derivative_action
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (s : ℝ) (hs : 0<s) :
    HasDerivAt (nativeHalfLongitudinalMean F.a) (nativeHalfSliceAction α F.u s) s := by
  have hp := actual_open_halfPlane_differentiate_longitudinal_mean F.a F.smooth_a s hs
  have hEq :
      (∫ t in (0:ℝ)..1,nativeCylinderPartial F.a domainS (s,t))=nativeHalfSliceAction α F.u s :=
    intervalIntegral.integral_congr (fun t _=>(F.equations (s,t) ⟨hs,mem_univ t⟩).real_s)
  rw [←hEq]
  exact hp

/-- The native angular derivative of a matches at the seam. It is
forced by the actual u-seam, without a separate derivative or
matching real-value premise for a. -/
theorem actual_hofer_longitudinal_angular_derivative_matches_at_seam
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (s : ℝ) (hs : 0<s) :
    nativeCylinderPartial F.a domainT (s,1)=nativeCylinderPartial F.a domainT (s,0) := by
  have he := actual_cutoff_open_strip_seam_coefficients_match α F.u F.smooth_u F.a
    (fun _=>1) hSeam (fun _ _=>rfl) s hs
  rw [actual_cutoff_plane_coefficient_eval,actual_cutoff_plane_coefficient_eval,one_mul,one_mul] at he
  unfold nativeCylinderPartial
  rw [(F.equations (s,1) ⟨hs,mem_univ _⟩).real_t,(F.equations (s,0) ⟨hs,mem_univ _⟩).real_t,he]

theorem actual_hofer_angular_second_derivative_has_zero_exact_slice_integral
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (s : ℝ) (hs : 0<s) :
    (∫ t in (0:ℝ)..1,nativeCylinderPartial (nativeCylinderPartial F.a domainT) domainT (s,t))=0 := by
  let g := nativeCylinderPartial F.a domainT
  have hg := nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainT
  have hc : Continuous (fun t : ℝ=>nativeCylinderPartial g domainT (s,t)) :=
    (nativeCylinderPartial_smoothOn_halfPlane g hg domainT).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun t=>⟨hs,mem_univ t⟩)
  have hD (t : ℝ) : HasDerivAt (fun v : ℝ=>g (s,v)) (nativeCylinderPartial g domainT (s,t)) t := by
    have hz : (s,t)∈hoferOpenHalfPlane := ⟨hs,mem_univ t⟩
    have hgd := ((hg (s,t) hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
    exact hgd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t) (hc.intervalIntegrable _ _)]
  exact sub_eq_zero.mpr (actual_hofer_longitudinal_angular_derivative_matches_at_seam α R J F hSeam s hs)

/-- Native signed action is differentiable with derivative the exact
horizontal slice integral, for the actual compatible periodic seam. -/
theorem actual_hofer_action_has_derivative_horizontal_area
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0)) (s : ℝ) (hs : 0<s) :
    HasDerivAt (nativeHalfSliceAction α F.u)
      (∫ t in (0:ℝ)..1,nativeHalfHorizontalDensity α R J F.u (s,t)) s := by
  let g := nativeCylinderPartial F.a domainS
  have hg := nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainS
  have hC (v : P) : Continuous (fun t : ℝ=>nativeCylinderPartial (nativeCylinderPartial F.a v) v (s,t)) :=
    (nativeCylinderPartial_smoothOn_halfPlane (nativeCylinderPartial F.a v)
      (nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a v) v).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun t=>⟨hs,mem_univ t⟩)
  have heq : (∫ t in (0:ℝ)..1,nativeCylinderPartial g domainS (s,t))=
      ∫ t in (0:ℝ)..1,nativeHalfHorizontalDensity α R J F.u (s,t) := by
    have hp : (∫ t in (0:ℝ)..1,nativeCylinderLaplacian F.a (s,t))=
        ∫ t in (0:ℝ)..1,nativeHalfHorizontalDensity α R J F.u (s,t) :=
      intervalIntegral.integral_congr (fun t _=>
        actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F (s,t) ⟨hs,mem_univ t⟩)
    change (∫ t in (0:ℝ)..1,nativeCylinderPartial g domainS (s,t)+
        nativeCylinderPartial (nativeCylinderPartial F.a domainT) domainT (s,t))=_ at hp
    rw [intervalIntegral.integral_add
      ((hC domainS).intervalIntegrable _ _) ((hC domainT).intervalIntegrable _ _),
      actual_hofer_angular_second_derivative_has_zero_exact_slice_integral α R J F hSeam s hs,add_zero] at hp
    exact hp
  have h := actual_open_halfPlane_differentiate_longitudinal_mean g hg s hs
  rw [heq] at h
  apply h.congr_of_eventuallyEq
  refine mem_of_superset (Ioi_mem_nhds hs) ?_
  intro r hr
  exact intervalIntegral.integral_congr (fun t _=>(F.equations (r,t) ⟨hr,mem_univ t⟩).real_s.symm)

/-- A literal second derivative of the original mean, not an
extrinsic representation or a separate supplied second jet. -/
theorem actual_hofer_mean_second_derivative_eq_horizontal_slice
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0)) (s : ℝ) (hs : 0<s) :
    deriv (deriv (nativeHalfLongitudinalMean F.a)) s=
      ∫ t in (0:ℝ)..1,nativeHalfHorizontalDensity α R J F.u (s,t) := by
  have he : deriv (nativeHalfLongitudinalMean F.a)=ᶠ[𝓝 s] nativeHalfSliceAction α F.u :=
    mem_of_superset (Ioi_mem_nhds hs) (fun r hr=>(actual_hofer_mean_has_derivative_action α R J F r hr).deriv)
  rw [he.deriv_eq]
  exact (actual_hofer_action_has_derivative_horizontal_area α hα R hR J F hSeam s hs).deriv

#print axioms actual_open_halfPlane_differentiate_longitudinal_mean
#print axioms actual_hofer_mean_has_derivative_action
#print axioms actual_hofer_longitudinal_angular_derivative_matches_at_seam
#print axioms actual_hofer_angular_second_derivative_has_zero_exact_slice_integral
#print axioms actual_hofer_action_has_derivative_horizontal_area
#print axioms actual_hofer_mean_second_derivative_eq_horizontal_slice
end CannasHarness.Smooth.Ch11HoferEnergy
