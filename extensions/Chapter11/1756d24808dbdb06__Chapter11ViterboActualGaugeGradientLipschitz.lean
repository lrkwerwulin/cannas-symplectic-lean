import CannasHarness.Chapter11ViterboActualHomogeneousGaugeGradient
import Mathlib.Analysis.Normed.Module.Ray

/-! The true homogeneous gauge gradient is globally Lipschitz.
Its Hessian need not extend across the origin: a compact unit
sphere bounds the degree-zero derivative and the segment-through-zero
case is controlled via the exact norm identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 380000
noncomputable section
open Set Function Filter Topology Metric Module
open scoped RealInnerProductSpace NNReal ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualGaugeGradientLipschitz
open Ch11ViterboActualSphereGauge Ch11ViterboActualHomogeneousGaugeGradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
local notation "S" => Metric.sphere (0:E) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

omit [FiniteDimensional ℝ E] in
theorem actual_viterbo_gauge_gradient_contDiffOn (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) :
    ContDiffOn ℝ ∞ (actualViterboGaugeGradient r) (({0}:Set E)ᶜ) := by
  let A := InnerProductSpace.toDual ℝ E
  exact A.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    ((actual_viterbo_gauge_contDiffOn_punctured r hr hR).fderiv_of_isOpen isOpen_compl_singleton
      (by rfl))

theorem actual_viterbo_gauge_gradient_derivative_homogeneous_zero
    (r : S→ℝ) (hr : ∀p,0<r p) (hR : ContMDiff IV IR ∞ r)
    (a : ℝ) (ha : 0<a) (x : E) (hx : x≠0) :
    fderiv ℝ (actualViterboGaugeGradient r) (a•x)=fderiv ℝ (actualViterboGaugeGradient r) x := by
  let p := actualViterboGaugeGradient r
  let A : E→L[ℝ]E := a•ContinuousLinearMap.id ℝ E
  let P : E→E→L[ℝ]E := fderiv ℝ p
  have hD (z : E) (hz : z≠0) : HasFDerivAt p (P z) z :=
    (((actual_viterbo_gauge_gradient_contDiffOn r hr hR).contDiffAt
      (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have haX : A x≠0 := smul_ne_zero ha.ne' hx
  have hEq : (fun y : E=>p (A y))=(fun y=>a•p y) :=
    funext fun y=>actual_viterbo_gauge_gradient_smul r hr hR a ha y
  have h₁ : HasFDerivAt (fun y : E=>p (A y)) ((P (a•x)).comp A) x :=
    (hD (A x) haX).comp x A.hasFDerivAt
  have h₂ : HasFDerivAt (fun y : E=>a•p y) (a•P x) x := (hD x hx).const_smul a
  rw [hEq] at h₁
  have hc := h₁.unique h₂
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun L : E→L[ℝ]E=>L v) hc
  change P (a•x) (a•v)=a•P x v at he
  rw [map_smul] at he
  have hh := congrArg (fun z : E=>a⁻¹•z) he
  simpa only [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] using hh

theorem actual_viterbo_gauge_gradient_global_lipschitz (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) :
    ∃ L : ℝ≥0,LipschitzWith L (actualViterboGaugeGradient r) := by
  let p := actualViterboGaugeGradient r
  let U : Set E := ({0}:Set E)ᶜ
  let b : E→ℝ := fun x=>‖p x‖+‖fderiv ℝ p x‖
  have hOU : IsOpen U := isOpen_compl_singleton
  have hC : ContDiffOn ℝ ∞ p U := actual_viterbo_gauge_gradient_contDiffOn r hr hR
  have hCb : ContinuousOn b U :=
    hC.continuousOn.norm.add ((hC.continuousOn_fderiv_of_isOpen hOU (by simp)).norm)
  have hSU : S⊆U := by
    intro x hx
    change x≠0
    rintro rfl
    have h := mem_sphere_zero_iff_norm.mp hx
    simp at h
  obtain ⟨C,hCmax⟩ := (isCompact_sphere (0:E) 1).bddAbove_image (hCb.mono hSU)
  let L : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  have hBound (x : E) (hx : x∈S) : ‖p x‖≤L ∧ ‖fderiv ℝ p x‖≤L := by
    have h : b x≤C := hCmax (mem_image_of_mem b hx)
    exact ⟨(le_add_of_nonneg_right (norm_nonneg (fderiv ℝ p x))).trans (h.trans (le_max_left _ _)),
      (le_add_of_nonneg_left (norm_nonneg (p x))).trans (h.trans (le_max_left _ _))⟩
  have hRes (x : E) (hx : x≠0) : ‖x‖•(actualViterboUnitDirection x hx).val=x := by
    change ‖x‖•(‖x‖⁻¹•x)=x
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  have hgrowth (x : E) : ‖p x‖≤(L:ℝ)*‖x‖ := by
    by_cases hx : x=0
    · subst x
      change ‖actualViterboGaugeGradient r 0‖≤_
      simp only [actual_viterbo_gauge_gradient_zero r hr hR,norm_zero,mul_zero,le_refl]
    · let z := actualViterboUnitDirection x hx
      have h : p x=‖x‖•p z.val := (congrArg p (hRes x hx)).symm.trans
        (actual_viterbo_gauge_gradient_smul r hr hR ‖x‖ (norm_pos_iff.mpr hx) z.val)
      rw [h,norm_smul,Real.norm_of_nonneg (norm_nonneg x),mul_comm (L:ℝ)]
      exact mul_le_mul_of_nonneg_left ((hBound _ z.property).1) (norm_nonneg _)
  have hDb (x : E) (hx : x≠0) : ‖fderiv ℝ p x‖≤L := by
    let z := actualViterboUnitDirection x hx
    have hz : z.val≠0 := hSU z.property
    have h : fderiv ℝ p x=fderiv ℝ p z.val := (congrArg (fderiv ℝ p) (hRes x hx)).symm.trans
      (actual_viterbo_gauge_gradient_derivative_homogeneous_zero r hr hR ‖x‖
        (norm_pos_iff.mpr hx) z.val hz)
    rw [h]
    exact (hBound _ z.property).2
  refine ⟨L,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  by_cases h0 : (0:E)∈segment ℝ y x
  · have hRay : SameRay ℝ (-y) x := by
      simpa only [zero_sub,sub_zero] using (mem_segment_iff_sameRay.mp h0)
    have hNorm : ‖x-y‖=‖x‖+‖y‖ := by
      simpa only [sub_eq_add_neg,norm_neg,add_comm] using hRay.norm_add
    calc
      ‖p x-p y‖≤‖p x‖+‖p y‖ := norm_sub_le _ _
      _ ≤ (L:ℝ)*‖x‖+(L:ℝ)*‖y‖ := add_le_add (hgrowth x) (hgrowth y)
      _ = (L:ℝ)*‖x-y‖ := by rw [hNorm,mul_add]
  · have hD (z : E) (hz : z∈segment ℝ y x) : z≠0 := by
      rintro rfl
      exact h0 hz
    have hDiff (z : E) (hz : z∈segment ℝ y x) : DifferentiableAt ℝ p z :=
      (hC.contDiffAt (hOU.mem_nhds (hD z hz))).differentiableAt (by simp)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hDiff (fun z hz=>hDb z (hD z hz))
      (convex_segment (𝕜:=ℝ) y x) (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)

theorem actual_viterbo_gauge_contDiff_one (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) : ContDiff ℝ 1 (actualViterboSphereGauge r) := by
  obtain ⟨L,hL⟩ := actual_viterbo_gauge_gradient_global_lipschitz r hr hR
  let p := actualViterboGaugeGradient r
  have hD := actual_viterbo_gauge_hasFDerivAt_gradient r hr hR
  have h : fderiv ℝ (actualViterboSphereGauge r)=
      (innerSL ℝ : E→L[ℝ](E→L[ℝ]ℝ))∘p := funext fun x=>(hD x).fderiv
  refine contDiff_one_iff_fderiv.mpr ⟨fun x=>(hD x).differentiableAt,?_⟩
  rw [h]
  exact (innerSL ℝ : E→L[ℝ](E→L[ℝ]ℝ)).continuous.comp hL.continuous

#print axioms actual_viterbo_gauge_gradient_global_lipschitz
#print axioms actual_viterbo_gauge_contDiff_one
end CannasHarness.Smooth.Ch11ViterboActualGaugeGradientLipschitz
