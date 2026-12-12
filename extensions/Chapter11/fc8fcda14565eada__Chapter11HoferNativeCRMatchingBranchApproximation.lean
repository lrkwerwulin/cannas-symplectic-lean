import CannasHarness.Chapter11HoferNativeCRBranchTransitionJet

/-! Matching trace removes the singular scale factor in the true
operator derivative. The maximum norm is the actual stock norm of
the source chart, so horizontal projection stays in the same ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
set_option synthInstance.maxHeartbeats 640000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem native_hofer_CR_matching_trace_branch_gap
    (L R : P→O) (p : P) (ε K : ℝ) (hp : p.1=0)
    (hL : ContDiffOn ℝ 1 L (ball p ε)) (hR : ContDiffOn ℝ 1 R (ball p ε))
    (hTrace : ∀ z∈ball p ε,z.1=0→L z=R z)
    (hJ : ∀ z∈ball p ε,‖fderiv ℝ L z‖≤K ∧ ‖fderiv ℝ R z‖≤K)
    (z : P) (hz : z∈ball p ε) :
    ‖R z-L z‖≤(2*K)*|z.1| := by
  let z₀ : P := (0,z.2)
  have hNorm : ‖z-z₀‖=|z.1| := by
    change max ‖z.1-0‖ ‖z.2-z.2‖=_
    simp [Real.norm_eq_abs]
  have h₀ : z₀∈ball p ε := by
    have hh := mem_ball.mp hz
    rw [dist_eq_norm] at hh
    change max ‖z.1-p.1‖ ‖z.2-p.2‖<ε at hh
    rw [mem_ball,dist_eq_norm]
    change max ‖0-p.1‖ ‖z.2-p.2‖<ε
    rw [hp,sub_zero,norm_zero,max_eq_right (norm_nonneg _)]
    exact (le_max_right _ _).trans_lt hh
  let F := fun y=>R y-L y
  have hD₁ (x : P) (hx : x∈ball p ε) : DifferentiableAt ℝ L x :=
    ((hL x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hD₂ (x : P) (hx : x∈ball p ε) : DifferentiableAt ℝ R x :=
    ((hR x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hDF (x : P) (hx : x∈ball p ε) : DifferentiableAt ℝ F x := (hD₂ x hx).sub (hD₁ x hx)
  have hBound (x : P) (hx : x∈ball p ε) : ‖fderiv ℝ F x‖≤2*K := by
    have hd : fderiv ℝ F x=fderiv ℝ R x-fderiv ℝ L x := fderiv_fun_sub (hD₂ x hx) (hD₁ x hx)
    rw [hd]
    calc
      _≤‖fderiv ℝ R x‖+‖fderiv ℝ L x‖ := norm_sub_le (fderiv ℝ R x) (fderiv ℝ L x)
      _≤K+K := add_le_add (hJ x hx).2 (hJ x hx).1
      _=2*K := by ring
  have h := (convex_ball p ε).norm_image_sub_le_of_norm_fderiv_le hDF hBound h₀ hz
  have hEq : F z₀=0 := sub_eq_zero.mpr (hTrace z₀ h₀ rfl).symm
  rw [hEq,sub_zero,hNorm] at h
  exact h

theorem native_hofer_CR_smooth_matching_mix_uniform
    (L R : P→O) (p : P) (ε K : ℝ) (hε : 0<ε) (hp : p.1=0) (hK : 0≤K)
    (hL : ContDiffOn ℝ 1 L (ball p ε)) (hR : ContDiffOn ℝ 1 R (ball p ε))
    (hTrace : ∀ z∈ball p ε,z.1=0→L z=R z)
    (hJ : ∀ z∈ball p ε,‖fderiv ℝ L z‖≤K ∧ ‖fderiv ℝ R z‖≤K) :
    ∃ M≥0,∀ (n : ℕ) (z : P),z∈ball p ε→
      ‖nativeHoferCRSmoothBranchMix L R n z‖≤M ∧
      ∀ e : P,‖fderiv ℝ (nativeHoferCRSmoothBranchMix L R n) z e‖≤M*‖e‖ := by
  obtain ⟨D,hD,hD'⟩ := native_hofer_CR_transition_deriv_uniform
  let Mv := ‖L p‖+‖R p‖+2*K*ε
  let Md := K+2*K+D*(2*K)
  have hMv : 0≤Mv := by dsimp [Mv]; positivity
  have hMd : 0≤Md := by dsimp [Md]; positivity
  refine ⟨max Mv Md,hMv.trans (le_max_left _ _),fun n z hz=>?_⟩
  have hDL (x : P) (hx : x∈ball p ε) : DifferentiableAt ℝ L x :=
    ((hL x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hDR (x : P) (hx : x∈ball p ε) : DifferentiableAt ℝ R x :=
    ((hR x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hRamp₀ : 0≤nativeHoferCRBranchRamp n z := Real.smoothTransition.nonneg _
  have hRamp₁ : nativeHoferCRBranchRamp n z≤1 := Real.smoothTransition.le_one _
  constructor
  · have hdist : ‖z-p‖≤ε := le_of_lt ((dist_eq_norm z p) ▸ mem_ball.mp hz)
    have hLV : ‖L z‖≤‖L p‖+K*ε := by
      have hd := (convex_ball p ε).norm_image_sub_le_of_norm_fderiv_le hDL (fun x hx=>(hJ x hx).1)
        (mem_ball_self hε) hz
      calc
        ‖L z‖=‖L p+(L z-L p)‖ := by rw [add_sub_cancel]
        _≤‖L p‖+‖L z-L p‖ := norm_add_le _ _
        _≤_ := add_le_add_right (hd.trans (mul_le_mul_of_nonneg_left hdist hK)) _
    have hRV : ‖R z‖≤‖R p‖+K*ε := by
      have hd := (convex_ball p ε).norm_image_sub_le_of_norm_fderiv_le hDR (fun x hx=>(hJ x hx).2)
        (mem_ball_self hε) hz
      calc
        ‖R z‖=‖R p+(R z-R p)‖ := by rw [add_sub_cancel]
        _≤‖R p‖+‖R z-R p‖ := norm_add_le _ _
        _≤_ := add_le_add_right (hd.trans (mul_le_mul_of_nonneg_left hdist hK)) _
    let a := nativeHoferCRBranchRamp n z
    have hMix : nativeHoferCRSmoothBranchMix L R n z=(1-a) • L z+a • R z := by
      change L z+a • (R z-L z)=_
      have hs : (1-a) • L z=(1:ℝ) • L z-a • L z := sub_smul 1 a (L z)
      rw [smul_sub,hs,one_smul]
      abel
    rw [hMix]
    have h1a : 0≤1-a := sub_nonneg.mpr hRamp₁
    have h1a' : 1-a≤1 := sub_le_self _ hRamp₀
    calc
      _≤‖(1-a) • L z‖+‖a • R z‖ := norm_add_le _ _
      _≤‖L z‖+‖R z‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg h1a,Real.norm_of_nonneg hRamp₀]
        exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1a' (norm_nonneg (L z)))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hRamp₁ (norm_nonneg (R z)))
      _≤Mv := by dsimp [Mv]; linarith
      _≤max Mv Md := le_max_left _ _
  · intro e
    rw [native_hofer_CR_smooth_branch_mix_jet L R z e (hDL z hz) (hDR z hz) n]
    have hLJ : ‖fderiv ℝ L z e‖≤K*‖e‖ :=
      ((fderiv ℝ L z).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hJ z hz).1 (norm_nonneg _))
    have hRJ : ‖fderiv ℝ R z e‖≤K*‖e‖ :=
      ((fderiv ℝ R z).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hJ z hz).2 (norm_nonneg _))
    have hMiddle : ‖nativeHoferCRBranchRamp n z • ((fderiv ℝ R z-fderiv ℝ L z) e)‖≤2*K*‖e‖ := by
      rw [norm_smul,Real.norm_of_nonneg hRamp₀,sub_apply]
      calc
        _≤1*‖fderiv ℝ R z e-fderiv ℝ L z e‖ := mul_le_mul_of_nonneg_right hRamp₁ (norm_nonneg _)
        _≤_ := by rw [one_mul]; exact (norm_sub_le _ _).trans (by linarith)
    have hLast : ‖(fderiv ℝ (nativeHoferCRBranchRamp n) z e) • (R z-L z)‖≤(D*(2*K))*‖e‖ := by
      rw [native_hofer_CR_branch_ramp_jet,norm_smul,norm_mul,norm_mul]
      let ρn : ℝ := (n:ℝ)+1
      change ‖deriv Real.smoothTransition (ρn*z.1)‖*(‖ρn‖*‖e.1‖)*‖R z-L z‖≤_
      have hρn : 0<ρn := by dsimp [ρn]; positivity
      have he : ‖e.1‖≤‖e‖ := le_max_left _ _
      by_cases hs : ρn*z.1∈Icc (0:ℝ) 1
      · have hz₀ : 0≤z.1 := nonneg_of_mul_nonneg_right hs.1 hρn
        have hGap := native_hofer_CR_matching_trace_branch_gap L R p ε K hp hL hR hTrace hJ z hz
        rw [Real.norm_of_nonneg hρn.le]
        rw [abs_of_nonneg hz₀] at hGap
        calc
          _ ≤ D*(ρn*‖e.1‖)*((2*K)*z.1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hD' (ρn*z.1)) (mul_nonneg hρn.le (norm_nonneg _)))
              hGap (norm_nonneg _) (mul_nonneg hD (mul_nonneg hρn.le (norm_nonneg _)))
          _ = (D*(2*K)*‖e.1‖)*(ρn*z.1) := by ring
          _ ≤ (D*(2*K)*‖e.1‖)*1 := mul_le_mul_of_nonneg_left hs.2 (by positivity)
          _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left he (by positivity)
      · rw [native_hofer_CR_smooth_transition_deriv_zero_outside _ hs,norm_zero,zero_mul,zero_mul]
        positivity
    calc
      _≤‖fderiv ℝ L z e+nativeHoferCRBranchRamp n z • ((fderiv ℝ R z-fderiv ℝ L z) e)‖+
          ‖(fderiv ℝ (nativeHoferCRBranchRamp n) z e) • (R z-L z)‖ := norm_add_le _ _
      _≤_ := (add_le_add (norm_add_le _ _) le_rfl).trans (add_le_add (add_le_add hLJ hMiddle) hLast)
      _=Md*‖e‖ := by dsimp [Md]; ring
      _≤max Mv Md*‖e‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

#print axioms native_hofer_CR_matching_trace_branch_gap
#print axioms native_hofer_CR_smooth_matching_mix_uniform
end CannasHarness.Smooth.Ch11HoferNativeBoundary
