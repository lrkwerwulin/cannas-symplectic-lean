import CannasHarness.Chapter11HoferNativeBishopActualZeroDepthSingularLayer

/-! Two genuine Banach-valued mean-value estimates along a real inward
segment. Neither uses a bound or differentiability on the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
noncomputable section
open Set Metric Function
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem native_hofer_inward_unit_direction_for_actual_operator
    (T : P→L[ℝ]Y) {a : ℝ} (ha : 0<a) (hT : a<‖T‖) :
    ∃ v : P, ‖v‖=1 ∧ v.1≤0 ∧ a<‖T v‖ := by
  have hex : ∃ w : P,a*‖w‖<‖T w‖ := by
    by_contra! hh
    exact (not_le_of_gt hT) (T.opNorm_le_bound ha.le hh)
  obtain ⟨w,hw⟩ := hex
  have hNZ : w≠0 := by
    intro h
    simp [h] at hw
  have hn : 0<‖w‖ := norm_pos_iff.mpr hNZ
  let u : P := ‖w‖⁻¹ • w
  have hu : ‖u‖=1 := by
    rw [show u=‖w‖⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hU : a<‖T u‖ := by
    rw [show u=‖w‖⁻¹ • w from rfl,map_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),← div_eq_inv_mul]
    exact (lt_div_iff₀ hn).mpr hw
  by_cases hSide : u.1≤0
  · exact ⟨u,hu,hSide,hU⟩
  · refine ⟨-u,by simpa only [norm_neg] using hu,?_,by simpa only [map_neg,norm_neg] using hU⟩
    change -u.1≤0
    exact neg_nonpos.mpr (le_of_not_ge hSide)

theorem native_hofer_observation_value_or_true_Hessian_along_segment
    (f : P→Y) (z v : P) {h b : ℝ} (hh : 0<h) (hb : 0<b) (hv : ‖v‖=1)
    (hSmooth : ∀ t∈Icc (0:ℝ) h,ContDiffAt ℝ 2 f (z+t • v))
    (hJet : 2*b<‖fderiv ℝ f z v‖) :
    b*h<‖f (z+h • v)-f z‖ ∨
      ∃ t∈Ico (0:ℝ) h,b/h<‖iteratedFDeriv ℝ 2 f (z+t • v)‖ := by
  let γ : ℝ→P := fun t=>z+t • v
  let Q := fderiv ℝ f
  have hγ₀ : γ 0=z := by simp [γ]
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const v).const_add z)
  by_cases hB : ∀ t∈Ico (0:ℝ) h,‖iteratedFDeriv ℝ 2 f (γ t)‖≤b/h
  · left
    have hQ (t : ℝ) (ht : t∈Icc (0:ℝ) h) :
        HasDerivAt (Q∘γ) (fderiv ℝ Q (γ t) v) t := by
      have hDiff : DifferentiableAt ℝ Q (γ t) :=
        ((hSmooth t ht).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
      exact HasFDerivAt.comp_hasDerivAt t hDiff.hasFDerivAt (hγ t)
    have hF (t : ℝ) (ht : t∈Icc (0:ℝ) h) : HasDerivAt (f∘γ) (Q (γ t) v) t := by
      have hDiff : DifferentiableAt ℝ f (γ t) := (hSmooth t ht).differentiableAt (by norm_num)
      exact HasFDerivAt.comp_hasDerivAt t hDiff.hasFDerivAt (hγ t)
    have hQnorm (t : ℝ) (ht : t∈Ico (0:ℝ) h) :
        ‖fderiv ℝ Q (γ t) v‖≤b/h := by
      calc
        _≤‖fderiv ℝ Q (γ t)‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _=‖iteratedFDeriv ℝ 2 f (γ t)‖ := by
          rw [hv,mul_one,← norm_iteratedFDeriv_fderiv (n:=1)]
          simp only [Q,norm_iteratedFDeriv_one]
        _≤_ := hB t ht
    have hMeanQ := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht=>(hQ t ht).hasDerivWithinAt) hQnorm
    let u : ℝ→Y := fun t=>f (γ t)-t • (Q z v)
    have hu (t : ℝ) (ht : t∈Icc (0:ℝ) h) :
        HasDerivAt u ((Q (γ t)-Q z) v) t := by
      change HasDerivAt ((f∘γ)-(fun y : ℝ=>y • (Q z v))) (Q (γ t) v-Q z v) t
      simpa only [id_eq,one_smul] using
        (hF t ht).sub ((hasDerivAt_id t).smul_const (Q z v))
    have hUnorm (t : ℝ) (ht : t∈Ico (0:ℝ) h) : ‖(Q (γ t)-Q z) v‖≤b := by
      have hqt := hMeanQ t (Ico_subset_Icc_self ht)
      rw [Function.comp_apply,Function.comp_apply,hγ₀,sub_zero] at hqt
      calc
        _≤‖Q (γ t)-Q z‖ := (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hv,mul_one])
        _≤(b/h)*t := hqt
        _≤(b/h)*h := mul_le_mul_of_nonneg_left ht.2.le (div_nonneg hb.le hh.le)
        _=b := div_mul_cancel₀ _ hh.ne'
    have hMeanU := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht=>(hu t ht).hasDerivWithinAt) hUnorm h (right_mem_Icc.mpr hh.le)
    have hError : ‖(f (γ h)-f z)-h • (Q z v)‖≤b*h := by
      simp only [u,hγ₀,zero_smul,sub_zero] at hMeanU
      convert hMeanU using 2
      abel
    have hNorm : ‖h • (Q z v)‖ ≤ ‖f (γ h)-f z‖+‖(f (γ h)-f z)-h • (Q z v)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (f (γ h)-f z)
        ((f (γ h)-f z)-h • (Q z v))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hNorm
    have hGreat := mul_lt_mul_of_pos_left hJet hh
    change b*h<‖f (γ h)-f z‖
    nlinarith only [hNorm,hError,hGreat]
  · right
    push Not at hB
    exact hB

theorem native_hofer_inward_unit_line_true_depth_bounds
    (z v : P) (hvN : ‖v‖=1) (hv : v.1≤0) {h t : ℝ} (ht : t∈Icc (0:ℝ) h) :
    -z.1≤ -(z+t • v).1 ∧ -(z+t • v).1≤ -z.1+h ∧ dist (z+t • v) z=t := by
  have hvA : |v.1|≤1 := by
    rw [← hvN]
    exact norm_fst_le v
  have hvB : -1≤v.1 := by linarith only [neg_le_abs v.1,hvA]
  have hA := mul_nonpos_of_nonneg_of_nonpos ht.1 hv
  have hB := mul_le_mul_of_nonneg_left hvB ht.1
  refine ⟨?_,?_,?_⟩
  · change -z.1≤ -(z.1+t*v.1)
    linarith only [hA]
  · change -(z.1+t*v.1)≤ -z.1+h
    linarith only [hB,ht.2]
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hvN,mul_one]

#print axioms native_hofer_inward_unit_direction_for_actual_operator
#print axioms native_hofer_observation_value_or_true_Hessian_along_segment
#print axioms native_hofer_inward_unit_line_true_depth_bounds
end CannasHarness.Smooth.Ch11HoferNativeBubble
