import CannasHarness.Chapter11HoferNativeRoundMarginCompact

/-! Two-sided compact-local approximation of the genuine rescaled
circle by the limiting affine line. A transverse normal segment
catches actual zeroes; the reverse direction uses exact projection
onto the nondegenerate affine line. No map convergence is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel

theorem native_round_rescaled_frontier_approximates_limit_line
    {r : ℝ} {b : ℕ→P} {ρ : ℕ→ℝ} {p : P} {d : ℝ}
    (hr : 0<r) (hp : 0<nativeHoferRadiusSq p)
    (hρ₀ : ∀ n,0<ρ n) (hb : Tendsto b atTop (𝓝 p)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hℓ : Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ n) (b n)) atTop (𝓝 d))
    {W : Set P} (hW : IsCompact W) (hLine : W⊆nativeRoundLimitLine p d)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ z∈W,∃ w∈frontier
      (nativeBubbleAffine (b n) (ρ n) ⁻¹' nativeHoferRoundDisk r),dist z w<ε := by
  let η := ε/(‖p‖+1)
  have hPos : 0<‖p‖+1 := by positivity
  have hη : 0<η := div_pos hε hPos
  have hP : 0<η*nativeHoferRadiusSq p := mul_pos hη hp
  let Wm := (fun z : P=>z+(-η) • p) '' W
  let Wp := (fun z : P=>z+η • p) '' W
  have hCm : IsCompact Wm := hW.image (continuous_id.add continuous_const)
  have hCp : IsCompact Wp := hW.image (continuous_id.add continuous_const)
  have hWm : Wm⊆nativeRoundLimitHalfPlane p d := by
    rintro _ ⟨z,hz,rfl⟩
    change nativeRoundNormalEval p (z+(-η) • p)<d
    rw [native_round_normal_eval_add_smul,show nativeRoundNormalEval p z=d from hLine hz]
    linarith
  have hWp : Wp⊆nativeRoundLimitExterior p d := by
    rintro _ ⟨z,hz,rfl⟩
    change d<nativeRoundNormalEval p (z+η • p)
    rw [native_round_normal_eval_add_smul,show nativeRoundNormalEval p z=d from hLine hz]
    linarith
  filter_upwards [native_round_rescaled_compact_strict_interior hρ₀ hb hρ hℓ hCm hWm,
    native_round_rescaled_compact_strict_exterior hρ₀ hb hρ hℓ hCp hWp] with n hm hplus
  intro z hz
  let f : ℝ→ℝ := fun t=>nativeRoundAffineMargin (b n) (ρ n)
    (nativeRoundBoundaryOffset r (ρ n) (b n)) (z+t • p)
  have hf : Continuous f := (native_round_margin_continuous _ _ _).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hfm : f (-η)<0 :=
    (native_round_rescaled_mem_iff_margin_neg (hρ₀ n) (b n) _).mp (hm ⟨z,hz,rfl⟩)
  have hfn : 0<f η := by
    have hN : ¬ nativeHoferRadiusSq (nativeBubbleAffine (b n) (ρ n) (z+η • p))≤r^2 :=
      hplus ⟨z,hz,rfl⟩
    have hE := sub_pos.mpr (not_le.mp hN)
    rw [native_round_scaled_defining_error (hρ₀ n) (b n) (z+η • p)] at hE
    by_contra! h
    exact hE.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num : (0:ℝ)≤2) (hρ₀ n).le) h)
  obtain ⟨t,ht,hZero⟩ := intermediate_value_Icc (neg_le_self hη.le) hf.continuousOn
    (show 0∈Icc (f (-η)) (f η) from ⟨hfm.le,hfn.le⟩)
  refine ⟨z+t • p,(native_round_rescaled_frontier_iff_margin_zero hr (hρ₀ n) (b n) _).mpr hZero,?_⟩
  rw [dist_comm z,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  calc
    |t| *‖p‖≤η*‖p‖ := mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg _)
    _<η*(‖p‖+1) := mul_lt_mul_of_pos_left (by linarith) hη
    _=ε := div_mul_cancel₀ _ hPos.ne'

theorem native_round_limit_line_approximates_rescaled_frontier
    {r : ℝ} {b : ℕ→P} {ρ : ℕ→ℝ} {p : P} {d : ℝ}
    (hr : 0<r) (hp : 0<nativeHoferRadiusSq p)
    (hρ₀ : ∀ n,0<ρ n) (hb : Tendsto b atTop (𝓝 p)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hℓ : Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ n) (b n)) atTop (𝓝 d))
    {W : Set P} (hW : IsCompact W) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ z∈W, z∈frontier
      (nativeBubbleAffine (b n) (ρ n) ⁻¹' nativeHoferRoundDisk r)→
      ∃ w∈nativeRoundLimitLine p d,dist z w<ε := by
  let A := nativeHoferRadiusSq p
  let γ := ε*A/(‖p‖+1)
  have hPos : 0<‖p‖+1 := by positivity
  have hγ : 0<γ := div_pos (mul_pos hε hp) hPos
  have hU := native_round_margin_tendsto_uniform_on_compact hb hρ hℓ W hW
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) γ hγ] with n hn
  intro z hz hzFrontier
  let g := nativeRoundNormalEval p z-d
  let t := -g/A
  have hF₀ := (native_round_rescaled_frontier_iff_margin_zero hr (hρ₀ n) (b n) z).mp hzFrontier
  have hG : |g|<γ := by
    have hD := hn z hz
    rw [hF₀,Real.dist_eq,sub_zero] at hD
    exact hD
  have hT : t*A= -g := div_mul_cancel₀ _ hp.ne'
  have hLine : z+t • p∈nativeRoundLimitLine p d := by
    change nativeRoundNormalEval p (z+t • p)=d
    rw [native_round_normal_eval_add_smul,hT]
    dsimp only [g]
    ring
  refine ⟨z+t • p,hLine,?_⟩
  calc
    dist z (z+t • p)= (|g|/A)*‖p‖ := by
      rw [dist_comm z,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      change |-g/A| *‖p‖=_
      rw [abs_div,abs_neg,abs_of_pos hp]
    _≤(|g|/A)*(‖p‖+1) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (abs_nonneg _) hp.le)
    _<(γ/A)*(‖p‖+1) := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hG hp) hPos
    _=ε := by dsimp only [γ]; field_simp [show A≠0 from hp.ne',hPos.ne']

#print axioms native_round_rescaled_frontier_approximates_limit_line
#print axioms native_round_limit_line_approximates_rescaled_frontier
end CannasHarness.Smooth.Ch11HoferNativeBubble
