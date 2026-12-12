import CannasHarness.Chapter11HoferNativeSameCylindricalJAlignedReflection

/-! The exact axial pasting bound. A line segment cuts the actual
left/right source half-planes at a point of the same open ball.
No equality of the two normal derivatives is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
set_option synthInstance.maxHeartbeats 620000
noncomputable section
open Set Filter Metric Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

theorem native_hofer_ball_axis_segment_split {p x y : P} {ρ : ℝ}
    (hx : x∈ball p ρ) (hy : y∈ball p ρ) (hxn : x.1≤0) (hyp : 0<y.1) :
    ∃ w∈ball p ρ,w.1=0 ∧ ‖x-w‖+‖w-y‖=‖x-y‖ := by
  have hden : 0<y.1-x.1 := sub_pos.mpr (hxn.trans_lt hyp)
  let t : ℝ := -x.1/(y.1-x.1)
  have ht₀ : 0≤t := div_nonneg (neg_nonneg.mpr hxn) hden.le
  have ht₁ : t≤1 := (div_le_iff₀ hden).mpr (by linarith)
  let w : P := (1-t) • x+t • y
  have hw : w∈ball p ρ :=
    (convex_ball p ρ) hx hy (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
  have hwt : w.1=0 := by
    change (1-t)*x.1+t*y.1=0
    dsimp only [t]
    field_simp [ne_of_gt hden]
    ring
  have hxw : x-w=t • (x-y) := by
    change x-((1-t) • x+t • y)=t • (x-y)
    rw [sub_add_eq_sub_sub,sub_smul,one_smul,sub_sub_cancel,smul_sub]
  have hwy : w-y=(1-t) • (x-y) := by
    change (1-t) • x+t • y-y=(1-t) • (x-y)
    have hTail : t • y-y= -((1-t) • y) := by rw [sub_smul,one_smul,neg_sub]
    rw [add_sub_assoc,smul_sub,hTail]
    exact (sub_eq_add_neg _ _).symm
  refine ⟨w,hw,hwt,?_⟩
  rw [hxw,hwy,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht₀,
    abs_of_nonneg (sub_nonneg.mpr ht₁),←add_mul]
  ring

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Both literal Frechet derivatives have a single bound on a smaller
genuine source ball, obtained from their continuity at its center. -/
theorem native_hofer_two_C1_branch_derivatives_bounded
    (L R : P→Y) {U : Set P} (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U) (hR : ContDiffOn ℝ 1 R U)
    {p : P} (hp : p∈U) :
    ∃ ρ>0,∃ K : NNReal, ball p ρ⊆U ∧
      ∀ z∈ball p ρ, ‖fderiv ℝ L z‖≤(K:ℝ) ∧ ‖fderiv ℝ R z‖≤(K:ℝ) := by
  have hcL : ContinuousAt (fun z=>‖fderiv ℝ L z‖) p :=
    ((hL.continuousOn_fderiv_of_isOpen hU le_rfl).norm p hp).continuousAt (hU.mem_nhds hp)
  have hcR : ContinuousAt (fun z=>‖fderiv ℝ R z‖) p :=
    ((hR.continuousOn_fderiv_of_isOpen hU le_rfl).norm p hp).continuousAt (hU.mem_nhds hp)
  let a : ℝ := ‖fderiv ℝ L p‖+1
  let b : ℝ := ‖fderiv ℝ R p‖+1
  have ha : ‖fderiv ℝ L p‖<a := by dsimp [a]; linarith
  have hb : ‖fderiv ℝ R p‖<b := by dsimp [b]; linarith
  have hNL : {z : P|‖fderiv ℝ L z‖<a}∈𝓝 p := hcL.preimage_mem_nhds (Iio_mem_nhds ha)
  have hNR : {z : P|‖fderiv ℝ R z‖<b}∈𝓝 p := hcR.preimage_mem_nhds (Iio_mem_nhds hb)
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) (inter_mem hNL hNR))
  let K : NNReal := ⟨max a b,(norm_nonneg _).trans (ha.le.trans (le_max_left _ _))⟩
  refine ⟨ρ,hρ,K,fun z hz=>(hBall hz).1,fun z hz=>?_⟩
  have h := (hBall hz).2
  exact ⟨(show ‖fderiv ℝ L z‖<a from h.1).le.trans (le_max_left a b),
    (show ‖fderiv ℝ R z‖<b from h.2).le.trans (le_max_right a b)⟩

/-- A pasted coefficient is locally Lipschitz through the axis. The
two smooth representatives give its actual Frechet derivatives on
the corresponding open sides. Their derivatives need not match on
the axis, and no derivative there is asserted. -/
theorem native_hofer_matching_C1_branches_local_lipschitz
    (H L R : P→Y) {U : Set P} (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U) (hR : ContDiffOn ℝ 1 R U)
    (hLeft : EqOn H L (U∩nativeHoferCRClosedLeft)) (hRight : EqOn H R (U∩nativeHoferCRClosedRight)) :
    ContinuousOn H U ∧
    ∀ p∈U, ∃ ρ>0, ∃ K : NNReal,ball p ρ⊆U ∧ LipschitzOnWith K H (ball p ρ) ∧
      ∀ z∈ball p ρ,
        ‖fderiv ℝ L z‖≤(K:ℝ) ∧ ‖fderiv ℝ R z‖≤(K:ℝ) ∧
        (z.1<0→HasFDerivAt H (fderiv ℝ L z) z) ∧
        (0<z.1→HasFDerivAt H (fderiv ℝ R z) z) := by
  have hCo : ContinuousOn H U := native_hofer_continuousOn_from_closed_sides H
    ((hL.continuousOn.mono inter_subset_left).congr (fun _ hz=>hLeft hz))
    ((hR.continuousOn.mono inter_subset_left).congr (fun _ hz=>hRight hz))
  refine ⟨hCo,fun p hp=>?_⟩
  obtain ⟨ρ,hρ,K,hBall,hBound⟩ := native_hofer_two_C1_branch_derivatives_bounded L R hU hL hR hp
  have dL (z : P) (hz : z∈U) : DifferentiableAt ℝ L z :=
    ((hL z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have dR (z : P) (hz : z∈U) : DifferentiableAt ℝ R z :=
    ((hR z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hLL (x : P) (hx : x∈ball p ρ) (y : P) (hy : y∈ball p ρ) (hxl : x.1≤0) (hyl : y.1≤0) :
      ‖H x-H y‖≤(K:ℝ)*‖x-y‖ := by
    rw [hLeft ⟨hBall hx,hxl⟩,hLeft ⟨hBall hy,hyl⟩]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz=>dL z (hBall hz))
      (fun z hz=>(hBound z hz).1) (convex_ball p ρ) hy hx
  have hRR (x : P) (hx : x∈ball p ρ) (y : P) (hy : y∈ball p ρ) (hxr : 0≤x.1) (hyr : 0≤y.1) :
      ‖H x-H y‖≤(K:ℝ)*‖x-y‖ := by
    rw [hRight ⟨hBall hx,hxr⟩,hRight ⟨hBall hy,hyr⟩]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz=>dR z (hBall hz))
      (fun z hz=>(hBound z hz).2) (convex_ball p ρ) hy hx
  have hLR (x : P) (hx : x∈ball p ρ) (y : P) (hy : y∈ball p ρ) (hxl : x.1≤0) (hyr : 0<y.1) :
      ‖H x-H y‖≤(K:ℝ)*‖x-y‖ := by
    obtain ⟨w,hw,hwa,hSum⟩ := native_hofer_ball_axis_segment_split hx hy hxl hyr
    calc
      ‖H x-H y‖ = ‖(H x-H w)+(H w-H y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖H x-H w‖+‖H w-H y‖ := norm_add_le _ _
      _ ≤ (K:ℝ)*‖x-w‖+(K:ℝ)*‖w-y‖ :=
        add_le_add (hLL x hx w hw hxl hwa.le) (hRR w hw y hy hwa.ge hyr.le)
      _ = (K:ℝ)*‖x-y‖ := by rw [←mul_add,hSum]
  refine ⟨ρ,hρ,K,hBall,?_,?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    by_cases hxl : x.1≤0 <;> by_cases hyl : y.1≤0
    · exact hLL x hx y hy hxl hyl
    · exact hLR x hx y hy hxl (lt_of_not_ge hyl)
    · rw [norm_sub_rev (H x) (H y),norm_sub_rev x y]
      exact hLR y hy x hx hyl (lt_of_not_ge hxl)
    · exact hRR x hx y hy (lt_of_not_ge hxl).le (lt_of_not_ge hyl).le
  · intro z hz
    refine ⟨(hBound z hz).1,(hBound z hz).2,fun hn=>?_,fun hp'=>?_⟩
    · have hnhood : U∩nativeHoferCROpenLeft∈𝓝 z :=
        (hU.inter native_hofer_CR_open_left_isOpen).mem_nhds ⟨hBall hz,hn⟩
      have he : H=ᶠ[𝓝 z] L := by
        filter_upwards [hnhood] with x hx
        exact hLeft ⟨hx.1,(show x.1<0 from hx.2).le⟩
      exact he.hasFDerivAt_iff.mpr ((dL z (hBall hz)).hasFDerivAt)
    · have hnhood : U∩nativeHoferCROpenRight∈𝓝 z :=
        (hU.inter native_hofer_CR_open_right_isOpen).mem_nhds ⟨hBall hz,hp'⟩
      have he : H=ᶠ[𝓝 z] R := by
        filter_upwards [hnhood] with x hx
        exact hRight ⟨hx.1,(show 0<x.1 from hx.2).le⟩
      exact he.hasFDerivAt_iff.mpr ((dR z (hBall hz)).hasFDerivAt)

#print axioms native_hofer_ball_axis_segment_split
#print axioms native_hofer_two_C1_branch_derivatives_bounded
#print axioms native_hofer_matching_C1_branches_local_lipschitz
end CannasHarness.Smooth.Ch11HoferNativeBoundary
