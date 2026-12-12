import CannasHarness.Chapter11HoferNativeBishopActualFillingSeamFromBuffer

/-! Never evaluate an inverse derivative outside its actual chart.
If an original continuous path first leaves the open chart buffer,
the closed buffer image still contains its endpoint. Its inverse
is thus continuous and the conditional derivative estimate on the
earlier path contradicts first exit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Metric Function Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
variable {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
  [TopologicalSpace Y] [T2Space Y]

theorem actual_native_hofer_closed_chart_buffer_no_first_exit
    (Q : OpenPartialHomeomorph D Y) (γ : ℝ→Y) (Z : ℝ→D)
    (hγ : ContinuousOn γ (Icc (0:ℝ) 1))
    (r L R : ℝ) (hL : 0≤L) (hMargin : r+L<R)
    (hClosed : closedBall (0:D) R⊆Q.source)
    (hBase : γ 0∈Q.target) (hBaseNorm : ‖Q.symm (γ 0)‖≤r)
    (hConditional : ∀ t∈Icc (0:ℝ) 1,γ t∈Q.target→
      HasDerivAt (Q.symm∘γ) (Z t) t ∧ ‖Z t‖≤L) :
    ∀ t∈Icc (0:ℝ) 1,γ t∈Q.target ∧ ‖Q.symm (γ t)‖≤r+L*t ∧
      γ t∈Q '' ball (0:D) R := by
  let U := Q '' ball (0:D) R
  let C := Q '' closedBall (0:D) R
  let I := Icc (0:ℝ) 1
  let f := Q.symm∘γ
  have hU : IsOpen U := Q.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hClosed)
  have hC : IsClosed C :=
    ((isCompact_closedBall (0:D) R).image_of_continuousOn (Q.continuousOn.mono hClosed)).isClosed
  have hUC : U⊆C := image_mono ball_subset_closedBall
  have hCT : C⊆Q.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact Q.map_source (hClosed hx)
  have h0U : γ 0∈U := by
    refine ⟨Q.symm (γ 0),mem_ball_zero_iff.mpr ?_,Q.right_inv hBase⟩
    linarith only [hBaseNorm,hL,hMargin]
  have hBound (b : ℝ) (hb : b≤1) (hOn : MapsTo γ (Icc (0:ℝ) b) Q.target) :
      ∀ t∈Icc (0:ℝ) b,‖f t‖≤r+L*t := by
    have hSub : Icc (0:ℝ) b⊆I := Icc_subset_Icc_right hb
    have hf : ContinuousOn f (Icc (0:ℝ) b) := Q.continuousOn_symm.comp (hγ.mono hSub) hOn
    have hDeriv (x : ℝ) (hx : x∈Ico (0:ℝ) b) :=
      hConditional x (hSub (Ico_subset_Icc_self hx)) (hOn (Ico_subset_Icc_self hx))
    have hT := norm_image_sub_le_of_norm_deriv_right_le_segment hf
      (fun x hx=>(hDeriv x hx).1.hasDerivWithinAt) (fun x hx=>(hDeriv x hx).2)
    intro t ht
    have hg : ‖f t-f 0‖≤L*t := by simpa only [sub_zero] using hT t ht
    calc
      ‖f t‖≤‖f t-f 0‖+‖f 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (f t-f 0) (f 0)
      _≤L*t+r := add_le_add hg hBaseNorm
      _=r+L*t := add_comm _ _
  let A := I∩γ ⁻¹' Uᶜ
  have hA : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl)
      inter_subset_left
  have hNo : ¬A.Nonempty := by
    intro hNon
    obtain ⟨b,hb,hMin⟩ := hA.exists_isMinOn hNon continuous_id.continuousOn
    have hbI : b∈I := hb.1
    have hbNot : γ b∉U := hb.2
    have hbPos : 0<b := lt_of_le_of_ne hbI.1 (fun he=>hbNot (he ▸ h0U))
    let C₀ := I∩γ ⁻¹' C
    have hC₀ : IsClosed C₀ := hγ.preimage_isClosed_of_isClosed isClosed_Icc hC
    have hBefore : Ico (0:ℝ) b⊆C₀ := by
      intro t ht
      have htI : t∈I := ⟨ht.1,ht.2.le.trans hbI.2⟩
      refine ⟨htI,hUC ?_⟩
      by_contra hOut
      exact (not_lt_of_ge (hMin (show t∈A from ⟨htI,hOut⟩))) ht.2
    have hThrough : Icc (0:ℝ) b⊆C₀ := by
      rw [←closure_Ico hbPos.ne]
      exact closure_minimal hBefore hC₀
    have hThroughT : MapsTo γ (Icc (0:ℝ) b) Q.target := fun _ ht=>hCT ((hThrough ht).2)
    have hbNorm := hBound b hbI.2 hThroughT b ⟨hbPos.le,le_rfl⟩
    have hbLT : ‖Q.symm (γ b)‖<R := by
      exact (hbNorm.trans (by nlinarith only [mul_le_mul_of_nonneg_left hbI.2 hL])).trans_lt hMargin
    exact hbNot ⟨Q.symm (γ b),mem_ball_zero_iff.mpr hbLT,
      Q.right_inv (hThroughT ⟨hbPos.le,le_rfl⟩)⟩
  have hIn (t : ℝ) (ht : t∈I) : γ t∈U := by
    by_contra ho
    exact hNo ⟨t,ht,ho⟩
  have hAll : MapsTo γ I Q.target := fun t ht=>hCT (hUC (hIn t ht))
  exact fun t ht=>⟨hAll ht,hBound 1 le_rfl hAll t ht,hIn t ht⟩

#print axioms actual_native_hofer_closed_chart_buffer_no_first_exit
end CannasHarness.Smooth.Ch11HoferNativeBoundary
