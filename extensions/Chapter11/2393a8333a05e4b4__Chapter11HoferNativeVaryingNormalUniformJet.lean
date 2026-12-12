import CannasHarness.Chapter11HoferNativeVaryingNormalChartFormula

/-! Tight compact block control for a true varying normal chart.
Continuity of its actual joint derivative controls the full operator,
including the term coming from variation of the normal field. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 570000
noncomputable section
open Set Metric Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "Z" => X×X

theorem native_hofer_varying_normal_uniform_actual_jet
    (H : X→Y) (B : X→(X→L[ℝ]Y)) {U K : Set X} (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hH : ContDiffOn ℝ ∞ H U) (hB : ContDiffOn ℝ ∞ B U)
    {εD εF : ℝ} (hεD : 0<εD) (hεF : 0<εF) :
    ∃ r : ℝ,0<r ∧ ∀ p∈K,∀ z∈ball (0:Z) r,
      p+z.1∈U ∧ ContDiffAt ℝ ∞ (nativeHoferVaryingNormalChart H B p) z ∧
      ‖fderiv ℝ (nativeHoferVaryingNormalChart H B p) z-((fderiv ℝ H p).coprod (B p))‖≤εD ∧
      dist (nativeHoferVaryingNormalChart H B p z) (H p)<εF := by
  let T : Set (X×Z) := nativeHoferVaryingNormalInput ⁻¹' U
  let F := nativeHoferVaryingNormalJoint H B
  let A : (X×Z)→(Z→L[ℝ]Y) := fun w=>(fderiv ℝ F w).comp (ContinuousLinearMap.inr ℝ X Z)
  have hT : IsOpen T := hU.preimage (native_hofer_varying_normal_input_contDiff (X:=X)).continuous
  have hF : ContDiffOn ℝ ∞ F T := native_hofer_varying_normal_joint_contDiffOn H B hH hB
  have hA : ContinuousOn A T := (hF.continuousOn_fderiv_of_isOpen hT (by simp)).clm_comp continuousOn_const
  obtain ⟨ρ,hρ,hPad⟩ := hK.exists_cthickening_subset_open hU hKU
  let Kp := K×ˢclosedBall (0:Z) (ρ/2)
  have hKp : IsCompact Kp := hK.prod (isCompact_closedBall _ _)
  have hKpT : Kp⊆T := by
    intro w hw
    have hd : dist (w.1+w.2.1) w.1=‖w.2.1‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    have hn : ‖w.2.1‖<ρ := (norm_fst_le w.2).trans_lt
      ((mem_closedBall_zero_iff.mp hw.2).trans_lt (half_lt_self hρ))
    change w.1+w.2.1∈U
    exact hPad (thickening_subset_cthickening ρ K
      (mem_thickening_iff.mpr ⟨w.1,hw.1,by rwa [hd]⟩))
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuousOn_iff.mp
    (hKp.uniformContinuousOn_of_continuous (hA.mono hKpT)) εD hεD
  obtain ⟨e,he,hE⟩ := Metric.uniformContinuousOn_iff.mp
    (hKp.uniformContinuousOn_of_continuous (hF.continuousOn.mono hKpT)) εF hεF
  let r := min (ρ/2) (min d e)
  refine ⟨r,lt_min (half_pos hρ) (lt_min hd he),?_⟩
  intro p hp z hz
  have hn := mem_ball_zero_iff.mp hz
  have hpz : (p,z)∈Kp := ⟨hp,mem_closedBall_zero_iff.mpr (hn.le.trans (min_le_left _ _))⟩
  have hp0 : (p,0)∈Kp := ⟨hp,mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact (half_pos hρ).le)⟩
  have htz := hKpT hpz
  have ht0 := hKpT hp0
  have hDD : dist (p,z) (p,(0:Z))=‖z‖ := by rw [dist_prod_same_left,dist_eq_norm,sub_zero]
  have hJz : ContDiffAt ℝ ∞ F (p,z) := (hF _ htz).contDiffAt (hT.mem_nhds htz)
  have hJ0 : ContDiffAt ℝ ∞ F (p,(0:Z)) := (hF _ ht0).contDiffAt (hT.mem_nhds ht0)
  have hDz : fderiv ℝ (nativeHoferVaryingNormalChart H B p) z=A (p,z) :=
    native_hofer_varying_normal_chart_fderiv_from_joint H B p z (hJz.differentiableAt (by simp))
  have hD0 : fderiv ℝ (nativeHoferVaryingNormalChart H B p) 0=A (p,0) :=
    native_hofer_varying_normal_chart_fderiv_from_joint H B p 0 (hJ0.differentiableAt (by simp))
  have hH0 : DifferentiableAt ℝ H p := ((hH p (hKU hp)).contDiffAt (hU.mem_nhds (hKU hp))).differentiableAt (by simp)
  have hB0 : DifferentiableAt ℝ B p := ((hB p (hKU hp)).contDiffAt (hU.mem_nhds (hKU hp))).differentiableAt (by simp)
  have hEdge : fderiv ℝ (nativeHoferVaryingNormalChart H B p) 0=(fderiv ℝ H p).coprod (B p) := by
    have hZero : ((0:X),(0:X))=(0:Z) := Prod.ext rfl rfl
    simpa only [add_zero,hZero] using
      (native_hofer_varying_normal_slice_hasFDerivAt H B p 0
        (by simpa only [add_zero] using hH0) (by simpa only [add_zero] using hB0)).fderiv
  have hRd : r≤d := (min_le_right _ _).trans (min_le_left _ _)
  have hRe : r≤e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨htz,native_hofer_varying_normal_chart_contDiffAt_from_joint H B p z hJz,?_,?_⟩
  · rw [hDz,←hEdge,hD0]
    have ht := hD (p,z) hpz (p,0) hp0 (by rw [hDD]; exact hn.trans_le hRd)
    rw [dist_eq_norm] at ht
    exact ht.le
  · have h0 : F (p,(0:Z))=H p := by
      change nativeHoferVaryingNormalChart H B p ((0:X),0)=H p
      rw [native_hofer_varying_normal_chart_slice,add_zero]
    have ht := hE (p,z) hpz (p,0) hp0 (by rw [hDD]; exact hn.trans_le hRe)
    rw [h0] at ht
    exact ht

#print axioms native_hofer_varying_normal_uniform_actual_jet
end CannasHarness.Smooth.Ch11HoferNativeBoundary
