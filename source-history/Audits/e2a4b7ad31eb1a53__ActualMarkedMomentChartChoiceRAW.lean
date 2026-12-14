import CannasHarness.Chapter30MarkedActualRecenteredChartChoice

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

namespace LiteralChoice
private abbrev X := ℝ × ℝ
private def μ : X → ℝ := Prod.fst
private def q : X := (2,3)
private def reflection : X ≃L[ℝ] X :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
private def e : OpenPartialHomeomorph X X := reflection.toHomeomorph.toOpenPartialHomeomorph

private def I : X ≃ₜ X := Homeomorph.refl X
private def S : X ≃ₜ X where
  toFun z := (z.1-1,z.2+z.1)
  invFun z := (z.1+1,z.2-z.1-1)
  left_inv z := by
    apply Prod.ext <;> dsimp <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp <;> ring
  continuous_toFun := (continuous_fst.sub continuous_const).prodMk (continuous_snd.add continuous_fst)
  continuous_invFun := (continuous_fst.add continuous_const).prodMk
    ((continuous_snd.sub continuous_fst).sub continuous_const)

private def a₀ : OpenPartialHomeomorph X X := I.toOpenPartialHomeomorph
private def a₁ : OpenPartialHomeomorph X X := S.toOpenPartialHomeomorph
private def b₀ : OpenPartialHomeomorph X X := (reflection.symm.toHomeomorph.trans I).toOpenPartialHomeomorph
private def b₁ : OpenPartialHomeomorph X X := (reflection.symm.toHomeomorph.trans S).toOpenPartialHomeomorph
private theorem hq₀ : q ∈ a₀.source := mem_univ _
private theorem hq₁ : q ∈ a₁.source := mem_univ _

private theorem PairFor (A : X ≃ₜ X) (c : ℝ)
    (hA : ContDiff ℝ ∞ (A : X → X)) (hI : ContDiff ℝ ∞ (A.symm : X → X))
    (hm : ∀ z, μ z = c+(A z).1) :
    MarkedActualMomentOverlapPair e μ μ c A.toOpenPartialHomeomorph
      (reflection.symm.toHomeomorph.trans A).toOpenPartialHomeomorph := by
  refine ⟨fun _ _ => mem_univ _,?_,rfl,hA.contDiffOn,hI.contDiffOn,?_,?_,?_,?_,?_,rfl⟩
  · change (univ : Set X) = (reflection : X → X) '' univ
    rw [image_univ,reflection.surjective.range_eq]
  · exact (hA.comp (reflection.symm : X →L[ℝ] X).contDiff).contDiffOn
  · exact ((reflection : X →L[ℝ] X).contDiff.comp hI).contDiffOn
  · exact fun z _ => hm z
  · exact fun z _ => hm (reflection.symm z)
  · intro z _
    change A (reflection.symm (reflection z)) = A z
    rw [reflection.symm_apply_apply]

private theorem C₀ : MarkedActualMomentOverlapPair e μ μ 0 a₀ b₀ :=
  PairFor I 0 contDiff_id contDiff_id (fun z => (zero_add z.1).symm)
private theorem C₁ : MarkedActualMomentOverlapPair e μ μ 1 a₁ b₁ :=
  PairFor S 1 ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.add contDiff_fst))
    ((contDiff_fst.add contDiff_const).prodMk ((contDiff_snd.sub contDiff_fst).sub contDiff_const))
    (fun z => (add_comm 1 (z.1-1)).symm ▸ (sub_add_cancel z.1 1).symm)

private abbrev D := (fderiv ℝ μ q)
private abbrev Kq := D.toLinearMap.ker
private abbrev R₀ := markedActualChartMomentRightInverse a₀ q
private abbrev R₁ := markedActualChartMomentRightInverse a₁ q
private abbrev Δ := markedActualChartLiftDifference C₀ C₁ hq₀ hq₁

private theorem actual_inverse_jet_zero :
    HasFDerivAt a₀.symm (ContinuousLinearMap.id ℝ X) (a₀ q) :=
  hasFDerivAt_id (a₀ q)

private def actualInverseShear : X →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ-ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem actual_inverse_jet_one :
    HasFDerivAt a₁.symm actualInverseShear (a₁ q) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add_const 1).prodMk
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).sub_const 1)

private theorem D_eq : D = ContinuousLinearMap.fst ℝ ℝ ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).fderiv

private def v : Kq := ⟨(0,1),by
  change D (0,1) = 0
  exact (congrArg (fun L : X →L[ℝ] ℝ => L (0,1)) D_eq).trans rfl⟩

private theorem Delta_value : Δ 1 = v := by
  apply Subtype.ext
  rw [marked_actual_chart_lift_difference_value C₀ C₁ hq₀ hq₁,
    actual_inverse_jet_zero.fderiv,actual_inverse_jet_one.fderiv]
  apply Prod.ext <;> norm_num [actualInverseShear,v]

/-- The original two choices have distinct chosen right lifts and
different actual moment offsets. The genuine forward shear at unit
moment direction is positive on both original models, and the
inverse shear is negative. -/
theorem audit_actual_chart_choice_nonzero_shear :
    let A₀ := markedActualNativeChoiceSource C₀ hq₀
    let A₁ := markedActualNativeChoiceSource C₁ hq₁
    let B₀ := markedActualNativeChoiceTarget C₀ hq₀
    let B₁ := markedActualNativeChoiceTarget C₁ hq₁
    let τ₀ := A₀.symm.trans A₁
    let τ₁ := B₀.symm.trans B₁
    (a₀ q).1 ≠ (a₁ q).1 ∧
    (Δ 1 : X) = (0,1) ∧
    (fderiv ℝ τ₀ (0,0) (1,0)).2 = v ∧
    (fderiv ℝ τ₁ (0,0) (1,0)).2 = v ∧
    (fderiv ℝ τ₀.symm (0,0) (1,0)).2 = -v ∧
    (fderiv ℝ τ₁.symm (0,0) (1,0)).2 = -v := by
  have hg := marked_actual_recentered_two_choice_shear C₀ C₁ hq₀ hq₁
  refine ⟨?_,congrArg Subtype.val Delta_value,?_,?_,?_,?_⟩
  · change (2:ℝ) ≠ 2-1
    norm_num
  · rw [hg.sourceForwardJet.fderiv]
    change (markedMomentKernelShear Δ (1,0)).2 = v
    rw [marked_moment_kernel_shear_value,zero_add,Delta_value]
  · rw [hg.targetForwardJet.fderiv]
    change (markedMomentKernelShear Δ (1,0)).2 = v
    rw [marked_moment_kernel_shear_value,zero_add,Delta_value]
  · rw [hg.sourceInverseJet.fderiv]
    change ((markedMomentKernelShear Δ).symm (1,0)).2 = -v
    rw [marked_moment_kernel_shear_inverse_value,zero_sub,Delta_value]
  · rw [hg.targetInverseJet.fderiv]
    change ((markedMomentKernelShear Δ).symm (1,0)).2 = -v
    rw [marked_moment_kernel_shear_inverse_value,zero_sub,Delta_value]

/-- Although the actual lifts differ, the true fixed μ(q)-level
coordinate transition has identity derivative in the actual kernel. -/
theorem audit_actual_zero_level_choice_tangent :
    let A₀ := markedActualNativeChoiceSource C₀ hq₀
    let A₁ := markedActualNativeChoiceSource C₁ hq₁
    let N₀ := (marked_actual_native_choice_recenter_data C₀ hq₀).1
    let N₁ := (marked_actual_native_choice_recenter_data C₁ hq₁).1
    let τ := markedNativeLevelCoordinateOverlap A₀ A₁ μ (t:=0) (s:=0)
      N₀.momentCoordinate N₁.momentCoordinate rfl
    (0 : Kq) ∈ τ.source ∧ (0 : Kq) ∈ τ.target ∧
      fderiv ℝ τ (0 : Kq) = ContinuousLinearMap.id ℝ Kq ∧
      fderiv ℝ τ.symm (0 : Kq) = ContinuousLinearMap.id ℝ Kq := by
  obtain ⟨hS,hT,hF,hI⟩ := marked_actual_recentered_zero_slice_identity_jet C₀ C₁ hq₀ hq₁
  exact ⟨hS,hT,hF.fderiv,hI.fderiv⟩

/-- The two physical projections of the original horizontal test
vector differ by the measured, nonzero kernel change. -/
theorem audit_actual_choice_kernel_projection_change :
    let r₀ := marked_actual_chart_moment_right_inverse a₀ μ 0 C₀.sourceMomentCoordinate
      C₀.sourceChartSmooth C₀.sourceChartInverseSmooth hq₀
    let r₁ := marked_actual_chart_moment_right_inverse a₁ μ 1 C₁.sourceMomentCoordinate
      C₁.sourceChartSmooth C₁.sourceChartInverseSmooth hq₁
    (markedMomentKernelProjection D R₁ r₁-markedMomentKernelProjection D R₀ r₀) (1,0) = v := by
  let r₀ := marked_actual_chart_moment_right_inverse a₀ μ 0 C₀.sourceMomentCoordinate
    C₀.sourceChartSmooth C₀.sourceChartInverseSmooth hq₀
  let r₁ := marked_actual_chart_moment_right_inverse a₁ μ 1 C₁.sourceMomentCoordinate
    C₁.sourceChartSmooth C₁.sourceChartInverseSmooth hq₁
  change (markedMomentKernelProjection D R₁ r₁-markedMomentKernelProjection D R₀ r₀) (1,0) = v
  rw [marked_moment_kernel_projection_change]
  change Δ (D (1,0)) = v
  rw [D_eq]
  exact Delta_value

end LiteralChoice

#print axioms marked_moment_lift_difference_factorization
#print axioms marked_moment_lift_difference_reverse
#print axioms marked_moment_lift_difference_add
#print axioms marked_actual_chart_lift_difference_value
#print axioms marked_actual_chart_lift_difference_reverse
#print axioms marked_moment_kernel_projection_change
#print axioms marked_actual_normalized_moment_chart_inverse_jet
#print axioms marked_moment_kernel_shear_value
#print axioms marked_moment_kernel_shear_inverse_value
#print axioms marked_moment_kernel_shear_reverse
#print axioms marked_actual_normalized_transition_forward_geometry
#print axioms marked_actual_normalized_transition_hasFDerivAt
#print axioms marked_actual_normalized_transition_inverse_hasFDerivAt
#print axioms marked_actual_normalized_zero_slice_transition_jet
#print axioms marked_actual_native_choice_recenter_data
#print axioms marked_actual_recentered_two_choice_shear
#print axioms marked_actual_recentered_zero_slice_identity_jet
#print axioms LiteralChoice.audit_actual_chart_choice_nonzero_shear
#print axioms LiteralChoice.audit_actual_zero_level_choice_tangent
#print axioms LiteralChoice.audit_actual_choice_kernel_projection_change

end Cannas.ActualCoisotropicAffine
