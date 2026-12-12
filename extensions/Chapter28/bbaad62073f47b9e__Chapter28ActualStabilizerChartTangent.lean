import CannasHarness.Chapter28ActualStabilizerBochnerChart
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Native first jets of the new arbitrary-point stabilizer chart.
The normalizations here refer to the literal native tangent model E,
not an unspecified transported frame. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerChartTangent
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerCoordinateWindow
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerBochnerChart
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] in
/-- The actual centered preferred chart has literal native identity jet. -/
theorem stabilizerWindowChart_native_derivative :
    mfderiv I I (stabilizerWindowChart ψ p) p = ContinuousLinearMap.id ℝ E := by
  have hChart : mfderiv I I (chartAt E p) p = ContinuousLinearMap.id ℝ E := by
    exact (mfderiv_extChartAt_self :
      mfderiv I I (extChartAt I p) p = ContinuousLinearMap.id ℝ E)
  have hc : MDifferentiableAt I I (chartAt E p) p :=
    (mdifferentiable_chart p).mdifferentiableAt (mem_chart_source E p)
  have he : (stabilizerWindowChart ψ p : M → E) =
      (fun q : M ↦ chartAt E p q) - (fun _ : M ↦ chartAt E p p) := by
    funext q
    exact stabilizerWindowChart_apply ψ p q
  rw [he,mfderiv_sub hc mdifferentiableAt_const,mfderiv_const,sub_zero,hChart]

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] in
/-- The actual inverse centered chart also has literal native identity jet. -/
theorem stabilizerWindowChart_inverse_native_derivative :
    mfderiv I I (stabilizerWindowChart ψ p).symm 0 = ContinuousLinearMap.id ℝ E := by
  let κ := stabilizerWindowChart ψ p
  have hκ : κ.MDifferentiable I I :=
    ⟨(stabilizerWindowChart_smooth ψ p).mdifferentiableOn (by simp),
      (stabilizerWindowChart_inverse_smooth ψ p).mdifferentiableOn (by simp)⟩
  have hd := hκ.symm_comp_deriv (stabilizerWindowChart_mem_source ψ p)
  rw [stabilizerWindowChart_center] at hd
  change (mfderiv I I κ.symm 0 : E →L[ℝ] E).comp (mfderiv I I κ p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E at hd
  erw [stabilizerWindowChart_native_derivative,ContinuousLinearMap.comp_id] at hd
  exact hd

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] in
/-- Upgrade the constructed average-frame first jet to the exact native
first jets of both actual M-to-E chart and actual E-to-M inverse. -/
theorem stabilizer_bochner_native_derivatives (e : OpenPartialHomeomorph M E)
    (hp : p ∈ e.source) (h0 : e p = 0)
    (hF : ContMDiffOn I I ∞ e e.source) (hI : ContMDiffOn I I ∞ e.symm e.target)
    (hJet : HasFDerivAt (fun x : E ↦ e ((stabilizerWindowChart ψ p).symm x))
      (ContinuousLinearMap.id ℝ E) 0) :
    mfderiv I I e p = ContinuousLinearMap.id ℝ E ∧
      mfderiv I I e.symm 0 = ContinuousLinearMap.id ℝ E := by
  let κ := stabilizerWindowChart ψ p
  have hκ0 : (0 : E) ∈ κ.target := stabilizerWindowChart_zero_target ψ p
  have hE := (hF p hp).contMDiffAt (e.open_source.mem_nhds hp)
  have hK := ((stabilizerWindowChart_inverse_smooth ψ p) 0 hκ0).contMDiffAt (κ.open_target.mem_nhds hκ0)
  have hd := mfderiv_comp (0 : E)
    (show MDifferentiableAt I I e (κ.symm 0) from by
      rw [stabilizerWindowChart_symm_zero]
      exact hE.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp))
  rw [stabilizerWindowChart_symm_zero] at hd
  change (mfderiv I I (e ∘ κ.symm) 0 : E →L[ℝ] E) =
    (mfderiv I I e p : E →L[ℝ] E).comp (mfderiv I I κ.symm 0 : E →L[ℝ] E) at hd
  erw [stabilizerWindowChart_inverse_native_derivative,ContinuousLinearMap.comp_id,
    mfderiv_eq_fderiv,hJet.fderiv] at hd
  have hDe : mfderiv I I e p = ContinuousLinearMap.id ℝ E := hd.symm
  have he : e.MDifferentiable I I := ⟨hF.mdifferentiableOn (by simp),hI.mdifferentiableOn (by simp)⟩
  have hi := he.symm_comp_deriv hp
  rw [h0] at hi
  change (mfderiv I I e.symm 0 : E →L[ℝ] E).comp (mfderiv I I e p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E at hi
  erw [hDe,ContinuousLinearMap.comp_id] at hi
  exact ⟨hDe,hi⟩

/-- RAW original compact action, arbitrary point (not necessarily G-fixed):
a stabilizer-equivariant chart with both literal native derivatives id. -/
theorem exists_native_normalized_stabilizer_bochner_chart :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      (∀ h : ↥(ψ.stabilizer p), ∀ q : M, ψ.action h.val q ∈ e.source ↔ q ∈ e.source) ∧
      (∀ h : ↥(ψ.stabilizer p), ∀ q ∈ e.source,
        e (ψ.action h.val q) = stabilizerRepresentation ψ p h (e q)) ∧
      mfderiv I I e p = ContinuousLinearMap.id ℝ E ∧
      mfderiv I I e.symm 0 = ContinuousLinearMap.id ℝ E := by
  obtain ⟨e,hp,_,h0,hF,hI,hInv,hEq,_,hJet⟩ :=
    exists_actual_original_stabilizer_bochner_chart ψ p
  exact ⟨e,hp,h0,hF,hI,hInv,hEq,stabilizer_bochner_native_derivatives ψ p e hp h0 hF hI hJet⟩

end CannasHarness.Chapter28ActualStabilizerChartTangent
