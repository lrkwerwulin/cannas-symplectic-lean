import CannasHarness.Chapter30ActualPhaseFixedLevelUnitSection

/-! The actual differential of the genuine unit section lies in
the moment kernel, and the projection of that differential is
exactly the differential of the literal slice-level inclusion.
The full rank of the upstairs moment also follows directly from
actual slice rank and the genuine split projection derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceReducedForm
open Ch30ActualCoverLiouville Ch30ActualSliceLevelAtlas

variable {G D B K X E N Y : Type*} [One G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) IB
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)

theorem actual_fixed_level_unit_jet_comp
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→Y) (m : X→Y) (c : Y)
    (hFact : f=m∘(Prod.snd : G×X→X))
    [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (hf : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq; ContMDiff IE IY ∞ f)
    (x : ActualNativeFixedLevel m c) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    let p := actualFixedLevelUnit (G:=G) m c x
    let L : K→L[ℝ]E := mfderiv IK IE (actualFixedLevelUnit (G:=G) m c) x
    (mfderiv IE IY f p : E→L[ℝ]Y).comp L=0 ∧
      (mfderiv IE IB (Prod.snd : G×X→X) p : E→L[ℝ]B).comp L =
        (mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x : K→L[ℝ]B) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  let a := actualFixedLevelUnit (G:=G) m c
  have ha := actual_fixed_level_unit_smooth m c hi q hq
  have hP := actual_adapted_phase_projection_smooth q hq
  have hC : f∘a=(fun _ : ActualNativeFixedLevel m c=>c) := by
    funext y
    exact (congrFun hFact (a y)).trans y.property
  refine ⟨?_,?_⟩
  · have h := mfderiv_comp x (hf.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
    rw [hC,mfderiv_const] at h
    exact h.symm
  · exact (mfderiv_comp x (hP.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))).symm

omit [One G] in
theorem actual_adapted_phase_moment_rank_from_slice
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→Y) (m : X→Y) (hm : ContMDiff IB IY ∞ m)
    (hFact : f=m∘(Prod.snd : G×X→X)) (p : G×X)
    (hR : Surjective (mfderiv IB IY m p.2 : B→L[ℝ]Y)) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    Surjective (mfderiv IE IY f p : E→L[ℝ]Y) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  let Q : E→L[ℝ]B := mfderiv IE IB (Prod.snd : G×X→X) p
  let L := actualAdaptedPhaseIdentityJetEquiv q hq p
  have hQ : Surjective Q := by
    intro v
    refine ⟨L (0,v),?_⟩
    exact (actual_adapted_phase_projection_jet q hq p (L (0,v))).trans
      (congrArg Prod.snd (L.symm_apply_apply (0,v)))
  have hs := actual_adapted_phase_projection_smooth q hq
  change Surjective (mfderiv IE IY f p : E→L[ℝ]Y)
  rw [hFact,mfderiv_comp p (hm.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
  exact hR.comp hQ

#print axioms actual_fixed_level_unit_jet_comp
#print axioms actual_adapted_phase_moment_rank_from_slice
end CannasHarness.Smooth.Ch30ActualSliceReducedForm
