import CannasHarness.Chapter06RiemannianNativeExpPatch

/-! Near a shared zero tangent, two actual coordinate exponential
branches coincide on the native tangent bundle, with no compatibility
assumption on their choices. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

theorem nativeExpPatch_agreement_near_zero (G : SmoothRiemannianMetric E M) (p q x : M)
    (A : ActualChartSprayGerm G p) (B : ActualChartSprayGerm G q)
    (hA : tangentZero x ∈ nativeExpPatchDomain A) (hB : tangentZero x ∈ nativeExpPatchDomain B) :
    ∃ W : Set (TangentBundle IE M), IsOpen W ∧ tangentZero x ∈ W ∧
      W ⊆ nativeExpPatchDomain A ∩ nativeExpPatchDomain B ∧
      EqOn (nativeExpPatch A) (nativeExpPatch B) W := by
  let c := extChartAt IE p
  let d := extChartAt IE q
  let y := c x
  have hp : x ∈ c.source := (nativePhaseChart_source p (tangentZero x)).1 hA.1
  have hq : x ∈ d.source := (nativePhaseChart_source q (tangentZero x)).1 hB.1
  have hy : y ∈ actualOverlap (E := E) p q := by
    refine ⟨c.map_source hp,?_⟩
    change c.symm (c x) ∈ d.source
    rw [c.left_inv hp]
    exact hq
  have he : actualChange (E := E) p q y = d x := congrArg d (c.left_inv hp)
  have hA0 : (y,0) ∈ A.unitDomain := by
    have H := hA.2
    change nativePhaseChart p (tangentZero x) ∈ A.unitDomain at H
    simpa only [nativePhaseChart_zero p x hp] using H
  have hB0 : (actualChange (E := E) p q y,0) ∈ B.unitDomain := by
    have H := hB.2
    change nativePhaseChart q (tangentZero x) ∈ B.unitDomain at H
    simpa only [he,nativePhaseChart_zero q x hq] using H
  obtain ⟨V,hVo,hyV,_,_,hAgree⟩ := actualOverlap_trajectories_agree G p q A B hy hA0 hB0
  let P := nativeExpPatchDomain A ∩ nativeExpPatchDomain B
  let W := P ∩ nativePhaseChart p ⁻¹' V
  have hP : IsOpen P := (nativeExpPatchDomain_open A).inter (nativeExpPatchDomain_open B)
  have hPC : ContinuousOn (nativePhaseChart p) P :=
    (nativePhaseChart_smooth p).continuousOn.mono (fun _ hz => hz.1.1)
  refine ⟨W,hPC.isOpen_inter_preimage hP hVo,⟨⟨hA,hB⟩,?_⟩,inter_subset_left,?_⟩
  · change nativePhaseChart p (tangentZero x) ∈ V
    rw [nativePhaseChart_zero p x hp]
    exact hyV
  intro z hz
  have hzp : z.proj ∈ c.source := (nativePhaseChart_source p z).1 hz.1.1.1
  have hzq : z.proj ∈ d.source := (nativePhaseChart_source q z).1 hz.1.2.1
  have hph := nativePhaseChart_actualChange p q z hzp hzq
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨hL,hR⟩ := hAgree (nativePhaseChart p z) hz.2 1 h1
  have hEnd := congrArg Prod.fst hR
  change d (c.symm (A.exp (nativePhaseChart p z))) =
    B.exp (actualPhaseChange (E := E) p q (nativePhaseChart p z)) at hEnd
  rw [hph] at hEnd
  change c.symm (A.exp (nativePhaseChart p z)) = d.symm (B.exp (nativePhaseChart q z))
  exact (d.left_inv hL.2).symm.trans (congrArg d.symm hEnd)

#print axioms nativeExpPatch_agreement_near_zero
end CannasHarness.Smooth.Ch06RiemannianCoordinates
