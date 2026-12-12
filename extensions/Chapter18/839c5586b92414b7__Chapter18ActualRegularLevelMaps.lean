import CannasHarness.Chapter18ActualJointRegularLevelAtlas

/-! A map landing in the real joint level is smooth there exactly when
its original ambient projection is smooth. This uses the existing
regular level atlas, not a separately installed fiber atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Set Filter Function Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

variable {E M F Q P N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace N] [ChartedSpace P N]
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,P)
local notation "IQ" => 𝓘(ℝ,Q)
local notation "IP" => 𝓘(ℝ,F × Q)

namespace JointRegularAtlasData
variable {f : M → F} {c : F} (D : JointRegularAtlasData (E := E) Q f c)

/-- Smoothness into the exact original level is detected by its true inclusion. -/
theorem contMDiffWithinAt_lift (g : N → JointLevel f c) (s : Set N) (x : N)
    (h : ContMDiffWithinAt IN IM ∞ (Subtype.val ∘ g) s x) :
    letI := D.chartedSpace
    ContMDiffWithinAt IN IQ ∞ g s x := by
  letI := D.chartedSpace
  letI := D.isManifold
  have hp : (g x).val ∈ (D.ambient (g x)).source := D.contains (g x)
  apply contMDiffWithinAt_iff_target.mpr
  refine ⟨tendsto_subtype_rng.mpr h.continuousWithinAt,?_⟩
  change ContMDiffWithinAt IN IQ ∞ (D.patch (g x) ∘ g) s x
  let A := D.ambient (g x)
  have hA : ContMDiffAt IM IP ∞ A (g x).val :=
    (A.contMDiffOn _ hp).contMDiffAt (A.open_source.mem_nhds hp)
  have hP : ContMDiff IP IQ ∞ (ContinuousLinearMap.snd ℝ F Q) :=
    (ContinuousLinearMap.snd ℝ F Q).contDiff.contMDiff
  change ContMDiffWithinAt IN IQ ∞ (ContinuousLinearMap.snd ℝ F Q ∘ A ∘ Subtype.val ∘ g) s x
  exact hP.contMDiffAt.comp_contMDiffWithinAt x (hA.comp_contMDiffWithinAt x h)

theorem contMDiffAt_lift (g : N → JointLevel f c) (x : N)
    (h : ContMDiffAt IN IM ∞ (Subtype.val ∘ g) x) :
    letI := D.chartedSpace
    ContMDiffAt IN IQ ∞ g x :=
  D.contMDiffWithinAt_lift g univ x h

theorem contMDiff_lift (g : N → JointLevel f c)
    (h : ContMDiff IN IM ∞ (Subtype.val ∘ g)) :
    letI := D.chartedSpace
    ContMDiff IN IQ ∞ g := fun x => D.contMDiffAt_lift g x (h x)

end JointRegularAtlasData
#print axioms JointRegularAtlasData.contMDiffWithinAt_lift
#print axioms JointRegularAtlasData.contMDiff_lift
end CannasHarness.Smooth.Ch18JointRegular
