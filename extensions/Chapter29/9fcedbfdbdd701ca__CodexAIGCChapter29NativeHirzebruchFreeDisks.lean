import CannasHarness.CodexAIGCChapter29NativeHirzebruchReducedAtlas

/-! In this example there is genuinely no finite quotient
singularity: every actual chart stabilizer is trivial, so the
genuine model quotient is homeomorphic to its original open disk. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

private theorem hirzChartStabilizer_subsingleton (n : ℕ) (c : HirzReducedChart n) :
    Subsingleton ↥((hirzNativeAction n).stabilizer c.base.val) := by
  rw [hirzNativeStabilizer_bot n c.base]
  infer_instance

/-- For a Hirzebruch chart the native quotient operation by the
actual stabilizer does not change the model disk. -/
def hirzChartModelQuotientHomeomorph (n : ℕ) (c : HirzReducedChart n) :
    c.model.modelQuotient ≃ₜ c.model.disk := by
  letI := c.model.modelAction
  letI := hirzChartStabilizer_subsingleton n c
  change Quotient (MulAction.orbitRel ((hirzNativeAction n).stabilizer c.base.val) c.model.disk)
    ≃ₜ c.model.disk
  refine (Homeomorph.Quotient.congrRight (r' := (⊥ : Setoid c.model.disk))
    (fun u v ↦ ?_)).trans Homeomorph.quotientBot
  change MulAction.orbitRel ((hirzNativeAction n).stabilizer c.base.val) c.model.disk u v ↔ u = v
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,h⟩
    have hg : g = 1 := Subsingleton.elim _ _
    rw [hg,one_smul] at h
    exact h.symm
  · rintro rfl
    exact ⟨1,one_smul _ _⟩

/-- Genuine orbit chart by the unquotiented disk; the ambient linear
coordinate model is shown separately to have real dimension four. -/
def hirzReducedDiskHomeomorph (n : ℕ) (c : HirzReducedChart n) :
    c.model.disk ≃ₜ hirzReducedChartTarget n c :=
  (hirzChartModelQuotientHomeomorph n c).symm.trans (hirzReducedChartHomeomorph n c)

end CannasHarness.Delzant.Ch29Hirzebruch
