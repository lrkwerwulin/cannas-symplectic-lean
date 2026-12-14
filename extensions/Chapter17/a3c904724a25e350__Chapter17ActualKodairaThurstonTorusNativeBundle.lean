import CannasHarness.Chapter17ActualKodairaThurstonTorusFlatTransition
import Mathlib.Topology.FiberBundle.Trivialization

/-! The same true local products packaged as native Bundle.Trivialization
objects on the original total space and projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

noncomputable section
open Set Function Topology Bundle

namespace CannasHarness.Ch17ActualKodairaThurston

private def ktBundleTrivializationSubtypes (s : KTRealPair) :
    Trivialization KTUnitTorus (fun q : ktBundleTotalSet s =>
      (⟨ktBundleProjection q,q.2⟩ : ktBundleWindow s)) where
  toOpenPartialHomeomorph := (ktBundleTrivialization s).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun q _ := Subtype.ext (ktBundleTrivialization_projection s q)

/-- Native bundle chart over the unchanged orbit-quotient topology. -/
def ktBundleNativeTrivialization (s : KTRealPair) : Trivialization KTUnitTorus ktBundleProjection := by
  letI : Nonempty (ActualKTQuotient → KTUnitTorus) := ⟨fun _ => 0⟩
  have hW : (ktBundleWindow s).Nonempty := ⟨ktTorusProj s,⟨s,ktBundleBaseBox_self s,rfl⟩⟩
  exact Trivialization.domExtend (ktBundleTotalSet_isOpen s)
    (Trivialization.codExtend (ktBundleWindow_isOpen s) hW (ktBundleTrivializationSubtypes s))

@[simp] theorem ktBundleNativeTrivialization_baseSet (s : KTRealPair) :
    (ktBundleNativeTrivialization s).baseSet = ktBundleWindow s := by
  change (Subtype.val : ktBundleWindow s → KTUnitTorus) ''
    (univ : Set (ktBundleWindow s)) = ktBundleWindow s
  ext u
  constructor
  · rintro ⟨v,_,rfl⟩
    exact v.2
  · intro h
    exact ⟨⟨u,h⟩,mem_univ _,rfl⟩

/-- The native trivialization has exactly the already checked representative-based readout. -/
theorem ktBundleNativeTrivialization_apply_mem (s : KTRealPair) {q : ActualKTQuotient}
    (hq : q ∈ ktBundleTotalSet s) :
    ktBundleNativeTrivialization s q = (ktBundleProjection q,ktBundleFiberCoordinate s ⟨q,hq⟩) := by
  classical
  change (if h : ktBundleProjection q ∈ ktBundleWindow s then
      ((ktBundleTrivialization s ⟨q,h⟩).1.val,(ktBundleTrivialization s ⟨q,h⟩).2)
    else _) = _
  have hmem : ktBundleProjection q ∈ ktBundleWindow s := hq
  rw [dif_pos hmem]
  exact Prod.ext (ktBundleTrivialization_projection s _) rfl

theorem ktBundle_has_native_trivializations (u : KTUnitTorus) :
    ∃ e : Trivialization KTUnitTorus ktBundleProjection, u ∈ e.baseSet := by
  obtain ⟨s,rfl⟩ := ktTorusProj_isOpenQuotientMap.surjective u
  refine ⟨ktBundleNativeTrivialization s,?_⟩
  rw [ktBundleNativeTrivialization_baseSet]
  exact ⟨s,ktBundleBaseBox_self s,rfl⟩

#print axioms ktBundleNativeTrivialization
#print axioms ktBundleNativeTrivialization_apply_mem
#print axioms ktBundle_has_native_trivializations

end CannasHarness.Ch17ActualKodairaThurston
