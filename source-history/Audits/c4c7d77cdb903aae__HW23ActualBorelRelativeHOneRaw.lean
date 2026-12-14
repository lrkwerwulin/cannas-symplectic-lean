import CannasHarness.HW23ActualBorelRelativeHOne
import Mathlib.Data.Complex.Basic

/-! Check injectivity on the actual complex-valued relative kernel/image quotient
and the exact formula on cocycle classes of the actual Borel projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function

namespace CannasHarness.Smooth.HW23ActualBorelRelativeHOne.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge

theorem raw_actual_borel_relative_HOne_complex
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E] [PathConnectedSpace E] {ι : Type*}
    (opens : ι → Set (OrbitSpace G P))
    (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
    (covers : ∀ b, ∃ i, b ∈ opens i) (A : Set (OrbitSpace G P)) :
    let W := borelProjection G P E ⁻¹' A
    let F : ActualRelativeHOne (OrbitSpace G P) A ℂ →+
        ActualRelativeHOne (BorelSpace G P E) W ℂ :=
      actualBorelRelativeHOnePullback G P E ℂ A
    Injective F ∧ ∀ c : ActualRelativeCocyclesOne (K := ℂ) A,
      F (actualRelativeHOneClass A c) =
        actualRelativeHOneClass W
          (actualRelativeCocyclesPullback W A (actualBorelEdgeProjection G P E) (fun _ h ↦ h) c) := by
  exact ⟨actualBorelRelativeHOnePullback_injective G P E opens charts covers ℂ A,
    fun c ↦ actualRelativeHOnePullback_class _ A (actualBorelEdgeProjection G P E) (fun _ h ↦ h) c⟩

#print axioms raw_actual_borel_relative_HOne_complex
end CannasHarness.Smooth.HW23ActualBorelRelativeHOne.Raw
