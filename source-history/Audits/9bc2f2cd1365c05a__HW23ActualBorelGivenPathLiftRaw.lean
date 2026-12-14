import CannasHarness.HW23ActualBorelGivenPathLift

/-! Start at the actual chosen Borel representative and preserve the complete base clock. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelGivenPathLift.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel

theorem raw_actual_borel_given_path_lift
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E] {ι : Type*}
    (opens : ι → Set (OrbitSpace G P))
    (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
    (covers : ∀ b, ∃ i, b ∈ opens i)
    (A : Set (OrbitSpace G P)) (γ : C(I,OrbitSpace G P)) (hγ : ∀ s, γ s ∈ A)
    (q : BorelSpace G P E) (hq : borelProjection G P E q = γ 0) :
    ∃ L : C(I,borelProjection G P E ⁻¹' A),
      (L 0).val = q ∧
      (fun s ↦ borelProjection G P E (L s).val) = γ := by
  obtain ⟨L,h0,h⟩ := actualBorelProjection_lift_given_path_in G P E opens charts covers γ hγ q hq
  exact ⟨L,h0,funext h⟩

#print axioms raw_actual_borel_given_path_lift
end CannasHarness.Smooth.HW23ActualBorelGivenPathLift.Raw
