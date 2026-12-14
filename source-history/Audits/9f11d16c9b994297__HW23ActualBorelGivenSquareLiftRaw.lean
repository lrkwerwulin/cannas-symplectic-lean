import CannasHarness.HW23ActualBorelGivenSquareLift

/-! Use the actual base map at every point of the original square, with both
literal initially prescribed sides fixed pointwise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped unitInterval
namespace CannasHarness.Smooth.HW23ActualBorelGivenSquareLift.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelSquareStair

theorem raw_actual_borel_full_square_prescribed_sides
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E] {ι : Type*}
    (opens : ι → Set (OrbitSpace G P))
    (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
    (covers : ∀ b, ∃ i, b ∈ opens i)
    (H : C(I × I,OrbitSpace G P)) (L : C(squareGlobalEntry,BorelSpace G P E))
    (hL : ∀ q, borelProjection G P E (L q) = H q.val) :
    ∃ M : C(I × I,BorelSpace G P E),
      (fun z ↦ borelProjection G P E (M z)) = H ∧
      (∀ t : I, M (t,0) = L ⟨(t,0),Or.inl ⟨t.property,mem_singleton _⟩⟩) ∧
      (∀ t : I, M (0,t) = L ⟨(0,t),Or.inr ⟨mem_singleton _,t.property⟩⟩) := by
  obtain ⟨M,hM,hEntry⟩ := actualBorelProjection_lift_given_square G P E opens charts covers H L hL
  exact ⟨M,funext hM,
    fun t ↦ DFunLike.congr_fun hEntry ⟨(t,0),Or.inl ⟨t.property,mem_singleton _⟩⟩,
    fun t ↦ DFunLike.congr_fun hEntry ⟨(0,t),Or.inr ⟨mem_singleton _,t.property⟩⟩⟩

#print axioms raw_actual_borel_full_square_prescribed_sides
end CannasHarness.Smooth.HW23ActualBorelGivenSquareLift.Raw
