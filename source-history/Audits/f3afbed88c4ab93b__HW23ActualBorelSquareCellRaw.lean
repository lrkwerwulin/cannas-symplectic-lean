import CannasHarness.HW23ActualBorelSquareCell

/-! Audit the unchanged Borel base clock and both literal entry sides of the closed cell. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped unitInterval
namespace CannasHarness.Smooth.HW23ActualBorelSquareCell.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel

theorem raw_actual_borel_square_cell_matching
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E]
    {a b c d : I} {U : Set (OrbitSpace G P)} (T : PrincipalOpenCoordinates G P U)
    (hab : a ≤ b) (hcd : c ≤ d)
    (H : C(squareClockCell a b c d,OrbitSpace G P))
    (L : C(squareClockEntry a b c d,BorelSpace G P E))
    (hH : ∀ z, H z ∈ U)
    (hL : ∀ z, borelProjection G P E (L z) = H (squareClockEntryIncl hab hcd z)) :
    ∃ M : C(squareClockCell a b c d,BorelSpace G P E),
      (∀ z, borelProjection G P E (M z) = H z) ∧
      (∀ t : Icc a b, M ⟨(t.val,c),⟨t.property,⟨le_rfl,hcd⟩⟩⟩ =
        L ⟨(t.val,c),Or.inl ⟨t.property,mem_singleton _⟩⟩) ∧
      (∀ t : Icc c d, M ⟨(a,t.val),⟨⟨le_rfl,hab⟩,t.property⟩⟩ =
        L ⟨(a,t.val),Or.inr ⟨mem_singleton _,t.property⟩⟩) := by
  obtain ⟨M,hP,hM⟩ := actualBorel_squareClockCell_extend G P E T hab hcd H L hH hL
  exact ⟨M,hP,fun t ↦ DFunLike.congr_fun hM ⟨(t.val,c),Or.inl ⟨t.property,mem_singleton _⟩⟩,
    fun t ↦ DFunLike.congr_fun hM ⟨(a,t.val),Or.inr ⟨mem_singleton _,t.property⟩⟩⟩

#print axioms raw_actual_borel_square_cell_matching
end CannasHarness.Smooth.HW23ActualBorelSquareCell.Raw
