import CannasHarness.HW23ActualBorelSquareStair

/-! Audit the genuine intersection, next domain, repeated cut and exact old lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped unitInterval
namespace CannasHarness.Smooth.HW23ActualBorelSquareStair.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelSquareCell

theorem raw_actual_borel_square_stair_advance
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E]
    {a b c d : I} {U : Set (OrbitSpace G P)} (T : PrincipalOpenCoordinates G P U)
    (hab : a ≤ b) (hcd : c ≤ d) (H : C(I × I,OrbitSpace G P))
    (L : C(squareClockStair a c d,BorelSpace G P E))
    (hL : ∀ z, borelProjection G P E (L z) = H z.val)
    (hH : ∀ z : squareClockCell a b c d, H z.val ∈ U) :
    squareClockStair a c d ∩ squareClockCell a b c d = squareClockEntry a b c d ∧
    squareClockStair a c d ∪ squareClockCell a b c d = squareClockStair b c d ∧
    squareClockStair a c d ∩ squareClockCell a a c d = squareClockEntry a a c d ∧
    ∃ M : C(squareClockStair b c d,BorelSpace G P E),
      (∀ z, borelProjection G P E (M z) = H z.val) ∧
      ∀ z : squareClockStair a c d,
        M ⟨z.val,squareClockStair_subset_next hab z.property⟩ = L z := by
  obtain ⟨M,hP,hM⟩ := actualBorel_squareClockStair_advance G P E T hab hcd H L hL hH
  exact ⟨squareClockStair_inter_cell hab hcd,squareClockStair_union_cell hab,
    squareClockStair_inter_cell le_rfl hcd,M,hP,fun z ↦ DFunLike.congr_fun hM z⟩

#print axioms raw_actual_borel_square_stair_advance
end CannasHarness.Smooth.HW23ActualBorelSquareStair.Raw
