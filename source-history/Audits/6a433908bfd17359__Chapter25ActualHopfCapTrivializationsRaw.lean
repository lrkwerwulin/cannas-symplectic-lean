import CannasHarness.Chapter25ActualHopfCapTrivializations

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter25ActualHopfCapTrivializations.Raw
open Set
open Chapter24WeightedSupportCircle Chapter25ActualHopfRoundProjection

theorem literalNorthSouthSections (b : cap (0 : Fin 2)) (c : cap (1 : Fin 2)) :
    actualHopfRound (actualCapSection 0 b) = b.val ∧
    actualHopfRound (actualCapSection 1 c) = c.val ∧
    (actualCapSection 0 b).val 0 = (Real.sqrt ((1+baseHeight b.val)/2) : ℂ) ∧
    (actualCapSection 1 c).val 1 = (Real.sqrt ((1-baseHeight c.val)/2) : ℂ) := by
  refine ⟨actualCapSection_projection 0 b,actualCapSection_projection 1 c,?_ ,?_⟩
  · rw [actualCapSection_pivot]
    simp [capRadius,capSign]
  · rw [actualCapSection_pivot]
    simp [capRadius,capSign,sub_eq_add_neg]

theorem literalLocalOriginalHopfProduct (i : Fin 2) :
    ∃ e : {z : HopfS3 // actualHopfRound z ∈ cap i} ≃ₜ
        (cap i × {u : ℂ // ‖u‖ = 1}),
      (∀ z, (e z).1.val = actualHopfRound z.val) ∧
      (∀ z, (e z).2.val = z.val.val i/(‖z.val.val i‖ : ℂ)) :=
  ⟨actualCapTrivialization i,actualCapTrivialization_over_base i,actualCapTrivialization_phase i⟩

theorem literalOriginalDiagonalProductAction (i : Fin 2) (g : RadianGroup) (z : CapTotal i) :
    (actualCapTrivialization i (rotateCap i g z)).1 = (actualCapTrivialization i z).1 ∧
    (actualCapTrivialization i (rotateCap i g z)).2.val =
      circlePhase (Multiplicative.toAdd g) * (actualCapTrivialization i z).2.val :=
  actualCapTrivialization_action i g z

#print axioms literalNorthSouthSections
#print axioms literalLocalOriginalHopfProduct
#print axioms literalOriginalDiagonalProductAction
end CannasHarness.Chapter25ActualHopfCapTrivializations.Raw
