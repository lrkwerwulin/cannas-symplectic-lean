import CannasHarness.Chapter17ActualKodairaThurstonChartwiseClosedFormSpanning
import Mathlib.Tactic.Ring

/-! The genuine additive real characters of the original (nonabelian) deck
group, as an actual real submodule of functions on that group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

noncomputable section
open Function

namespace CannasHarness.Ch17ActualKodairaThurston

def ktRealDeckCharacterSubmodule : Submodule ℝ (PrintedGamma → ℝ) where
  carrier := {c | ∀ γ η, c (γ * η) = c γ + c η}
  zero_mem' := by
    intro γ η
    change (0 : ℝ) = 0 + 0
    rw [add_zero]
  add_mem' := by
    intro f g hf hg γ η
    change f (γ * η) + g (γ * η) = (f γ + g γ) + (f η + g η)
    rw [hf γ η,hg γ η]
    ring
  smul_mem' := by
    intro a f hf γ η
    change a • f (γ * η) = a • f γ + a • f η
    rw [hf γ η,smul_add]

abbrev KTRealDeckCharacter := ↥ktRealDeckCharacterSubmodule

def ktRealDeckCharacterMonoidHom (c : KTRealDeckCharacter) : PrintedGamma →* Multiplicative ℝ where
  toFun γ := Multiplicative.ofAdd (c.1 γ)
  map_one' := by
    have e := c.2 1 1
    rw [one_mul] at e
    change c.1 1 = 0
    linarith only [e]
  map_mul' γ η := c.2 γ η

theorem ktDeckReadout_on_original_normal_coordinates (g : Coordinates) :
    (deckReadout (printedGammaCoordinates g)).toAdd = (g.a,g.c,g.d) := by
  let h := printedGammaCoordinates.symm (printedGammaCoordinates g)
  change (h.a,h.c,h.d) = (g.a,g.c,g.d)
  exact congrArg (fun j : Coordinates => (j.a,j.c,j.d)) (printedGammaCoordinates.symm_apply_apply g)

theorem ktDeckReadout_on_printed_gamma1 :
    (deckReadout (printedLetter (0 : Fin 4))).toAdd = (0,0,0) :=
  ktDeckReadout_on_original_normal_coordinates ⟨0,1,0,0⟩

theorem ktDeckReadout_on_printed_gamma2 :
    (deckReadout (printedLetter (1 : Fin 4))).toAdd = (0,1,0) :=
  ktDeckReadout_on_original_normal_coordinates ⟨0,0,1,0⟩

theorem ktDeckReadout_on_printed_gamma3 :
    (deckReadout (printedLetter (2 : Fin 4))).toAdd = (1,0,0) :=
  ktDeckReadout_on_original_normal_coordinates ⟨1,0,0,0⟩

theorem ktDeckReadout_on_printed_gamma4 :
    (deckReadout (printedLetter (3 : Fin 4))).toAdd = (0,0,1) :=
  ktDeckReadout_on_original_normal_coordinates ⟨0,0,0,1⟩

/-- Actual periods at the author's named generators, in (x₁,y₂,y₁)
order. The author's γ₁ is the central x₂ translation, not a fourth weight. -/
def ktRealDeckCharacterWeights : KTRealDeckCharacter →ₗ[ℝ] KTFormWeights where
  toFun c := (c.1 (printedLetter (2 : Fin 4)),c.1 (printedLetter (1 : Fin 4)),
    c.1 (printedLetter (3 : Fin 4)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ktRealDeckCharacter_eq_pairing (c : KTRealDeckCharacter) (γ : PrintedGamma) :
    c.1 γ = ktFormPairing (ktRealDeckCharacterWeights c) (ktIntegralTripleCast (deckReadout γ).toAdd) := by
  let χ := ktRealDeckCharacterMonoidHom c
  let ℓ := ktDeckCharacterIntegralFactor χ
  have hc (η : PrintedGamma) : ℓ (deckReadout η).toAdd = c.1 η :=
    ktDeckCharacterIntegralFactor_of χ η
  have h3 : ℓ (1,0,0) = c.1 (printedLetter (2 : Fin 4)) :=
    (congrArg ℓ ktDeckReadout_on_printed_gamma3).symm.trans (hc _)
  have h2 : ℓ (0,1,0) = c.1 (printedLetter (1 : Fin 4)) :=
    (congrArg ℓ ktDeckReadout_on_printed_gamma2).symm.trans (hc _)
  have h4 : ℓ (0,0,1) = c.1 (printedLetter (3 : Fin 4)) :=
    (congrArg ℓ ktDeckReadout_on_printed_gamma4).symm.trans (hc _)
  have hw : ktIntegralCharacterWeights ℓ = ktRealDeckCharacterWeights c := by
    change (ℓ (1,0,0),ℓ (0,1,0),ℓ (0,0,1)) = (_,_,_)
    rw [h3,h2,h4]
  calc
    _ = ℓ (deckReadout γ).toAdd := (hc γ).symm
    _ = ktFormPairing (ktIntegralCharacterWeights ℓ) (ktIntegralTripleCast (deckReadout γ).toAdd) :=
      ktIntegralCharacter_value ℓ (deckReadout γ).toAdd
    _ = _ := congrArg (fun w => ktFormPairing w (ktIntegralTripleCast (deckReadout γ).toAdd)) hw

def ktDeckCharacterFromWeights (w : KTFormWeights) : KTRealDeckCharacter :=
  ⟨fun γ => ktFormPairing w (ktIntegralTripleCast (deckReadout γ).toAdd), by
    intro γ η
    have h : (deckReadout (γ * η)).toAdd = (deckReadout γ).toAdd + (deckReadout η).toAdd :=
      congrArg Multiplicative.toAdd (deckReadout.map_mul γ η)
    simp only [h,ktFormPairing,ktIntegralTripleCast,Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring⟩

theorem ktRealDeckCharacterWeights_fromWeights (w : KTFormWeights) :
    ktRealDeckCharacterWeights (ktDeckCharacterFromWeights w) = w := by
  change (ktFormPairing w (ktIntegralTripleCast (deckReadout (printedLetter (2 : Fin 4))).toAdd),
    ktFormPairing w (ktIntegralTripleCast (deckReadout (printedLetter (1 : Fin 4))).toAdd),
    ktFormPairing w (ktIntegralTripleCast (deckReadout (printedLetter (3 : Fin 4))).toAdd)) = w
  rw [ktDeckReadout_on_printed_gamma3,ktDeckReadout_on_printed_gamma2,ktDeckReadout_on_printed_gamma4]
  rcases w with ⟨a,b,c⟩
  norm_num [ktFormPairing,ktIntegralTripleCast]

def ktActualDeckCharacterLinearEquivWeights : KTRealDeckCharacter ≃ₗ[ℝ] KTFormWeights :=
  LinearEquiv.ofBijective ktRealDeckCharacterWeights
    ⟨fun c d h => Subtype.ext (funext fun γ =>
      (ktRealDeckCharacter_eq_pairing c γ).trans
        ((congrArg (fun w => ktFormPairing w (ktIntegralTripleCast (deckReadout γ).toAdd)) h).trans
          (ktRealDeckCharacter_eq_pairing d γ).symm)),
     fun w => ⟨ktDeckCharacterFromWeights w,ktRealDeckCharacterWeights_fromWeights w⟩⟩

theorem ktRealDeckCharacter_at_central_gamma1 (c : KTRealDeckCharacter) :
    c.1 (printedLetter (0 : Fin 4)) = 0 := by
  rw [ktRealDeckCharacter_eq_pairing,ktDeckReadout_on_printed_gamma1]
  norm_num [ktFormPairing,ktIntegralTripleCast]

#print axioms ktDeckReadout_on_original_normal_coordinates
#print axioms ktRealDeckCharacter_eq_pairing
#print axioms ktActualDeckCharacterLinearEquivWeights
#print axioms ktRealDeckCharacter_at_central_gamma1

end CannasHarness.Ch17ActualKodairaThurston
