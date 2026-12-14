import CannasHarness.Chapter17ActualKodairaThurstonProperAction
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Compact

/-! The same actual quotient is compact: each actual orbit has a unique
representative in the half-open unit box. The x₂ floor uses the original y₂,
not its already reduced value. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

noncomputable section
open Set Function

namespace CannasHarness.Ch17ActualKodairaThurston

def ktHalfOpenUnitBox : Set Phase := {z | ∀ i, z i ∈ Ico (0 : ℝ) 1}

def ktClosedUnitBox : Set Phase := Icc 0 1

/-- The exact integer normal form sending an arbitrary point to its unit-box representative. -/
def ktUnitBoxCode (z : Phase) : Coordinates :=
  let d := -Int.floor (z 2)
  ⟨-Int.floor (z 0),-Int.floor (z 1+(d : ℝ)*z 3),-Int.floor (z 3),d⟩

private theorem translated_floor_in_half_open (t : ℝ) :
    t + ((-Int.floor t : ℤ) : ℝ) ∈ Ico (0 : ℝ) 1 := by
  have h : t + ((-Int.floor t : ℤ) : ℝ) = Int.fract t := by
    simp [Int.fract,sub_eq_add_neg]
  rw [h]
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem ktUnitBoxCode_lands_in_half_open_box (z : Phase) :
    printedGammaCoordinates (ktUnitBoxCode z) • z ∈ ktHalfOpenUnitBox := by
  rw [printedGammaCoordinates_smul]
  intro i
  fin_cases i
  · change affineDeck (ktUnitBoxCode z) z (0 : Fin 4) ∈ Ico (0 : ℝ) 1
    rw [affineDeck_eval_zero]
    exact translated_floor_in_half_open (z 0)
  · change affineDeck (ktUnitBoxCode z) z (1 : Fin 4) ∈ Ico (0 : ℝ) 1
    rw [affineDeck_eval_one]
    let d := -Int.floor (z 2)
    have h : z 1 + ((ktUnitBoxCode z).b : ℝ) + ((ktUnitBoxCode z).d : ℝ) * z 3 =
        (z 1+(d : ℝ)*z 3) + ((-Int.floor (z 1+(d : ℝ)*z 3) : ℤ) : ℝ) := by
      change z 1 + ↑(-Int.floor (z 1+(d : ℝ)*z 3)) + (d : ℝ) * z 3 = _
      ring
    rw [h]
    exact translated_floor_in_half_open _
  · change affineDeck (ktUnitBoxCode z) z (2 : Fin 4) ∈ Ico (0 : ℝ) 1
    rw [affineDeck_eval_two]
    exact translated_floor_in_half_open (z 2)
  · change affineDeck (ktUnitBoxCode z) z (3 : Fin 4) ∈ Ico (0 : ℝ) 1
    rw [affineDeck_eval_three]
    exact translated_floor_in_half_open (z 3)

theorem ktProjection_injOn_half_open_box : InjOn ktProjection ktHalfOpenUnitBox := by
  intro x hx y hy hxy
  obtain ⟨γ,hγ⟩ := (ktProjection_eq_iff_exists_smul x y).1 hxy
  have he : γ = 1 := by
    apply actual_gamma_eq_one_of_coordinate_displacement_lt_one γ x
    intro i
    rw [hγ,abs_lt]
    have hxi := hx i
    have hyi := hy i
    exact ⟨by linarith only [hxi.2,hyi.1],by linarith only [hxi.1,hyi.2]⟩
  simpa [he] using hγ

theorem ktProjection_unique_half_open_box_representative (q : ActualKTQuotient) :
    ∃! z : Phase, z ∈ ktHalfOpenUnitBox ∧ ktProjection z = q := by
  obtain ⟨x,rfl⟩ := ktProjection_isOpenQuotientMap.surjective q
  let z := printedGammaCoordinates (ktUnitBoxCode x) • x
  have hz := ktUnitBoxCode_lands_in_half_open_box x
  have hp := ktProjection_smul (printedGammaCoordinates (ktUnitBoxCode x)) x
  exact ⟨z,⟨hz,hp⟩,fun y ⟨hy,he⟩ => ktProjection_injOn_half_open_box hy hz (he.trans hp.symm)⟩

theorem ktClosedUnitBox_isCompact : IsCompact ktClosedUnitBox := isCompact_Icc

theorem ktProjection_closed_unit_box_image : ktProjection '' ktClosedUnitBox = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨z,⟨hz,hq⟩,_⟩ := ktProjection_unique_half_open_box_representative q
  exact ⟨z,⟨fun i => (hz i).1,fun i => (hz i).2.le⟩,hq⟩

theorem actualKTQuotient_compact : CompactSpace ActualKTQuotient := by
  constructor
  rw [← ktProjection_closed_unit_box_image]
  exact ktClosedUnitBox_isCompact.image ktProjection_isOpenQuotientMap.continuous

#print axioms ktUnitBoxCode_lands_in_half_open_box
#print axioms ktProjection_injOn_half_open_box
#print axioms ktProjection_unique_half_open_box_representative
#print axioms ktProjection_closed_unit_box_image
#print axioms actualKTQuotient_compact

end CannasHarness.Ch17ActualKodairaThurston
